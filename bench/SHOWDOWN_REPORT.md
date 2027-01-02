# Seed v0.7 → v1.0 跨語言大比拼實測報告（Original × Rust × Blood × TypeScript × Python × Seed）

> 所有數據均於本機 **Apple Silicon (`arm64-apple-darwin27.4.0`)** 實際 clone 公開 GitHub 專案、建置並執行量測。
> 外部專案與第三方 harness 全部隔離於 `../seed_showdown/`（不汙染 `Seed/`）。
> **Seed v0.7 編譯器全程零修改**，保留字維持 **22** 個、`0 .olean`、零堆積。

---

## 1. 参賽陣容（11 個公開 Repo 實際 Clone + 4 個純 `.seed` 線格式相容引擎）

| Track | 原版（C） | 重寫版 | 純 `.seed` 引擎（[`bench/showdown/`](showdown/)） |
| :--- | :--- | :--- | :--- |
| **Track 1**<br>C ↔ Rust ↔ Seed | [`lz4/lz4`](https://github.com/lz4/lz4) (`6.1M`) | [`PSeitz/lz4_flex`](https://github.com/PSeitz/lz4_flex) (`47M`, v1.0.1) | [`lz4_seed.seed`](showdown/lz4_seed.seed) (`430` LOC, XXH32 + LZ4 Block) |
| **Track 2**<br>C ↔ Blood ↔ Seed | [`FFmpeg/FFmpeg`](https://github.com/FFmpeg/FFmpeg) (sparse `2.6M`) | [`alecharmon/smear`](https://github.com/alecharmon/smear) (`24M`, Blood) | [`mp4_h264_seed.seed`](showdown/mp4_h264_seed.seed) (`494` LOC, ISOBMFF + H.264 SPS) |
| **Track 3 (5 強)**<br>C ↔ Rust ↔ TS ↔ Py ↔ Seed | [`madler/zlib`](https://github.com/madler/zlib) (`6.5M`) | [`zlib-rs`](https://github.com/trifectatechfoundation/zlib-rs) (`42M`, v0.6.10)<br>[`fflate`](https://github.com/101arrowz/fflate) (`1.2M`, v0.8.4)<br>[`spillgate-python`](https://github.com/FelixMiddelhoff/spillgate-python) (`2.4M`) | [`zlib_inflate_seed.seed`](showdown/zlib_inflate_seed.seed) (`529` LOC, RFC 1950/1951 Stored+Fixed+Dynamic + 免除法 Adler-32) |
| **Track 4**<br>C ↔ Python ↔ Seed | [`pnggroup/libpng`](https://github.com/pnggroup/libpng) (`8.0M`) | [`drj11/pypng`](https://github.com/drj11/pypng) (`880K`) | [`png_seed.seed`](showdown/png_seed.seed) (`229` LOC, `provide zlib_inflate_seed.seed`, 5 種 filter + CRC-32) |

> **工具鏈誠實註記**：
> - `blood 0.0.30 (#76630ce8)` 已實際安裝於 `~/.blood/bin/blood`；但 `alecharmon/smear` 的 `workspace.blood` 釘選舊版 **Blood `0.0.25`**（pre-alpha breaking churn），改用 `BLOOD_TOOLCHAIN=local` 檢查時觸發 `service_wiring`、`aliased_call_arguments` 與 `undeclared_dep` 錯誤，故 Track 2 的 Blood 部分採靜態/架構/檢查耗時對比。
> - `spillgate-python` 並非純 Python DEFLATE 解碼器，其核心 [`_inflate.py`](https://github.com/FelixMiddelhoff/spillgate-python/blob/main/src/spillgate/_inflate.py) 是以 `max_length` 包裝 Python 內建 C `zlib.decompressobj` 實現防壓縮炸彈（bomb-safe）串流上限。

---

## 2. 維度一：跨語言位元級互解（Bit-Exact Cross-Language Interop）

**4 條賽道全數通過 `ALL_SEED_SHOWDOWN_INTEROP_OK`**：

| 賽道 | 驗證項目 | 實測雜湊 / 證據 | 結果 |
| :--- | :--- | :--- | :--- |
| **Track 1 (LZ4)** | XXH32(`""`, 0) / XXH32(`"123456789"`, 0) | `0x02CC5D05` / `0x937BAD67`（與 C `xxhash.c` 一致） | PASS |
| **Track 1 (LZ4)** | XXH32 / FNV-1a-64 (`corpus_64k_mixed.bin`) | `xxh32=0x008557DD`, `fnv=0x3033F522A1F7572C`（C/Rust/Seed 一致） | PASS |
| **Track 1 (LZ4)** | Seed 壓縮 (`20,322 B`) → C `lz4` & Rust `lz4_flex` 解壓 | `C_DECODE_SEED_LZ4_OK in=20322 out=65536` | PASS |
| **Track 1 (LZ4)** | C & Rust 壓縮（64K struct / 64K mixed / 256K mix）→ Seed 解壓 | 6/6 串流逐位元一致 | PASS |
| **Track 2 (MP4/H.264)** | `sample_valid.mp4` (`2,574 B`) + `sample_sps.bin` (`26 B`) | `ffprobe`: `h264 1920x1080`；Seed: `boxes=20 timescale=1000 duration=1000 samples=30 mdat=654/1920 avcc=511/43 sps=p100_l40_1920x1080` | PASS |
| **Track 3 (Zlib)** | Adler-32 (`"Wikipedia"` / `mixed_64k`) | `0x11E60398` / `0xC192D7C1`（與 C `zlib` 一致，**零硬體除法**） | PASS |
| **Track 3 (Zlib)** | Seed 跨解 Py `l0/l1/l6/l9` + C `l6` + Rust `l6` + TS `l1/l6/l9` + Struct C `l6` | `interop_streams=10/10` 逐位元一致 | PASS |
| **Track 4 (PNG)** | 128×128 RGBA（雙 `IDAT`、循環涵蓋全部 5 種 filter `0..4`） | `pypng` / `libpng` / Seed：`pixels=65536`, `fnv=0x9BF495BE4DD05925`（一致） | PASS |

---

## 3. 維度二：吞吐量與延遲（Warm-Up 後 7 輪中位數）

### Track 1：LZ4 Block（64 KB 混合 C 原始碼 `corpus_64k_mixed.bin`）

| 實作 | 壓縮後大小 | 壓縮吞吐 | 解壓吞吐 | 壓縮延遲 | 解壓延遲 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **C `lz4/lz4`** (`-O2`) | `18,252 B` | **`1,134.30 MB/s`** | **`5,781.68 MB/s`** | `55.1 µs` | `10.8 µs` |
| **Rust `lz4_flex`** (`--release`, 0 unsafe) | `18,703 B` | **`1,370.37 MB/s`** *(首輪 `1,116.00`)* | **`4,559.48 MB/s`** *(首輪 `4,004.81`)* | `45.6 µs` | `13.7 µs` |
| **Seed `lz4_seed`** (Ring-0 GPR, 無 `break`) | `20,322 B` | **`1.23 MB/s`** ⚠️ | **`92.29 MB/s`** | `50,973.3 µs` | `677.2 µs` |

> **⚠️ 關鍵發現**：`lz4_compress_block` 僅 `1.23 MB/s`（比 C 慢 ~920×）的根本原因是 **Seed v0.7 的 `step(MAX, lim)` 缺乏提前 `break`**：每找到一個匹配，內層 `step(262144, max_ext)` 仍會把剩餘數萬次空轉 `if mstop == 0` 全部跑完，導致壓縮退化成近似 $O(N^2)$。

### Track 2：MP4 Box Tree + H.264 High Profile 1080p SPS

| 實作 | 耗時 | 特性 |
| :--- | ---: | :--- |
| **Seed `mp4_h264_seed`** (`-O2`) | **`2.14 µs/op`** | 走訪 20 個巢狀 Box + High Profile SPS，零堆、零遞迴、零除法 |

### Track 3：5 強統一 Zlib / DEFLATE 戰場（64 KB mixed / struct，level 6）

| 實作 | 壓縮後大小 | 壓縮吞吐 (l6) | 解壓 mixed | 解壓 struct | mixed 解壓延遲 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **C `zlib`** (`-O2`) | `11,072 B` | `74.24 MB/s` | **`1,297.22 MB/s`** | **`4,376.75 MB/s`** | `48.2 µs` |
| **Rust `zlib-rs`** (`--release`, 509 unsafe) | **`10,981 B`** | **`117.41 MB/s`** | `1,292.12 MB/s` | `3,512.88 MB/s` | `48.4 µs` |
| **Python stdlib `zlib`** (C binding) | `11,072 B` | `72.58 MB/s` | `1,802.15 MB/s` | — | — |
| **Python `spillgate-python`** (bounded C zlib) | — | — | `778.47 MB/s` | — | `80.3 µs` |
| **TypeScript `fflate` (Node v26.15.1)** | `11,233 B` | `58.26 MB/s` | `219.64 MB/s` | `339.22 MB/s` | `284.6 µs` |
| **TypeScript `fflate` (Bun)** | `11,233 B` | `43.27 MB/s` | `83.43 MB/s` | `118.16 MB/s` | `749.1 µs` |
| **Seed `zlib_inflate_seed`** (Ring-0 GPR, 1-bit Huffman, 無查表/無 `break`) | — | — | **`155.32 MB/s`** | **`281.28 MB/s`** | `402.4 µs` |

> **亮點**：Seed 在**完全沒有查表、沒有 SIMD、沒有 `break`、逐位元解碼**的極端純淨約束下，Zlib 解壓依然達到 **`155.32 / 281.28 MB/s`** — **比 `fflate` (Bun) 快 `1.86×–2.38×`**，並達 **`fflate` (Node V8) 的 `70.7%–82.9%`**。

### Track 4：PNG 解碼（128×128 RGBA，65,536 B pixels，全部 5 種 Filter + 雙 `IDAT` + CRC-32）

| 實作 | 解碼延遲 | 吞吐 | 相對純 Python `pypng` |
| :--- | ---: | ---: | ---: |
| **C `libpng`** (`-O2`) | **`107.7 µs`** | **`580.21 MB/s`** | `64.5×` |
| **Seed `png_seed`** (Ring-0 GPR) | **`688.8 µs`** | **`90.74 MB/s`** | **`10.08×`** |
| **Python `pypng`** (純 Python chunk/filter) | `6,943.0 µs` | `9.00 MB/s` | `1.00×` |

---

## 4. 維度三：二進位與目的檔體積（Binary & `.o` Size）

| 產物 | 大小（Bytes） | 相對 Seed 倍率 |
| :--- | ---: | ---: |
| `bench_seed`（**全部 4 套引擎**：LZ4 + MP4/H.264 + Zlib + PNG） | **`51,464 B`** | **`1.0×`** |
| `bench_c`（C `lz4` + `zlib` + `libpng`） | `385,128 B` | `7.5×` |
| `bench_rust`（Rust `lz4_flex` + `zlib-rs` release） | `619,568 B` | `12.0×` |
| `seed_ring0.o`（4 套合併 Ring-0 目的檔） | **`21,096 B`** | **`1.0×`** |
| `c_lz4.o` + `c_inflate.o` + `c_pngrutil.o` | `136,088 B` | `6.5×` |
| `seed_lz4_seed.o` vs `c_lz4.o` | **`3,360 B`** vs `74,928 B` | **`22.3×` 更小** |
| `seed_zlib_inflate_seed.o` vs `c_inflate.o` | **`8,104 B`** vs `16,272 B` | **`2.0×` 更小** |
| `seed_png_seed.o` vs `c_pngrutil.o` | **`10,200 B`** vs `44,888 B` | **`4.4×` 更小** |
| `seed_mp4_h264_seed.o` | **`7,696 B`** | — |

---

## 5. 維度四：靜態安全、`unsafe` 與 Ring-0 門禁（Auditor v4.7.0）

| 目標 | `auditor bug --check-nsw` | `auditor asm --ring0-gate` | `max_stack` | `fp_simd` | `div` | `indirect_br` | `unsafe` |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **Seed 4 套合併** | **`findings=0`**（全 4 檔） | `6,575` insns, `path_leaks=0`（`undef=2` 為 `-fstack-protector`；`indirect_br=2` 為 `match` jump-table） | **`368 B`** | **`0`** | **`0`** | `2` | **`0`** |
| **Seed `lz4` + `mp4`** (`-fno-stack-protector`) | **`findings=0`** | **`ok=true`**（`2,521` insns, `undef=0`, `indirect_br=0`） | **`368 B`** | **`0`** | **`0`** | **`0`** | **`0`** |
| **C 原版 (`lz4` + `inflate` + `pngrutil`)** | `lz4.c`: **4× `[LLVM-NULL-DEREF]`** + **1× `[LLVM-NSW-OVERFLOW]` Z3 SAT witness (`%prefixSize=2147483647`)** | `ok=false`（`26,584` insns, `undef=72`） | **`16,480 B`** (`44.8×`) | **`325`** | **`6`** | **`15`** | 手動指標 |
| **Rust `lz4_flex`** | — | — | — | — | — | — | **`0`** |
| **Rust `zlib-rs`** | — | — | — | — | — | — | **`509`** |
| **Blood `smear` (`mp4`/`h264`)** | — | — | — | — | — | — | **`0`** |

---

## 6. 維度五 & 六：程式碼密度、Agent MDL 與相變複雜度（`auditor phase` / `seed phase`）

| 檔案 | LOC | Bytes | 估計 Tokens (`B/4`) | 備註 |
| :--- | ---: | ---: | ---: | :--- |
| `lz4/lib/lz4.c` | `3,644` | `159,319` | `39,830` | 完整函式庫（含 extDict / HC API） |
| `lz4_flex/src/block/compress.rs` | `931` | `35,029` | `8,757` | 僅 block 壓縮 |
| `Seed/bench/showdown/lz4_seed.seed` | **`430`** | **`14,894`** | **`3,724`** | XXH32 + 壓縮 + 解壓 + 測試 |
| `FFmpeg/libavformat/mov.c` + `h264_ps.c` | `16,213` | `575,648` | `143,912` | 完整多媒體容器與 SPS |
| `smear/libs/mp4/` + `libs/h264/` | `18,990` | — | — | `6,086` (`mp4`) + `12,904` (`h264`) 完整編解碼 |
| `Seed/bench/showdown/mp4_h264_seed.seed` | **`494`** | **`15,757`** | **`3,939`** | MP4 box 樹 + H.264 SPS + 測試 |
| `zlib/inflate.c` + `inftrees.c` + `inffast.c` | `2,705` | `104,196` | `26,049` | 完整串流 Inflate |
| `zlib-rs/zlib-rs/src/inflate.rs` | `2,942` | `110,805` | `27,701` | 含 SIMD 快速路徑 |
| `fflate/src/index.ts` | `3,983` | `126,157` | `31,539` | 含 DEFLATE + GZIP + ZIP + Worker |
| `spillgate-python/src/spillgate/_inflate.py` | `71` | `2,948` | `737` | C `zlib.decompressobj` 限額包裝 |
| `Seed/bench/showdown/zlib_inflate_seed.seed` | **`529`** | **`15,739`** | **`3,935`** | Stored + Fixed + Dynamic + Adler-32 |
| `libpng/pngread.c` + `pngrutil.c` | `9,227` | `305,076` | `76,269` | 完整 PNG 讀取與轉換 |
| `pypng/code/png.py` | `2,372` | `82,775` | `20,694` | 純 Python PNG 編解碼 |
| `Seed/bench/showdown/png_seed.seed` | **`229`** | **`8,324`** | **`2,081`** | 5 種 filter + 多 `IDAT` + CRC-32 |

- **Z3 相變求解衝突（`auditor phase`）**：
  - **Seed 4 套合併**（10 fn probes）：**`alg_conf = 29`**
  - **C `lz4.c`**（40 fn probes）：**`alg_conf = 2,384`**（**`82.2×` 高於 Seed！**）
  - C `inflate.c`（19 fn probes, `fb=11`）：`alg_conf = 0`（僅 1 個單元通過 LLVM IR）
- **`seed phase` 統計**：
  - `lz4_seed.seed`: `fns=12 LINEAR_POD=0 TRANSITIONAL=0 NONLINEAR_NP=12 max_betti1=20 unfold_rank=3`
  - `mp4_h264_seed.seed`: `fns=16 LINEAR_POD=0 TRANSITIONAL=0 NONLINEAR_NP=16 max_betti1=20 unfold_rank=5`
  - `zlib_inflate_seed.seed`: `fns=23 LINEAR_POD=1 TRANSITIONAL=0 NONLINEAR_NP=22 max_betti1=31 unfold_rank=5`
  - `png_seed.seed`: `fns=30 LINEAR_POD=1 TRANSITIONAL=0 NONLINEAR_NP=29 max_betti1=31 unfold_rank=6`
- **`seed mdl`（SDGC 緊湊度）**：`lz4_seed` `sdgc=18623 skel=1696`, `mp4_h264_seed` `sdgc=21784 skel=1876`, `zlib_inflate_seed` `sdgc=24439 skel=2069`, `png_seed` `sdgc=10710 skel=927`（皆遠低於 `SEED_MAX_SKEL=8192`）。

---

## 7. 維度七：單檔檢查 / 編譯延遲（Median ms）

| 指令 | 狀態 | 中位數耗時 |
| :--- | :---: | ---: |
| **`seed check --agent zlib_inflate_seed.seed`** | `rc=0` | **`3.0 ms`** |
| **`seed check --agent lz4_seed.seed`** | `rc=0` | **`3.1 ms`** |
| **`seed check --agent mp4_h264_seed.seed`** | `rc=0` | **`3.1 ms`** |
| **`seed check --agent png_seed.seed`** | `rc=0` | **`3.4 ms`** |
| **`seed build zlib_inflate_seed.seed -o ...`** | `rc=0` | **`3.5 ms`** |
| `blood check` on `smear` (pin mismatch) | `rc=2` | `3.6 ms` |
| `bun build fflate/src/index.ts` | `rc=0` | `10.9 ms` |
| `cargo check --offline` (warm) | `rc=0` | `27.1 ms` |
| `python3 -m py_compile pypng/code/png.py` | `rc=0` | `43.1 ms` |
| `clang -fsyntax-only inflate.c` | `rc=0` | `56.5 ms` |
| `clang -fsyntax-only lz4.c` | `rc=0` | `58.7 ms` |
| `clang -O2 wrap_lz4_seed.c` | `rc=0` | `95.0 ms` |

---

## 8. Seed v1.0 正式版準備度裁決（Honest Verdict）

### 已證明達到正式版水準的優勢
1. **零妥協正確性與安全**：4 套真實二進位協定一次通過跨語言位元級互解，`auditor bug --check-nsw` **零 findings**（對比 C `lz4.c` 抓出 4 NULL-deref + 1 Z3 SAT NSW），`alg_conf` 低 **`82.2×`**。
2. **極致體積與檢查速度**：`bench_seed` **`51 KB`**（C `7.5×`、Rust `12.0×`）、`seed_lz4_seed.o` **`3.3 KB`**（C `22.3×` 小）、`max_stack=368 B`（C `44.8×` 小）、單檔檢查 **`3.0–3.4 ms`**。
3. **純 GPR 下仍具備競爭力的解碼速度**：無查表/無 SIMD 的 Zlib 解壓 **`155–281 MB/s`**（快過 Bun `fflate` `1.86–2.38×`），PNG 解碼 **`90.7 MB/s`**（快過純 Python `pypng` **`10.08×`**）。

### 進入 `v1.0` 前必須補完的 3 個真實瓶頸（由本次大比拼實測揪出）
1. **【P0 效能】`step(MAX, lim)` 支援有界提前結束（bounded `break`）**：
   目前沒有 `break`，造成 `lz4_compress_block` 內層 match-extension 空轉退化為 $O(N^2)$（`1.23 MB/s`）。補上不破壞終止性的有界跳出（不增保留字或重用控制結構）可立刻把熱迴圈拉回 $O(N)$。
2. **【P0 正確性】消除 `seed_emit_c17.c` 的 `depth > 48U` 靜默截斷**：
   撰寫 `mp4_h264_seed.seed` 時，單函式超過 ~20 條連續語句會因 `SEED_OP_BLOCK` 遞迴超過 `depth > 48U` 而靜默發出 `UINT64_C(0)`。`v1.0` 必須將 `SEED_OP_BLOCK` 改為迴圈走訪或直接報硬錯誤診斷。
3. **【P1 工程體驗】`match` 表達式區塊副作用與 `_var` 未使用警告 + `Slice`/`Arena` WASM**：
   `let x = match ... { arm => { side_effect(); val } }` 目前在表達式模式下會省略區塊副作用（需抽成 helper）；`let _x = ...` 應輸出 `(void)vN;`；並規劃讓 `Slice<T>`/`Arena<N>` 也能直接編譯為 WASM 線性記憶體目標。

---

## 9. Seed v0.8 修復後實測對照（3 大瓶頸全數解決）

Seed v0.8 以 **0 個新保留字**（維持 **22** 個）及不變的 **16B `seed_skel_node_t`** 完整修復上述 3 項瓶頸：
1. 有界提前結束：`step(MAX [, limit]) i where <cond> { ... }`（重用 `where`，`Secret<T>` 條件由 `E0203` 攔截）。
2. 迭代展開 `SEED_OP_BLOCK`（深度上限升至 `256U`，超 `200U` 發硬錯誤 `E0602`）。
3. `emit_assign_target_stmt_c` 處理有副作用的 `let` RHS（`match`/`if`/`block`/`provide`）、`_`-前綴變數/參數靜音，以及 `seed_emit_wasm.c` 支援線性記憶體 `Slice<T>` / `Arena<N>`（4 頁 = 256 KiB，packed `i64 = ptr | (len << 32)`）。

### v0.7 → v0.8 吞吐與延遲實測（同機 `run_showdown.sh` 重跑）

| 指標 | Seed v0.7 | Seed v0.8 | 倍率 / 變化 | 備註 |
| :--- | ---: | ---: | ---: | :--- |
| **`lz4_seed` 壓縮** | `1.23 MB/s` (`50,973.3 µs`) | **`218.46 MB/s` (`286.1 µs`)** | **`177.6×` 快** | `comp_bytes=20322`, `C_DECODE_SEED_LZ4_OK` |
| **`lz4_seed` 解壓** | `92.29 MB/s` (`677.2 µs`) | **`346.07 MB/s` (`180.6 µs`)** | **`3.75×` 快** | `fnv=0x3033F522A1F7572C` |
| **`mp4_h264_seed` 解析** | `2.14 µs/op` | **`0.32 µs/op`** | **`6.69×` 快** | `boxes=20`, `sps=p100_l40_1920x1080` |
| **`zlib_inflate_seed` mixed 解壓** | `155.32 MB/s` (`402.4 µs`) | **`158.63 MB/s` (`394.0 µs`)** | **`+2.1%`** | `interop_streams=10/10`, `adler32=0xC192D7C1` |
| **`zlib_inflate_seed` struct 解壓** | `281.28 MB/s` | **`396.57 MB/s`** | **`1.41×` 快** | 超越同機 Node `fflate` (`339.60 MB/s`) 與 Bun (`117.29 MB/s`) |
| **`png_seed` 128×128 RGBA** | `90.74 MB/s` (`688.8 µs`) | **`104.83 MB/s` (`596.2 µs`)** | **`1.16×` 快** | 相對 `pypng` (`8.95 MB/s`) **`11.7×` 快** |
| **`bench_seed` 二進位** | `51,464 B` | **`51,432 B`** | `-32 B` | 4 套引擎全含，零 `-Wunused-*` 警告 |

### v0.8 安全與 WASM 線性記憶體驗證
- **4 套再生 showdown wrapper** (`wrap_{lz4,mp4_h264,zlib_inflate,png}_seed.c`)：`auditor bug --check-nsw --strict` 全數 **`findings=0`**。
- **`build/lz4_seed.wasm`**（`seed emit-wasm bench/showdown/lz4_seed.seed`）：
  - `auditor wasm --ring0 --no-path-leaks --strict` → **`size=3652B imp=0 exp=13 pages=4/4 f=0 simd=0 ci=0 grow=0 leaks=0`**。
  - Bun 實機執行：`xxh32_hash("123456789", 0) == 0x937BAD67`；16,384 B 合成資料壓解 roundtrip `clen=882`, `dlen=16384`, `ratio=0.054`, `same=true`。
- **`build/v08_features.wasm`**：
  - `auditor wasm --ring0 --no-path-leaks --strict` → **`size=906B imp=0 exp=4 pages=4/4 f=0 simd=0 ci=0 grow=0 leaks=0`**。
  - Bun 實機執行：`bounded_early_exit(100, 20)=6`, `bounded_early_exit(3, 9999)=3`, `deep_block_40(2)=42`, `match_expr_side_effect(0, s)=11 (s[0]=77)`, `match_expr_side_effect(5, s)=22 (s[0]=88)`。
- **`spec/SeedCalculus.lean`**：新增 `step_where_bounded_term`，共 **`51`** 個宣告，`lean -DwarningAsError=true`、`auditor lean --pure-init --no-olean --strict`、`seed audit-lean --strict` 全數 **`violations=0`、`0 .olean`**。

---

## 10. Seed v1.0 實測對照（批次 Slice 內建函式 + 8-bit Arena Huffman LUT + `--ring0-strict`）

Seed v1.0 在維持 **22 個保留字不變**、**零堆積**、**純 GPR** 與 **0 `.olean`** 下，將 3 個純 `.seed` 引擎升級如下：
1. **`bench/showdown/lz4_seed.seed`**：以 `slice_load_u32_le` 取代手動 4-byte 讀取（XXH32 / 雜湊 / 匹配比對 / 4-byte 匹配延伸），並以 `slice_copy` 與 4-byte 非重疊 `slice_load_u32_le`+`slice_store_u32_le` 加速 literal 與 match 複製。
2. **`bench/showdown/zlib_inflate_seed.seed`**：加入純堆疊 **8-bit Huffman 查表**（**4 × `Arena<256>` = `1,024 B`** 分離 `ll_lo`/`ll_hi`/`d_lo`/`d_hi`，完全避免 Apple Clang `-ffreestanding` 對 ≥384B 陣列零化發出 `_bzero` libcall，且 `>8-bit` 碼或 EOF 邊界 cleanly fallback 至逐位元 `huff_decode`），搭配 64-bit `buf` 暫存器與 `slice_load_u32_le` 32-bit 一次補位、`slice_copy`（stored 與 match 複製）。
3. **`bench/showdown/png_seed.seed`**：`png_append_idat` 改用 `slice_copy`，並自動受惠於 `zlib_inflate_seed.seed` 的 8-bit LUT。

### v0.7 → v0.8 → v1.0 吞吐與延遲總表（同機 `run_showdown.sh` 實測）

| 指標 | Seed v0.7 | Seed v0.8 | Seed v1.0 | v1.0 / v0.8 | v1.0 / v0.7 | 關鍵對照（同輪實測） |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **`lz4_seed` 壓縮** | `1.23 MB/s` (`50,973.3 µs`) | `218.46 MB/s` (`286.1 µs`) | **`456.54 MB/s` (`136.9 µs`)** | **`2.09×`** | **`371.2×`** | `comp_bytes=20322`, `C_LZ4=973.14 MB/s` |
| **`lz4_seed` 解壓** | `92.29 MB/s` (`677.2 µs`) | `346.07 MB/s` (`180.6 µs`) | **`725.90 MB/s` (`86.1 µs`)** | **`2.10×`** | **`7.87×`** | `C_LZ4=5935.42 MB/s`, `RS_LZ4_FLEX=4449.45 MB/s` |
| **`mp4_h264_seed` 解析** | `2.14 µs/op` | `0.32 µs/op` | **`0.21 µs/op`** | **`1.52×`** | **`10.19×`** | `boxes=20`, `sps=p100_l40_1920x1080` |
| **`zlib_inflate_seed` mixed 解壓** | `155.32 MB/s` (`402.4 µs`) | `158.63 MB/s` (`394.0 µs`) | **`413.36 MB/s` (`151.2 µs`)** | **`2.61×`** | **`2.66×`** | **`1.96×` 快過 Node `fflate` (`210.54 MB/s`)**、**`5.32×` 快過 Bun (`77.67 MB/s`)** |
| **`zlib_inflate_seed` struct 解壓** | `281.28 MB/s` | `396.57 MB/s` | **`1,085.07 MB/s`** | **`2.74×`** | **`3.86×`** | **突破 1 GB/s**；**`3.46×` 快過 Node `fflate` (`313.49 MB/s`)**、**`10.04×` 快過 Bun (`108.11 MB/s`)** |
| **`png_seed` 128×128 RGBA** | `90.74 MB/s` (`688.8 µs`) | `104.83 MB/s` (`596.2 µs`) | **`142.76 MB/s` (`437.8 µs`)** | **`1.36×`** | **`1.57×`** | **`16.4×` 快過純 Python `pypng` (`8.69 MB/s`)** |
| **`bench_seed` 二進位** | `51,464 B` | `51,432 B` | **`51,432 B`** | `0 B` | `-32 B` | 4 套引擎全含，零 `-Wunused-*` 警告 |

> **互解狀態**：`ALL_SEED_SHOWDOWN_INTEROP_OK`、`C_DECODE_SEED_LZ4_OK in=20322 out=65536`、`xxh32=0x008557DD`、`fnv=0x3033F522A1F7572C`、`adler32=0xC192D7C1`、`interop_streams=10/10`、PNG `pixels=65536 fnv=0x9BF495BE4DD05925`。

### v1.0 NSW 與 `--ring0-strict` 嚴格裸機門禁（全 4 引擎 `ok=true`、`indirect_br=0`）

編譯條件：`./build/seed build <engine>.seed -o /tmp/r0_<name>.h --with-pod --ring0-strict` → `clang -std=c17 -O2 -ffreestanding -fno-builtin -fno-jump-tables -fno-stack-protector -mgeneral-regs-only -c` → `auditor asm --ring0-gate --no-path-leaks --strict`。

| 引擎 | `auditor bug --check-nsw --strict` | `insns` | `max_stack` | `undef` | `path_leaks` | `fp_simd` | `div` | `indirect_br` | `ok` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`lz4_seed`** | `functions=3 findings=0` | `1,108` | `96 B` | `0` | `0` | `0` | `0` | **`0`** | **`true`** |
| **`mp4_h264_seed`** | `functions=2 findings=0` | `1,615` | `368 B` | `0` | `0` | `0` | `0` | **`0`** | **`true`** |
| **`zlib_inflate_seed`** | `functions=3 findings=0` | `3,231` | `1,184 B` | `0` | `0` | `0` | `0` | **`0`** | **`true`** |
| **`png_seed`** | `functions=2 findings=0` | `3,794` | `1,184 B` | `0` | `0` | `0` | `0` | **`0`** | **`true`** |

### v1.0 WASM 1.0 3-Region 線性記憶體驗證（引用 `#35` `@verifier` 最終實測）

全 5 個模組通過 `auditor wasm --ring0 --no-path-leaks --strict`（`files=5 ok=true violations=0 imp=0 pages=4/4 f=0 simd=0 ci=0 grow=0 leaks=0`）與 Bun 實機執行（packed `Slice<T>` = `ptr | (len << 32)` ABI）：
- `build/v10_wasm_arena_struct.wasm`: **`2,070 B`** (`exp=7`) — `nested_arena=1 nested_struct=48 rt=211 ring_wrap=2000x[0x3c000..0x3ffd8]`
- `build/lz4_seed.wasm`: **`4,195 B`** (`exp=13`) — `xxh32=0x937BAD67 rt=55B->26B->55B`
- `build/mp4_h264_seed.wasm`: **`5,713 B`** (`exp=17`) — `boxes=2 sps=p100_l40_1920x1080`
- `build/zlib_inflate_seed.wasm`: **`9,433 B`** (`exp=26`) — `adler32=0x20567B01 inflate=60B->376B`
- `build/png_seed.wasm`: **`11,802 B`** (`exp=33`) — `4x4_rgba=64B exact=true`

---

## 11. v5.2.0 效能優化前後實測對照（P-Core Warmed + 3 後端優化 + `--ring0-strict`）

> **量測方法註記**：Apple Silicon 上剛編譯完的新二進位檔偶爾會被排進 E-core QoS（冷跑約慢 `2×`），所有對比數據均在 1–2 次 warm-up 後量測。

### 優化摘要
1. **`compiler/seed_emit_c17.c`**：僅在含 `Secret<T>` / `SEED_EFF_SECRET` 的函式輸出 `seed_secret_mux_u64` 與非短路 `seed_bool_and64/or64`；公開函式改用無 `__asm__` barrier 的 `seed_mux_u64` 與原生 `&&`/`||`；`seed_slice_copy_u8` 新增 8-byte Pure-GPR LE 字組迴圈（保留 `1..7` byte RLE 重疊語意）。
2. **`bench/showdown/lz4_seed.seed`**：匹配延伸改用 8-byte `slice_load_u64_le` + `ctz(d) >> 3`；非重疊 match copy (`off >= 8`) 改用 8-byte `slice_load/store_u64_le`。
3. **`bench/showdown/zlib_inflate_seed.seed`**：`dist >= 8` match copy 改用 8-byte `slice_load/store_u64_le`。
4. **`bench/showdown/png_seed.seed`**：將 `match ftype` 提出逐位元組迴圈（Filter 0 走 `slice_copy`），並加入 `Arena<64>` 4-bit nibble CRC-32 LUT（低於 Apple Clang `-ffreestanding` `_bzero` 閾值 `384 B`）。

### Before → After 吞吐與延遲（同機實測）

| 指標 | 優化前（P-core warmed） | 優化後（run 1 / 3× warmed 區間） | 變化 |
| :--- | ---: | ---: | ---: |
| **`lz4_seed` 壓縮** | `436.76–458.55 MB/s` | **`572.87 MB/s`** (`567.67–577.10`, `108.3–110.1 µs`) | **`+25.8%–31.1%`** |
| **`lz4_seed` 解壓** | `722.54–799.23 MB/s` | **`753.01 MB/s`** (`747.61–785.18`, `79.6–83.6 µs`) | 持平高檔 |
| **`mp4_h264_seed` 解析** | `0.20 µs` | **`0.21–0.24 µs`** | 持平 |
| **`zlib_inflate_seed` mixed 解壓** | `428.08–435.24 MB/s` | **`469.92 MB/s`** (`438.90–469.92`, `133.0–142.4 µs`) | **`+2.5%–8.0%`** |
| **`zlib_inflate_seed` struct 解壓** | `1,108.16–1,120.07 MB/s` | **`1,048.66 MB/s`** (`985.80–1,048.66`) | 仍破 1 GB/s |
| **`png_seed` 128×128 RGBA** | `146.10 MB/s` (`427.8 µs`) | **`169.74 MB/s`** (`168.01–169.74`, `368.2–372.0 µs`) | **`+16.2%`** |
| **`bench_seed` 二進位** | `51,432 B` | **`51,528 B`** | `+96 B` |

> 同輪對照：`C_LZ4=1,316.48 / 6,449.95 MB/s`、`RS_LZ4_FLEX=1,289.53 / 4,435.25 MB/s`、`C_ZLIB=1,255.52 / 4,228.69 MB/s`、`TS_FFLATE (Node)=211.11 / 329.41 MB/s`、`TS_FFLATE (Bun)=80.08 / 111.98 MB/s`、`C_LIBPNG=563.37 MB/s`、`PY_PYPNG=8.74 MB/s`；互解 `ALL_SEED_SHOWDOWN_INTEROP_OK`、`C_DECODE_SEED_LZ4_OK`。

### v5.2.0 `--ring0-strict` 嚴格裸機驗證（`auditor asm --ring0-gate --no-path-leaks --strict` + `auditor bug --check-nsw --strict`）

| 引擎（Wrapper Entry） | `functions` | `insns` | `max_stack` | `undef` | `path_leaks` | `fp_simd` | `div` | `indirect_br` | `nsw findings` | `ok` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`lz4_seed`** (`xxh32/comp/dec`) | `4` | `1,095` | `96 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`mp4_h264_seed`** (`h264_parse_sps`) | `1` | `1,040` | `32 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`zlib_inflate_seed`** (`adler/inflate/zlib`) | `5` | `3,134` | `1,136 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`png_seed`** (`png_decode`) | `2` | `3,775` | `1,136 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |

---

## 12. v5.4.0 Proof-Carrying Static Bounds Elimination (`BOUNDS_PROVED`) 實測對照

Seed v5.4.0 在不修改任何一行既有 Showdown `.seed` 引擎程式碼的前提下，於 AIR 靜態區間與守衛證明器（[`spec/SeedBoundsProof.lean`](../spec/SeedBoundsProof.lean) 38 條 Pure-`Init` 定理）中自動標記 `SEED_NODE_BOUNDS_PROVED`：凡由 `Fin<N>`、`step(N)`、`Arena<N>` 長度或 `if off + w <= slice_len(s)` 靜態保證不越界之索引與批次讀寫，於 C17 與 ARM64 後端皆零分支直讀直寫（未證明節點則 100% 保留安全邊界檢查）。

### 既有 4 套引擎靜態邊界證明覆蓋（`seed check --bounds-report`）

| 引擎 | `proved` | `unproved` | `total` | `oob` |
| :--- | ---: | ---: | ---: | ---: |
| `lz4_seed.seed` | **`42`** | `21` | `63` | **`0`** |
| `mp4_h264_seed.seed` | **`57`** | `3` | `60` | **`0`** |
| `zlib_inflate_seed.seed` | **`32`** | `126` | `158` | **`0`** |
| `png_seed.seed` | **`44`** | `147` | `191` | **`0`** |

### Before → After 吞吐與延遲（3× Warmed `bench_seed` 同機實測）

| 指標 | v5.2.0 優化後（warmed） | **v5.4.0 `BOUNDS_PROVED`（3× warmed 區間）** | 變化 |
| :--- | ---: | ---: | ---: |
| **`lz4_seed` 壓縮** | `572.87 MB/s` (`108.3–110.1 µs`) | **`646.33–649.01 MB/s`** (`615.76–649.01`, `96.3–101.5 µs`) | **`+13.3%`** |
| **`lz4_seed` 解壓** | `753.01 MB/s` (`79.6–83.6 µs`) | **`730.14–772.56 MB/s`** (`80.9–85.6 µs`) | 持平高檔 |
| **`mp4_h264_seed` 解析** | `0.21 µs/op` | **`0.18 µs/op`** | **`-14.3%`（更快）** |
| **`zlib_inflate_seed` mixed 解壓** | `469.92 MB/s` (`133.0–142.4 µs`) | **`460.91–475.65 MB/s`** (`131.4–135.6 µs`) | **`+1.2%`** |
| **`zlib_inflate_seed` struct 解壓** | `1,048.66 MB/s` | **`1,096.49 MB/s`** | **`+4.6%`** |
| **`png_seed` 128×128 RGBA** | `169.74 MB/s` (`368.2–372.0 µs`) | **`175.27–176.95 MB/s`** (`353.2–356.6 µs`) | **`+4.2%`** |
| **`bench_seed` 二進位** | `51,528 B` | **`51,528 B`** | `0 B` |

> 同輪對照：`C_LZ4=1,315.37 / 6,544.50 MB/s`、`RS_LZ4_FLEX=1,385.49 / 4,540.30 MB/s`、`C_ZLIB=1,288.66 / 4,292.58 MB/s`、`TS_FFLATE (Node)=217.31 / 333.48 MB/s`、`TS_FFLATE (Bun)=82.72 / 114.76 MB/s`、`C_LIBPNG=570.78 MB/s`、`PY_PYPNG=8.90 MB/s`；互解 `ALL_SEED_SHOWDOWN_INTEROP_OK`、`C_DECODE_SEED_LZ4_OK`。

### v5.4.0 `--ring0-strict` 嚴格裸機驗證（指令數同步下降，全 4 引擎 `ok=true`、`findings=0`）

| 引擎（Wrapper Entry） | `functions` | `insns` (vs v5.2.0) | `max_stack` | `undef` | `path_leaks` | `fp_simd` | `div` | `indirect_br` | `nsw findings` | `ok` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`lz4_seed`** (`xxh32/comp/dec`) | `4` | **`1,092`** (`-3`) | `96 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`mp4_h264_seed`** (`mp4/sps`) | `2` | **`1,162`** | `368 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`zlib_inflate_seed`** (`adler/zlib`) | `3` | **`2,993`** (`-141`) | `1,136 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
| **`png_seed`** (`png_decode`) | `2` | **`3,668`** (`-107`) | `1,136 B` | `0` | `0` | `0` | `0` | `0` | `0` | **`true`** |
