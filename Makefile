# SPDX-License-Identifier: MIT
CC ?= clang
LEAN ?= $(or $(shell command -v lean 2>/dev/null),$(wildcard $(HOME)/.elan/bin/lean))
AUDITOR ?= $(shell command -v auditor 2>/dev/null || ([ -x ../nature/Auditor/build/auditor ] && echo ../nature/Auditor/build/auditor))
INFO_BIN ?= $(shell command -v info 2>/dev/null || ([ -x ../nature/INFO/build/info ] && echo ../nature/INFO/build/info))
BUN ?= $(shell command -v bun 2>/dev/null)
NCPU ?= $(shell sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)
BUILD := build
OBJ_DIR := $(BUILD)/obj
CFLAGS := -std=c17 -O2 -Wall -Wextra -Werror

SEED_SRCS := compiler/seed_sdag.c compiler/seed_lens.c compiler/seed_air.c \
             compiler/seed_diag.c compiler/seed_emit_c17.c compiler/seed_emit_lean.c \
             compiler/seed_emit_wasm.c compiler/seed_emit_ts.c compiler/seed_emit_wgsl.c \
             compiler/seed_mdl.c compiler/seed_audit_lean.c compiler/seed_vcs.c \
             compiler/seed_runner.c compiler/seed_interp.c compiler/seed_pkg.c \
             compiler/seed_mcp.c compiler/seed_lsp.c compiler/seed_synth.c \
             compiler/seed_egraph.c compiler/seed_smt.c compiler/seed_cegar.c \
             compiler/seed_evidence.c compiler/seed_causal.c compiler/seed_rev.c \
             compiler/seed_project.c compiler/seed_basis.c \
             compiler/seed_cli.c
SEED_OBJS := $(patsubst compiler/%.c,$(OBJ_DIR)/%.o,$(SEED_SRCS))

PREFIX ?= /usr/local
.PHONY: all fast verify-all test test-vcs verify verify-v02 verify-v05 verify-v06 verify-v07 verify-v08 verify-v10 verify-v20 verify-v21 verify-v22 verify-v30 verify-v31 verify-v40 fuzz install poc selfhost selfhost-sdag clean

all: $(BUILD)/seed $(BUILD)/gen_rs_tables $(BUILD)/riemann_verifier $(BUILD)/poc2_unified_sdag $(BUILD)/sound_epistemic_gen.h $(BUILD)/bloom_spatial_gen.h $(BUILD)/sdag_codec_gen.h

$(BUILD)/sdag_codec_gen.h: $(BUILD)/seed selfhost/sdag_codec.seed
	./$(BUILD)/seed build selfhost/sdag_codec.seed -o $@ --with-pod

$(BUILD)/sound_epistemic_gen.h: $(BUILD)/seed std/sound_epistemic.seed
	./$(BUILD)/seed build std/sound_epistemic.seed -o $@ --with-pod

$(BUILD)/bloom_spatial_gen.h: $(BUILD)/seed std/bloom_spatial.seed
	./$(BUILD)/seed build std/bloom_spatial.seed -o $@ --with-pod

$(BUILD) $(OBJ_DIR):
	@mkdir -p $@

$(OBJ_DIR)/%.o: compiler/%.c compiler/seed_common.h | $(OBJ_DIR)
	$(CC) $(CFLAGS) -c $< -o $@

$(BUILD)/seed: $(SEED_OBJS) | $(BUILD)
	$(CC) $(CFLAGS) $(SEED_OBJS) -o $@

$(BUILD)/gen_rs_tables: tools/gen_rs_tables.c | $(BUILD)
	$(CC) $(CFLAGS) $< -o $@

poc/riemann_tables.h: $(BUILD)/gen_rs_tables
	./$(BUILD)/gen_rs_tables

$(BUILD)/riemann_seed_gen.h: $(BUILD)/seed poc/riemann_siegel.seed
	./$(BUILD)/seed build poc/riemann_siegel.seed -o $@ --with-pod

$(BUILD)/riemann_ring0.o: poc/riemann_ring0.c $(BUILD)/riemann_seed_gen.h poc/riemann_tables.h std/seed_ring0_stdlib.h
	$(CC) $(CFLAGS) -ffreestanding -fno-builtin -mgeneral-regs-only -c poc/riemann_ring0.c -o $@

$(BUILD)/riemann_verifier: poc/riemann_host.c $(BUILD)/riemann_ring0.o $(BUILD)/riemann_seed_gen.h
	$(CC) $(CFLAGS) poc/riemann_host.c $(BUILD)/riemann_ring0.o -o $@

$(BUILD)/unified_sdag_gen.h: $(BUILD)/seed poc/unified_sdag_codec.seed
	./$(BUILD)/seed build poc/unified_sdag_codec.seed -o $@ --with-pod

$(BUILD)/poc2_unified_sdag: poc/unified_sdag_host.c $(BUILD)/unified_sdag_gen.h $(OBJ_DIR)/seed_sdag.o $(OBJ_DIR)/seed_lens.o $(OBJ_DIR)/seed_air.o
	$(CC) $(CFLAGS) poc/unified_sdag_host.c $(OBJ_DIR)/seed_sdag.o $(OBJ_DIR)/seed_lens.o $(OBJ_DIR)/seed_air.o -o $@

fast: $(BUILD)/seed
	@for f in tests/adversarial/*.seed; do \
		if ./$(BUILD)/seed check --agent "$$f" >/dev/null 2>&1; then \
			echo "FAIL: adversarial $$f passed unexpectedly"; exit 1; \
		fi; \
	done
	@for f in tests/valid/core_kernel.seed tests/valid/v21_syntax_and_sat.seed tests/valid/v22_universal_proofs.seed std/core/galois.seed std/core/adelic_crt.seed poc/decoherence_witness.seed; do \
		./$(BUILD)/seed test "$$f"; \
	done
	@for f in tests/valid/v22_universal_proofs.seed std/core/galois.seed std/core/adelic_crt.seed poc/decoherence_witness.seed; do \
		./$(BUILD)/seed prove "$$f" --strict; \
	done
	@./$(BUILD)/seed cegar guard tests/adversarial_prove/25_false_property_int64_min.seed

verify-all:
	$(MAKE) -j$(NCPU) verify verify-v02 verify-v05 verify-v06 verify-v07 verify-v08 verify-v10 verify-v20 verify-v21 verify-v22 verify-v30 verify-v31 verify-v40 selfhost selfhost-sdag

test-vcs: all
	@./tests/test_vcs.sh

test: all test-vcs
	@./$(BUILD)/seed >/dev/null 2>&1 || true
	@for f in tests/adversarial/*.seed; do \
		if ./$(BUILD)/seed check --agent "$$f" >/dev/null 2>&1; then \
			echo "FAIL: adversarial $$f passed unexpectedly"; exit 1; \
		fi; \
	done
	@./$(BUILD)/seed check --agent tests/valid/core_kernel.seed
	@./$(BUILD)/seed fix --safe tests/valid/needs_autofix.seed -o $(BUILD)/fixed.seed
	@./$(BUILD)/seed check --agent $(BUILD)/fixed.seed
	@./$(BUILD)/seed check --agent std/jet2.seed
	@./$(BUILD)/seed check --agent std/searu.seed
	@./$(BUILD)/seed check --agent std/lifting_fwht.seed
	@./$(BUILD)/seed emit-wasm std/math_ring0.seed -o $(BUILD)/std_math.wasm
	@./$(BUILD)/seed emit-wasm std/superpos.seed -o $(BUILD)/std_superpos.wasm
	@./$(BUILD)/seed emit-wasm std/jet2.seed -o $(BUILD)/std_jet2.wasm
	@./$(BUILD)/seed emit-wasm std/searu.seed -o $(BUILD)/std_searu.wasm
	@./$(BUILD)/seed emit-wasm std/lifting_fwht.seed -o $(BUILD)/std_lifting_fwht.wasm
	@./$(BUILD)/seed emit-wasm std/info_unitary.seed -o $(BUILD)/std_info_unitary.wasm
	@./$(BUILD)/seed emit-wasm std/sound_epistemic.seed -o $(BUILD)/std_sound_epistemic.wasm
	@./$(BUILD)/seed emit-wasm std/bloom_spatial.seed -o $(BUILD)/std_bloom_spatial.wasm
	@./$(BUILD)/seed emit-wasm poc/luna1849_ledger.seed -o $(BUILD)/luna1849_ledger.wasm
	@./$(BUILD)/seed emit-wasm poc/riemann_siegel.seed -o $(BUILD)/riemann_siegel.wasm
	@./$(BUILD)/seed emit-pod std/pod.seed -o $(BUILD)/std_pod.mjs
	@if [ -n "$(BUN)" ] && command -v "$(BUN)" >/dev/null 2>&1; then \
		"$(BUN)" tests/test_wasm_bun.mjs; \
	else \
		echo "SKIP: bun not found (skipping tests/test_wasm_bun.mjs)"; \
	fi

verify: all test
	$(LEAN) -DwarningAsError=true spec/SeedCalculus.lean
	$(AUDITOR) lean --pure-init --no-olean --strict spec/SeedCalculus.lean
	./$(BUILD)/seed audit-lean spec/SeedCalculus.lean --strict
	$(AUDITOR) bug --check-nsw --strict compiler
	$(AUDITOR) bug --check-nsw --strict poc/riemann_ring0.c
	$(AUDITOR) asm --ring0-gate --no-path-leaks --strict $(BUILD)/riemann_ring0.o
	$(AUDITOR) wasm $(BUILD)/std_math.wasm $(BUILD)/std_superpos.wasm $(BUILD)/std_jet2.wasm $(BUILD)/std_searu.wasm $(BUILD)/std_lifting_fwht.wasm $(BUILD)/std_info_unitary.wasm $(BUILD)/std_sound_epistemic.wasm $(BUILD)/std_bloom_spatial.wasm $(BUILD)/luna1849_ledger.wasm $(BUILD)/riemann_siegel.wasm --ring0 --no-path-leaks --strict
	$(AUDITOR) gpu poc/gpu_warp_safe.wgsl --strict
	$(AUDITOR) scan -C . --bugs --strict

verify-v02: all test
	./$(BUILD)/seed build std/jet2.seed -o $(BUILD)/jet2_gen.h --with-pod
	./$(BUILD)/seed emit-lean std/jet2.seed -o $(BUILD)/jet2_spec.lean
	./$(BUILD)/seed build std/searu.seed -o $(BUILD)/searu_gen.h --with-pod
	./$(BUILD)/seed emit-lean std/searu.seed -o $(BUILD)/searu_spec.lean
	./$(BUILD)/seed build std/lifting_fwht.seed -o $(BUILD)/lifting_fwht_gen.h --with-pod
	./$(BUILD)/seed emit-lean std/lifting_fwht.seed -o $(BUILD)/lifting_fwht_spec.lean
	./$(BUILD)/seed emit-lean poc/riemann_siegel.seed -o $(BUILD)/riemann_spec.lean
	printf '%s\n' $(BUILD)/jet2_spec.lean $(BUILD)/searu_spec.lean $(BUILD)/lifting_fwht_spec.lean $(BUILD)/riemann_spec.lean | xargs -P $(NCPU) -n 1 $(LEAN) -DwarningAsError=true
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/jet2_spec.lean $(BUILD)/searu_spec.lean $(BUILD)/lifting_fwht_spec.lean $(BUILD)/riemann_spec.lean

verify-v05: all test
	@bash tests/test_v05.sh
	./$(BUILD)/seed build std/info_unitary.seed -o $(BUILD)/info_unitary_gen.h --with-pod
	./$(BUILD)/seed emit-lean std/info_unitary.seed -o $(BUILD)/info_unitary_spec.lean
	./$(BUILD)/seed emit-lean std/sound_epistemic.seed -o $(BUILD)/sound_epistemic_spec.lean
	./$(BUILD)/seed emit-lean std/bloom_spatial.seed -o $(BUILD)/bloom_spatial_spec.lean
	./$(BUILD)/seed emit-wgsl std/bloom_spatial.seed -o $(BUILD)/bloom_spatial.wgsl
	$(AUDITOR) gpu $(BUILD)/bloom_spatial.wgsl --strict
	printf '%s\n' $(BUILD)/info_unitary_spec.lean $(BUILD)/sound_epistemic_spec.lean $(BUILD)/bloom_spatial_spec.lean | xargs -P $(NCPU) -n 1 $(LEAN) -DwarningAsError=true
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/info_unitary_spec.lean $(BUILD)/sound_epistemic_spec.lean $(BUILD)/bloom_spatial_spec.lean
	./$(BUILD)/seed audit-lean $(BUILD)/info_unitary_spec.lean --strict
	./$(BUILD)/seed audit-lean $(BUILD)/sound_epistemic_spec.lean --strict
	./$(BUILD)/seed audit-lean $(BUILD)/bloom_spatial_spec.lean --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_gl_add --o3 --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_gl_sub --o3 --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_gl_neg --o3 --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_gl_reduce128 --o3 --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_gl_mul --o3 --strict
	$(AUDITOR) ct tests/v05_ct_refine_harness.c --fn exp_ascon_p12 --o3 --strict
	$(AUDITOR) refine tests/v05_ct_refine_harness.c --fn exp_b4_neg --spec $(BUILD)/sound_epistemic_spec.lean --spec-fn seed_fn_b4_neg --opt O2 --asm --strict
	$(AUDITOR) refine tests/v05_ct_refine_harness.c --fn exp_hohfeld_dual --spec $(BUILD)/sound_epistemic_spec.lean --spec-fn seed_fn_hohfeld_dual --opt O2 --asm --strict
	$(AUDITOR) refine tests/v05_ct_refine_harness.c --fn exp_z4_coboundary_face --spec $(BUILD)/sound_epistemic_spec.lean --spec-fn seed_fn_z4_coboundary_face --opt O2 --asm --strict
	$(AUDITOR) refine tests/v05_ct_refine_harness.c --fn exp_gl_is_canonical --spec $(BUILD)/sound_epistemic_spec.lean --spec-fn seed_fn_gl_is_canonical --opt O2 --asm --strict
	$(AUDITOR) refine tests/v05_ct_refine_harness.c --fn exp_bloom_ground_pack --spec $(BUILD)/bloom_spatial_spec.lean --spec-fn seed_fn_bloom_ground_pack --opt O2 --asm --strict

verify-v06: all test
	@bash tests/test_pkg_mcp.sh
	@for f in std/core/*.seed; do \
		echo "=== seed test $$f ==="; \
		./$(BUILD)/seed test "$$f"; \
	done
	@for f in apps/*/*.seed; do \
		echo "=== seed test $$f ==="; \
		./$(BUILD)/seed test "$$f"; \
	done
	@echo "=== seed run apps/ledger_engine/main.seed ==="
	./$(BUILD)/seed run apps/ledger_engine/main.seed
	./$(BUILD)/seed pkg check --dir apps/ledger_engine
	./$(BUILD)/seed fmt apps/ledger_engine/main.seed -o $(BUILD)/fmt_check_v06.seed
	./$(BUILD)/seed fmt $(BUILD)/fmt_check_v06.seed --check
	./$(BUILD)/seed emit-wasm apps/sdag_decoder_seed/sdag_verify.seed -o $(BUILD)/sdag_verify.wasm
	$(AUDITOR) wasm $(BUILD)/sdag_verify.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-wgsl std/core/spatial.seed -o $(BUILD)/core_spatial.wgsl
	$(AUDITOR) gpu $(BUILD)/core_spatial.wgsl --strict
	$(AUDITOR) bug --check-nsw --strict compiler
	$(AUDITOR) scan -C . --bugs --strict

verify-v07: all test
	./$(BUILD)/seed check --agent selfhost/sdag_codec.seed
	./$(BUILD)/seed test selfhost/sdag_codec.seed
	./$(BUILD)/seed check --agent apps/stream_codec/codec.seed
	./$(BUILD)/seed test apps/stream_codec/codec.seed
	./$(BUILD)/seed run apps/stream_codec/codec.seed
	./$(BUILD)/seed phase std/info_unitary.seed
	./$(BUILD)/seed phase std/sound_epistemic.seed
	./$(BUILD)/seed phase selfhost/sdag_codec.seed
	./$(BUILD)/seed phase apps/stream_codec/codec.seed
	@OUT19=$$(./$(BUILD)/seed check --agent tests/adversarial/19_immutable_slice_write.seed 2>&1 || true); \
	 echo "$$OUT19" | grep -q "E0304" || (echo "FAIL: expected E0304: $$OUT19"; exit 1)
	@OUT20=$$(./$(BUILD)/seed check --agent tests/adversarial/20_phase_linear_violation.seed 2>&1 || true); \
	 echo "$$OUT20" | grep -q "E0413" || (echo "FAIL: expected E0413: $$OUT20"; exit 1)
	$(CC) $(CFLAGS) tests/test_sdag_parity.c $(OBJ_DIR)/seed_sdag.o $(OBJ_DIR)/seed_lens.o $(OBJ_DIR)/seed_air.o $(OBJ_DIR)/seed_diag.o -o $(BUILD)/test_sdag_parity
	./$(BUILD)/test_sdag_parity
	@printf '%s\n' \
	  '#include "sdag_codec_gen.h"' \
	  'uint64_t exp_zz_enc(uint64_t u) { return seed_fn_sdag_zigzag_enc(u); }' \
	  'uint64_t exp_zz_dec(uint64_t z) { return seed_fn_sdag_zigzag_dec(z); }' \
	  'seed_pod_LebRes exp_leb_put(seed_slice_u8_t d, uint64_t p, uint64_t v) { return seed_fn_sdag_leb_put(d, p, v); }' \
	  'seed_pod_LebRes exp_leb_get(seed_slice_u8_t s, uint64_t p) { return seed_fn_sdag_leb_get(s, p); }' \
	  'uint64_t exp_fnv(seed_slice_u8_t d) { return seed_fn_sdag_fnv1a64(d); }' \
	  'uint64_t exp_crc(seed_slice_u8_t d) { return seed_fn_sdag_crc32_ieee(d); }' \
	  'uint64_t exp_whdr(seed_slice_u8_t d, const seed_pod_SdagHdr *h) { return seed_fn_sdag_write_hdr(d, h); }' \
	  'seed_pod_HdrCheck exp_vhdr(seed_slice_u8_t s, uint64_t n) { return seed_fn_sdag_verify_hdr(s, n); }' \
	  'uint64_t exp_denc(seed_slice_u32_t v, seed_slice_u8_t d) { return seed_fn_sdag_delta_encode_u32(v, d); }' \
	  'uint64_t exp_ddec(seed_slice_u8_t s, uint64_t c, seed_slice_u32_t o) { return seed_fn_sdag_delta_decode_u32(s, c, o); }' \
	  > $(BUILD)/sdag_codec_audit.c
	$(AUDITOR) bug --check-nsw --strict $(BUILD)/sdag_codec_audit.c

verify-v08: all test
	./$(BUILD)/seed check --agent tests/valid/v08_features.seed
	./$(BUILD)/seed test tests/valid/v08_features.seed
	@OUT21=$$(./$(BUILD)/seed check --agent tests/adversarial/21_secret_step_where.seed 2>&1 || true); \
	 echo "$$OUT21" | grep -q "E0203" || (echo "FAIL: expected E0203: $$OUT21"; exit 1)
	./$(BUILD)/seed lens to-sdag tests/valid/v08_features.seed -o $(BUILD)/v08.sdgc --col --with-decls
	./$(BUILD)/seed lens to-seed $(BUILD)/v08.sdgc -o $(BUILD)/v08_rt.seed
	./$(BUILD)/seed check --agent $(BUILD)/v08_rt.seed
	./$(BUILD)/seed emit-wasm tests/valid/v08_features.seed -o $(BUILD)/v08_features.wasm
	$(AUDITOR) wasm $(BUILD)/v08_features.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-wasm bench/showdown/lz4_seed.seed -o $(BUILD)/v08_lz4_seed.wasm
	$(AUDITOR) wasm $(BUILD)/v08_lz4_seed.wasm --ring0 --no-path-leaks --strict

verify-v10: all test
	./$(BUILD)/seed check --agent tests/valid/v10_slice_io.seed
	./$(BUILD)/seed test tests/valid/v10_slice_io.seed
	./$(BUILD)/seed check --agent tests/valid/v10_wasm_arena_struct.seed
	./$(BUILD)/seed test tests/valid/v10_wasm_arena_struct.seed
	./$(BUILD)/seed check --agent tests/valid/v10_lean_proj.seed
	./$(BUILD)/seed test tests/valid/v10_lean_proj.seed
	@OUT22=$$(./$(BUILD)/seed check --agent tests/adversarial/22_immutable_slice_copy.seed 2>&1 || true); \
	 echo "$$OUT22" | grep -q "E0304" || (echo "FAIL: expected E0304: $$OUT22"; exit 1)
	@OUT23=$$(./$(BUILD)/seed check --agent tests/adversarial/23_hostio_in_ring0.seed 2>&1 || true); \
	 echo "$$OUT23" | grep -q "E0403" || (echo "FAIL: expected E0403: $$OUT23"; exit 1)
	@OUT24=$$(./$(BUILD)/seed check --agent tests/adversarial/24_local_cap_exceeded.seed 2>&1 || true); \
	 echo "$$OUT24" | grep -q "E0603" || (echo "FAIL: expected E0603: $$OUT24"; exit 1)
	./$(BUILD)/seed build tests/valid/v10_slice_io.seed -o $(BUILD)/v10_slice_io.h --with-pod --ring0-strict --lib $(BUILD)/v10_lib.a
	@test -s $(BUILD)/v10_lib.a
	./$(BUILD)/seed emit-wasm tests/valid/v10_wasm_arena_struct.seed -o $(BUILD)/v10_wasm_arena_struct.wasm
	./$(BUILD)/seed emit-wasm bench/showdown/lz4_seed.seed -o $(BUILD)/v10_lz4_seed.wasm
	./$(BUILD)/seed emit-wasm bench/showdown/mp4_h264_seed.seed -o $(BUILD)/mp4_h264_seed.wasm
	./$(BUILD)/seed emit-wasm bench/showdown/zlib_inflate_seed.seed -o $(BUILD)/zlib_inflate_seed.wasm
	./$(BUILD)/seed emit-wasm bench/showdown/png_seed.seed -o $(BUILD)/png_seed.wasm
	$(AUDITOR) wasm $(BUILD)/v10_wasm_arena_struct.wasm $(BUILD)/v10_lz4_seed.wasm $(BUILD)/mp4_h264_seed.wasm $(BUILD)/zlib_inflate_seed.wasm $(BUILD)/png_seed.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-lean tests/valid/v10_lean_proj.seed -o $(BUILD)/v10_lean_proj.lean
	$(LEAN) -DwarningAsError=true $(BUILD)/v10_lean_proj.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v10_lean_proj.lean
	./$(BUILD)/seed audit-lean $(BUILD)/v10_lean_proj.lean --strict

verify-v20: all test
	@echo "=== v2.0 Pillar 1: seed synth + Auto-Synthesized Riemann-Siegel PoC-3 ==="
	./$(BUILD)/seed synth poc/riemann_synth.smath -o $(BUILD)/riemann_synth.seed --lean-cert $(BUILD)/riemann_synth_cert.lean
	./$(BUILD)/seed check --agent $(BUILD)/riemann_synth.seed
	./$(BUILD)/seed test $(BUILD)/riemann_synth.seed
	$(LEAN) -DwarningAsError=true $(BUILD)/riemann_synth_cert.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/riemann_synth_cert.lean
	./$(BUILD)/seed audit-lean $(BUILD)/riemann_synth_cert.lean --strict
	./$(BUILD)/seed build poc/riemann_synth_bridge.seed -o $(BUILD)/riemann_synth_gen.h --with-pod
	$(CC) $(CFLAGS) -DSEED_RIEMANN_GEN_HDR='"../build/riemann_synth_gen.h"' -ffreestanding -fno-builtin -mgeneral-regs-only -c poc/riemann_ring0.c -o $(BUILD)/riemann_synth_ring0.o
	$(AUDITOR) asm --ring0-gate --no-path-leaks --strict $(BUILD)/riemann_synth_ring0.o
	$(CC) $(CFLAGS) poc/riemann_host.c $(BUILD)/riemann_synth_ring0.o -o $(BUILD)/riemann_synth_verifier
	./$(BUILD)/riemann_synth_verifier 10000
	@echo "=== v2.0 Pillar 2: Zero-Heap SDAG E-Graph (MDL x Phase) ==="
	./$(BUILD)/seed opt tests/valid/v20_egraph_opt.seed -o $(BUILD)/v20_egraph_out.seed --egraph --stats --lean-cert $(BUILD)/v20_egraph_cert.lean
	./$(BUILD)/seed check --agent $(BUILD)/v20_egraph_out.seed
	./$(BUILD)/seed test $(BUILD)/v20_egraph_out.seed
	./$(BUILD)/seed phase $(BUILD)/v20_egraph_out.seed --strict-phase
	$(LEAN) -DwarningAsError=true $(BUILD)/v20_egraph_cert.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v20_egraph_cert.lean
	./$(BUILD)/seed audit-lean $(BUILD)/v20_egraph_cert.lean --strict
	@echo "=== v2.0 Dogfood Regressions (C17 shadow, E-Graph alias, Lean step name) ==="
	./$(BUILD)/seed check --agent tests/valid/v20_compiler_regressions.seed
	./$(BUILD)/seed test tests/valid/v20_compiler_regressions.seed
	./$(BUILD)/seed opt tests/valid/v20_compiler_regressions.seed -o $(BUILD)/v20_reg_opt.seed --egraph --stats --lean-cert $(BUILD)/v20_reg_cert.lean
	./$(BUILD)/seed check --agent $(BUILD)/v20_reg_opt.seed
	./$(BUILD)/seed test $(BUILD)/v20_reg_opt.seed
	./$(BUILD)/seed emit-wasm $(BUILD)/v20_reg_opt.seed -o $(BUILD)/v20_reg_opt.wasm
	$(AUDITOR) wasm $(BUILD)/v20_reg_opt.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-lean tests/valid/v20_compiler_regressions.seed -o $(BUILD)/v20_reg.lean
	$(LEAN) -DwarningAsError=true $(BUILD)/v20_reg.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v20_reg.lean
	./$(BUILD)/seed audit-lean $(BUILD)/v20_reg.lean --strict
	@echo "=== v2.0 Pillar 3: Finite Adelic CRT / RNS Arithmetic ==="
	./$(BUILD)/seed check --agent std/core/adelic_crt.seed
	./$(BUILD)/seed test std/core/adelic_crt.seed
	./$(BUILD)/seed emit-wasm std/core/adelic_crt.seed -o $(BUILD)/adelic_crt.wasm
	$(AUDITOR) wasm $(BUILD)/adelic_crt.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-wgsl std/core/adelic_crt.seed -o $(BUILD)/adelic_crt.wgsl
	$(AUDITOR) gpu $(BUILD)/adelic_crt.wgsl --strict

FUZZ_DEPS := $(OBJ_DIR)/seed_sdag.o $(OBJ_DIR)/seed_lens.o $(OBJ_DIR)/seed_air.o $(OBJ_DIR)/seed_diag.o $(OBJ_DIR)/seed_emit_c17.o $(OBJ_DIR)/seed_emit_lean.o $(OBJ_DIR)/seed_emit_wasm.o $(OBJ_DIR)/seed_egraph.o $(OBJ_DIR)/seed_smt.o
$(BUILD)/seed_diff_fuzz: tools/seed_diff_fuzz.c $(FUZZ_DEPS) compiler/seed_common.h | $(BUILD)
	$(CC) $(CFLAGS) tools/seed_diff_fuzz.c $(FUZZ_DEPS) -o $@

fuzz: $(BUILD)/seed_diff_fuzz
	LEAN="$(LEAN)" AUDITOR="$(AUDITOR)" ./$(BUILD)/seed_diff_fuzz 1200 100

verify-v21: all test $(BUILD)/seed_diff_fuzz
	@echo "=== v2.1 Component 1: Parser Newline + WASM sat+/sat- + --wasm-pages ==="
	./$(BUILD)/seed check --agent tests/valid/v21_syntax_and_sat.seed
	./$(BUILD)/seed test tests/valid/v21_syntax_and_sat.seed
	./$(BUILD)/seed emit-wasm tests/valid/v21_syntax_and_sat.seed -o $(BUILD)/v21_syntax_and_sat.wasm
	./$(BUILD)/seed emit-wasm tests/valid/v21_syntax_and_sat.seed --wasm-pages 8 -o $(BUILD)/v21_syntax_and_sat_p8.wasm
	$(AUDITOR) wasm $(BUILD)/v21_syntax_and_sat.wasm $(BUILD)/v21_syntax_and_sat_p8.wasm --ring0 --no-path-leaks --strict
	@echo "=== v2.1 Component 2: Lean 4 Auto-KAT Theorems & Coverage ==="
	./$(BUILD)/seed emit-lean tests/valid/v21_syntax_and_sat.seed -o $(BUILD)/v21_syntax_and_sat.lean
	$(LEAN) -DwarningAsError=true $(BUILD)/v21_syntax_and_sat.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v21_syntax_and_sat.lean
	@OUT_AL=$$(./$(BUILD)/seed audit-lean $(BUILD)/v21_syntax_and_sat.lean --strict); \
	 echo "$$OUT_AL"; \
	 echo "$$OUT_AL" | grep -qE "emitted=[0-9]+/[0-9]+"; \
	 echo "$$OUT_AL" | grep -qE "theorems=[1-9]"
	./$(BUILD)/seed check --agent tests/valid/v21_fuzz_regressions.seed
	./$(BUILD)/seed test tests/valid/v21_fuzz_regressions.seed
	./$(BUILD)/seed opt tests/valid/v21_fuzz_regressions.seed -o $(BUILD)/v21_reg_opt.seed --egraph --stats
	./$(BUILD)/seed check --agent $(BUILD)/v21_reg_opt.seed
	./$(BUILD)/seed test $(BUILD)/v21_reg_opt.seed
	./$(BUILD)/seed emit-wasm $(BUILD)/v21_reg_opt.seed -o $(BUILD)/v21_reg_opt.wasm
	$(AUDITOR) wasm $(BUILD)/v21_reg_opt.wasm --ring0 --no-path-leaks --strict
	./$(BUILD)/seed emit-lean tests/valid/v21_fuzz_regressions.seed -o $(BUILD)/v21_fuzz_regressions.lean
	$(LEAN) -DwarningAsError=true $(BUILD)/v21_fuzz_regressions.lean
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v21_fuzz_regressions.lean
	./$(BUILD)/seed audit-lean $(BUILD)/v21_fuzz_regressions.lean --strict
	@echo "=== v2.1 Component 3: Zero-Glue TypeScript Host SDK (emit-ts) ==="
	./$(BUILD)/seed emit-ts tests/valid/v21_syntax_and_sat.seed -o $(BUILD)/v21_sat_sdk.ts
	./$(BUILD)/seed emit-ts tests/valid/v10_wasm_arena_struct.seed --wasm-pages 8 -o $(BUILD)/v21_arena_sdk.ts
	@if [ -n "$(BUN)" ] && command -v "$(BUN)" >/dev/null 2>&1; then \
		"$(BUN)" -e "import { createIsolatedInstance, WASM_PAGES, HOST_MEM_LIMIT } from './$(BUILD)/v21_arena_sdk.ts'; const inst = createIsolatedInstance(); if (WASM_PAGES !== 8 || HOST_MEM_LIMIT !== 458752) throw new Error('pages mismatch'); const u8 = inst.viewU8(0, 16); u8[0] = 7; if (inst.exports.memory.buffer.byteLength !== 8 * 65536) throw new Error('mem bytes mismatch'); console.log('EMIT_TS_ARENA_OK pages=' + WASM_PAGES + ' host_limit=' + HOST_MEM_LIMIT);"; \
		"$(BUN)" -e "import { createIsolatedInstance } from './$(BUILD)/v21_sat_sdk.ts'; const e = createIsolatedInstance().exports; const imax = 9223372036854775807n; const imin = -9223372036854775808n; if (e.newline_paren_test(15n, 6n) !== 7n) throw new Error('newline'); if (e.sat_add_i64(imax, 1n) !== imax) throw new Error('sat_add max'); if (e.sat_sub_i64(imin, 1n) !== imin) throw new Error('sat_sub min'); console.log('EMIT_TS_SAT_OK');"; \
	fi
	@echo "=== v2.1 Component 4: Pure-C17 LSP 3.17 Server ==="
	@bash tests/test_lsp.sh
	@echo "=== v2.1 Component 5: 4-Backend Differential Fuzzer (60 programs + 20 SMT TV; full 1200/100 via make fuzz) ==="
	LEAN="$(LEAN)" AUDITOR="$(AUDITOR)" ./$(BUILD)/seed_diff_fuzz 60 20
	$(AUDITOR) bug --check-nsw --strict compiler

verify-v22: all test
	@echo "=== v2.2 Pillar 1: Lean 4 struct/cell64 Pure-Init Projection ==="
	@for f in std/core/adelic_crt.seed std/jet2.seed std/searu.seed tests/valid/v10_wasm_arena_struct.seed poc/riemann_siegel.seed selfhost/sdag_codec.seed; do \
		bn=$$(basename "$$f" .seed); \
		./$(BUILD)/seed emit-lean "$$f" -o "$(BUILD)/v22_$${bn}.lean"; \
	done
	printf '%s\n' $(BUILD)/v22_adelic_crt.lean $(BUILD)/v22_jet2.lean $(BUILD)/v22_searu.lean $(BUILD)/v22_v10_wasm_arena_struct.lean $(BUILD)/v22_riemann_siegel.lean $(BUILD)/v22_sdag_codec.lean | xargs -P $(NCPU) -n 1 $(LEAN) -DwarningAsError=true
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v22_adelic_crt.lean $(BUILD)/v22_jet2.lean $(BUILD)/v22_searu.lean $(BUILD)/v22_v10_wasm_arena_struct.lean $(BUILD)/v22_riemann_siegel.lean $(BUILD)/v22_sdag_codec.lean
	@for f in $(BUILD)/v22_adelic_crt.lean $(BUILD)/v22_jet2.lean $(BUILD)/v22_searu.lean $(BUILD)/v22_v10_wasm_arena_struct.lean $(BUILD)/v22_riemann_siegel.lean $(BUILD)/v22_sdag_codec.lean; do \
		./$(BUILD)/seed audit-lean "$$f" --strict; \
	done
	@echo "=== v2.2 Pillar 2: Universal QF_BV Property Prover (seed prove) ==="
	./$(BUILD)/seed check --agent tests/valid/v22_universal_proofs.seed
	./$(BUILD)/seed test tests/valid/v22_universal_proofs.seed
	./$(BUILD)/seed prove tests/valid/v22_universal_proofs.seed --strict
	./$(BUILD)/seed prove apps/ledger_engine/main.seed --strict
	@OUT25=$$(./$(BUILD)/seed prove tests/adversarial_prove/25_false_property_int64_min.seed 2>&1 || true); \
	 echo "$$OUT25"; \
	 if ./$(BUILD)/seed prove tests/adversarial_prove/25_false_property_int64_min.seed >/dev/null 2>&1; then \
		echo "FAIL: false property passed unexpectedly"; exit 1; \
	 fi; \
	 echo "$$OUT25" | grep -q "REFUTED" || (echo "FAIL: expected REFUTED"; exit 1)
	@echo "=== v2.2 Pillar 3: Translation Validation (SDAG == E-Graph == Raw WASM == -O2 ASM) ==="
	./$(BUILD)/seed opt tests/valid/v20_egraph_opt.seed -o $(BUILD)/v22_opt_tv.seed --egraph --verify-smt --stats
	AUDITOR="$(AUDITOR)" ./$(BUILD)/seed verify-tv tests/valid/v22_universal_proofs.seed --asm --strict
	AUDITOR="$(AUDITOR)" ./$(BUILD)/seed verify-tv tests/valid/v21_syntax_and_sat.seed --asm --strict
	AUDITOR="$(AUDITOR)" ./$(BUILD)/seed verify-tv std/core/logic.seed --asm --strict
	$(AUDITOR) bug --check-nsw --strict compiler

verify-v30: all test
	@echo "=== v3.0 Part 1: Pure-Init Decoherence Theory (spec/SeedDecoherence.lean) ==="
	$(LEAN) -DwarningAsError=true spec/SeedDecoherence.lean
	$(AUDITOR) lean --pure-init --no-olean --strict spec/SeedDecoherence.lean
	./$(BUILD)/seed audit-lean spec/SeedDecoherence.lean --strict --challenge spec/SeedDecoherence.lean
	@cp spec/SeedDecoherence.lean $(BUILD)/v30_tampered.lean && \
	 sed -i.bak 's/0 < scale \* err/0 <= scale * err/' $(BUILD)/v30_tampered.lean && \
	 rm -f $(BUILD)/v30_tampered.lean.bak && \
	 OUT_CH=$$( ./$(BUILD)/seed audit-lean $(BUILD)/v30_tampered.lean --strict --challenge spec/SeedDecoherence.lean 2>&1 || true ); \
	 echo "$$OUT_CH"; \
	 echo "$$OUT_CH" | grep -q "E0804" || (echo "FAIL: expected E0804 on tampered challenge"; exit 1)
	@echo "=== v3.0 Part 2: Layer-2 Galois Rings & Layer-1 Adelic Height Proof ==="
	./$(BUILD)/seed check --agent std/core/galois.seed
	./$(BUILD)/seed test std/core/galois.seed
	./$(BUILD)/seed prove std/core/galois.seed --strict
	AUDITOR="$(AUDITOR)" ./$(BUILD)/seed verify-tv std/core/galois.seed --asm --strict
	./$(BUILD)/seed test std/core/adelic_crt.seed
	./$(BUILD)/seed prove std/core/adelic_crt.seed --strict
	@echo "=== v3.0 Part 3: Decoherence Witness (Layers 1..4 + Period Cancel + GaugeConst) ==="
	./$(BUILD)/seed check --agent poc/decoherence_witness.seed
	./$(BUILD)/seed test poc/decoherence_witness.seed
	./$(BUILD)/seed prove poc/decoherence_witness.seed --strict
	AUDITOR="$(AUDITOR)" ./$(BUILD)/seed verify-tv poc/decoherence_witness.seed --asm --strict
	./$(BUILD)/seed emit-lean std/core/galois.seed -o $(BUILD)/v30_galois.lean
	./$(BUILD)/seed emit-lean poc/decoherence_witness.seed -o $(BUILD)/v30_decoh.lean
	printf '%s\n' $(BUILD)/v30_galois.lean $(BUILD)/v30_decoh.lean | xargs -P $(NCPU) -n 1 $(LEAN) -DwarningAsError=true
	$(AUDITOR) lean --pure-init --no-olean --strict $(BUILD)/v30_galois.lean $(BUILD)/v30_decoh.lean
	./$(BUILD)/seed audit-lean $(BUILD)/v30_galois.lean --strict
	./$(BUILD)/seed audit-lean $(BUILD)/v30_decoh.lean --strict
	./$(BUILD)/seed emit-wasm std/core/galois.seed -o $(BUILD)/v30_galois.wasm
	./$(BUILD)/seed emit-wasm poc/decoherence_witness.seed -o $(BUILD)/v30_decoh.wasm
	$(AUDITOR) wasm $(BUILD)/v30_galois.wasm $(BUILD)/v30_decoh.wasm --ring0 --no-path-leaks --strict
	@echo "=== v3.0 Part 4: Layer-3/4 Adversarial Guards (E0210, E0414) ==="
	@OUT26=$$( ./$(BUILD)/seed check --agent tests/adversarial/26_gauge_without_observe.seed 2>&1 || true ); \
	 echo "$$OUT26" | grep -q "E0414" || (echo "FAIL: expected E0414: $$OUT26"; exit 1)
	@OUT27=$$( ./$(BUILD)/seed check --agent tests/adversarial/27_period_basis_mismatch.seed 2>&1 || true ); \
	 echo "$$OUT27" | grep -q "E0210" || (echo "FAIL: expected E0210: $$OUT27"; exit 1)
	$(AUDITOR) bug --check-nsw --strict compiler

verify-v31: all test
	@echo "=== v3.1 Native Zero-Heap CEGAR Engine (guard x synth x lean x mcp) ==="
	LEAN="$(LEAN)" AUDITOR="$(AUDITOR)" bash tests/test_cegar.sh
	$(AUDITOR) bug --check-nsw --strict compiler

verify-v40: all test
	@echo "=== v4.0 Five-Pillar Verification (evidence x causal x rev x project x basis) ==="
	LEAN="$(LEAN)" AUDITOR="$(AUDITOR)" bash tests/test_v40.sh
	$(AUDITOR) bug --check-nsw --strict compiler
	$(AUDITOR) asm --no-path-leaks --strict $(SEED_OBJS)

install: $(BUILD)/seed
	install -d $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/share/seed/spec $(DESTDIR)$(PREFIX)/share/seed/std
	install -m 755 $(BUILD)/seed $(DESTDIR)$(PREFIX)/bin/seed
	install -m 644 spec/agent_card.md $(DESTDIR)$(PREFIX)/share/seed/spec/agent_card.md
	cp -R std/. $(DESTDIR)$(PREFIX)/share/seed/std/

selfhost-sdag: $(BUILD)/seed $(BUILD)/sdag_codec_gen.h
	$(CC) $(CFLAGS) -DSEED_USE_SEED_SDAG $(SEED_SRCS) -o $(BUILD)/seed_dogfood
	./$(BUILD)/seed lens to-sdag std/sound_epistemic.seed -o $(BUILD)/dog_ref_sound.sdgc --col --with-decls
	./$(BUILD)/seed_dogfood lens to-sdag std/sound_epistemic.seed -o $(BUILD)/dog_new_sound.sdgc --col --with-decls
	./$(BUILD)/seed lens to-sdag selfhost/sdag_codec.seed -o $(BUILD)/dog_ref_codec.sdgc --col --with-decls
	./$(BUILD)/seed_dogfood lens to-sdag selfhost/sdag_codec.seed -o $(BUILD)/dog_new_codec.sdgc --col --with-decls
	@R1=$$(shasum -a 256 $(BUILD)/dog_ref_sound.sdgc | awk '{print $$1}'); \
	 N1=$$(shasum -a 256 $(BUILD)/dog_new_sound.sdgc | awk '{print $$1}'); \
	 R2=$$(shasum -a 256 $(BUILD)/dog_ref_codec.sdgc | awk '{print $$1}'); \
	 N2=$$(shasum -a 256 $(BUILD)/dog_new_codec.sdgc | awk '{print $$1}'); \
	 echo "SDGC_SOUND_REF=$$R1"; echo "SDGC_SOUND_DOG=$$N1"; \
	 echo "SDGC_CODEC_REF=$$R2"; echo "SDGC_CODEC_DOG=$$N2"; \
	 test "$$R1" = "$$N1" && test "$$R2" = "$$N2"
	SEED_BIN=./$(BUILD)/seed_dogfood ./tests/test_vcs.sh

poc: $(BUILD)/riemann_verifier $(BUILD)/poc2_unified_sdag
	./$(BUILD)/riemann_verifier 10000
	./$(BUILD)/poc2_unified_sdag

selfhost: $(BUILD)/seed
	./$(BUILD)/seed build selfhost/seed_mini.seed -o $(BUILD)/seed_mini_gen.h
	$(CC) $(CFLAGS) -DSEED_STAGE_HDR='"../build/seed_mini_gen.h"' selfhost/stage_main.c -o $(BUILD)/seed_stage1
	./$(BUILD)/seed_stage1 selfhost/seed_mini.seed $(BUILD)/seed_stage2.c
	$(CC) $(CFLAGS) -DSEED_STAGE_HDR='"../build/seed_mini_gen.h"' selfhost/stage_main.c $(BUILD)/seed_stage2.c -o $(BUILD)/seed_stage2
	./$(BUILD)/seed_stage2 selfhost/seed_mini.seed $(BUILD)/seed_stage3.c
	$(CC) $(CFLAGS) -DSEED_STAGE_HDR='"../build/seed_mini_gen.h"' selfhost/stage_main.c $(BUILD)/seed_stage3.c -o $(BUILD)/seed_stage3
	./$(BUILD)/seed_stage3 selfhost/seed_mini.seed $(BUILD)/seed_stage4.c
	@H3=$$(shasum -a 256 $(BUILD)/seed_stage3.c | awk '{print $$1}'); \
	 H4=$$(shasum -a 256 $(BUILD)/seed_stage4.c | awk '{print $$1}'); \
	 echo "STAGE3=$$H3"; echo "STAGE4=$$H4"; test "$$H3" = "$$H4"
	$(AUDITOR) bug --check-nsw --strict $(BUILD)/seed_stage3.c

clean:
	rm -rf $(BUILD)
