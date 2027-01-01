// SPDX-License-Identifier: MIT
// Verify ALL 7 Seed-emitted standalone Ring-0 WASM modules + DataView POD ABI in Bun
import { readFileSync } from "node:fs";
import { POD_ABI_HASH, ManifoldCell64_SIZE, LedgerCell64_SIZE, RiemannCell64_SIZE, read_ManifoldCell64 } from "../build/std_pod.mjs";
const ROOT = new URL("..", import.meta.url).pathname;

function assertEq(actual, expected, label) {
  if (actual !== expected) {
    throw new Error(`FAIL ${label}: got ${actual}, want ${expected}`);
  }
}

// 1. std_math.wasm
const mathBytes = readFileSync(`${ROOT}build/std_math.wasm`);
const m = (await WebAssembly.instantiate(mathBytes, {})).instance.exports;
assertEq(m.add_wrap(40n, 2n), 42n, "wasm add_wrap");
assertEq(m.sub_wrap(100n, 58n), 42n, "wasm sub_wrap");
assertEq(m.mul_wrap(6n, 7n), 42n, "wasm mul_wrap");
assertEq(m.bit_mix(13n, 29n), 42n, "wasm bit_mix");
assertEq(m.abs_diff_u64(10n, 52n), 42n, "wasm abs_diff_u64");
assertEq(m.kan_project(0xFFFFn, 0x00AAn, 0x00FFn), 0xFFAAn, "wasm kan_project");
assertEq(m.schmitt_zone(5n, 10n, 20n), 0n, "wasm schmitt low");
assertEq(m.schmitt_zone(15n, 10n, 20n), 1n, "wasm schmitt mid");
assertEq(m.schmitt_zone(25n, 10n, 20n), 2n, "wasm schmitt high");

// 2. std_superpos.wasm
const spBytes = readFileSync(`${ROOT}build/std_superpos.wasm`);
const sp = (await WebAssembly.instantiate(spBytes, {})).instance.exports;
assertEq(sp.walsh_uniform_amp(1849n), 1849n, "wasm walsh_uniform_amp");
assertEq(sp.lat4_flip_bits(2n), 1n, "wasm lat4_flip_bits");
assertEq(sp.z4_cycle3_defect(1n, 1n, 2n), 0n, "wasm z4_cycle3_defect coboundary");
assertEq(sp.v4_cycle3_defect(1n, 2n, 3n), 0n, "wasm v4_cycle3_defect coboundary");

// 3. std_jet2.wasm (v0.2: sym_shr, mul_shr, step(32) isqrt64!)
const jetBytes = readFileSync(`${ROOT}build/std_jet2.wasm`);
const jet = (await WebAssembly.instantiate(jetBytes, {})).instance.exports;
assertEq(jet.jet2_odd_sym_round(5n, 1n), 3n, "wasm jet2 sym_shr +5");
assertEq(jet.jet2_odd_sym_round(-5n, 1n), -3n, "wasm jet2 sym_shr -5");
assertEq(jet.jet2_predict_j0(65536n, 131072n, 32768n), 131072n, "wasm jet2_predict_j0");
assertEq(jet.jet2_isqrt64(144n), 12n, "wasm jet2_isqrt64(144)");
assertEq(jet.jet2_isqrt64(1000000n), 1000n, "wasm jet2_isqrt64(1e6)");
assertEq(jet.jet2_isqrt64(99n), 9n, "wasm jet2_isqrt64(99)");

// 4. std_searu.wasm (v0.2: splitmix64, clz zipf_jump, kan_mutate)
const searuBytes = readFileSync(`${ROOT}build/std_searu.wasm`);
const sr = (await WebAssembly.instantiate(searuBytes, {})).instance.exports;
assertEq(sr.searu_kan_mutate_word(0xFFFFn, 0x0FF0n, 0x00FFn), 0xF0FFn, "wasm searu_kan_mutate_word");
assertEq(sr.searu_adapt_chaos_q8(0n, 0n), 128n, "wasm searu_adapt_chaos_q8 calm");
assertEq(sr.searu_adapt_chaos_q8(10n, 1n), 196n, "wasm searu_adapt_chaos_q8 boost");
assertEq(sr.searu_zipf_jump(1n, 256n), 1n << 20n, "wasm searu_zipf_jump cap");
const r1 = sr.searu_splitmix64_next(1849n);
assertEq(r1 !== 0n && r1 !== 1849n, true, "wasm searu_splitmix64_next nonzero");

// 5. std_lifting_fwht.wasm (v0.2: algebraic fusion + rescale!)
const lfBytes = readFileSync(`${ROOT}build/std_lifting_fwht.wasm`);
const lf = (await WebAssembly.instantiate(lfBytes, {})).instance.exports;
assertEq(lf.fwht_double_cancel(7n), 28n, "wasm fwht_double_cancel");
assertEq(lf.superpos_uniform_proj(1849n), 1849n, "wasm superpos_uniform_proj");
assertEq(lf.walsh_convolve(6n, 7n), 42n, "wasm walsh_convolve");
assertEq(lf.rescale_q24_to_q36(3n), 3n << 12n, "wasm rescale_q24_to_q36");
assertEq(lf.scaled_mix_q24_q36(3n, 5n), (3n << 12n) + 5n, "wasm scaled_mix_q24_q36");
const lx = 123456n, ly = -78910n, lp = 46341n;
const lx1 = lf.lift3_fwd_x(lx, ly, lp);
assertEq(lf.lift3_inv_x(lx1, ly, lp), lx, "wasm lift3 roundtrip");

// 6. riemann_siegel.wasm (v0.2: ashr midpoint, turn56, taylor, sign-change)
const rsBytes = readFileSync(`${ROOT}build/riemann_siegel.wasm`);
const rs = (await WebAssembly.instantiate(rsBytes, {})).instance.exports;
assertEq(rs.rs_mid_q24(-10n, -2n), -6n, "wasm rs_mid_q24 neg");
assertEq(rs.rs_mid_q24(2n, 10n), 6n, "wasm rs_mid_q24 pos");
assertEq(rs.rs_contains_zero(-5n, 5n), 1n, "wasm rs_contains_zero hit");
assertEq(rs.rs_contains_zero(1n, 5n), 0n, "wasm rs_contains_zero miss");
assertEq(rs.rs_strict_sign_change(-10n, -1n, 1n, 10n), 1n, "wasm rs_strict_sign_change hit");
assertEq(rs.rs_strict_sign_change(-10n, 1n, 2n, 10n), 0n, "wasm rs_strict_sign_change ambig");

// 7. luna1849_ledger.wasm — 10,000-step double-entry conservation!
const ledBytes = readFileSync(`${ROOT}build/luna1849_ledger.wasm`);
const led = (await WebAssembly.instantiate(ledBytes, {})).instance.exports;
let player = 1000000n;
let corp = -1000000n;
for (let day = 1n; day <= 10000n; day++) {
  const delta = (day * 37n) & 1023n;
  player = led.ledger_transfer_player(player, delta);
  corp = led.ledger_transfer_corp(corp, delta);
  assertEq(led.ledger_balance_sum(player, corp), 0n, `ledger sum day ${day}`);
}
assertEq(led.ledger_no_arb_ok(100n, 200n, 10000n), 1n, "ledger no_arb ok");
assertEq(led.ledger_no_arb_ok(10n, 20n, 10000n), 0n, "ledger no_arb fail");

// 8. std_info_unitary.wasm (v0.5 INFO: Givens lifting, Z[i], Z[omega], AME parity, E1/E2/E3)
const iuBytes = readFileSync(`${ROOT}build/std_info_unitary.wasm`);
const iu = (await WebAssembly.instantiate(iuBytes, {})).instance.exports;
assertEq(iu.orth_lift_roundtrip_x(123456n, -78910n, 46341n, -23170n), 123456n, "wasm orth_lift_roundtrip_x");
assertEq(iu.gint_norm2(3n, 4n), 25n, "wasm gint_norm2");
assertEq(iu.gint_mul_re(3n, 4n, 1n, 2n), -5n, "wasm gint_mul_re");
assertEq(iu.gint_mul_im(3n, 4n, 1n, 2n), 10n, "wasm gint_mul_im");
assertEq(iu.eint_norm2(1n, 1n), 1n, "wasm eint_norm2");
// omega^3 = 1 check on (5, -2)
let ea = 5n, eb = -2n;
for (let k = 0; k < 3; k++) {
  const na = iu.eint_mul_omega_a(ea, eb);
  const nb = iu.eint_mul_omega_b(ea, eb);
  ea = na; eb = nb;
}
assertEq(ea === 5n && eb === -2n, true, "wasm eint omega^3=1");
assertEq(iu.ame_parity_recover(0x1234n, 0x5678n, 0x1234n ^ 0x5678n ^ 0x9ABEn), 0x9ABEn, "wasm ame_parity_recover");
assertEq(iu.e123_renorm_class(0x1000n, 0x70000000n), 1n, "wasm e1");
assertEq(iu.e123_renorm_class(0x90000000n, 0xF0000000n), 2n, "wasm e2");
assertEq(iu.e123_renorm_class(0x50000000n, 0xB0000000n), 3n, "wasm e3");

// 9. std_sound_epistemic.wasm (v0.5 SOUND: B_4, Hohfeld, Z_4 H^1, Goldilocks F_p, Ascon-p[12])
const seBytes = readFileSync(`${ROOT}build/std_sound_epistemic.wasm`);
const se = (await WebAssembly.instantiate(seBytes, {})).instance.exports;
assertEq(se.b4_neg(1n), 2n, "wasm b4_neg F->T");
assertEq(se.b4_neg(2n), 1n, "wasm b4_neg T->F");
assertEq(se.b4_neg(0n), 0n, "wasm b4_neg BOT");
assertEq(se.b4_neg(3n), 3n, "wasm b4_neg TOP");
assertEq(se.hume_firewall_ok(0n, 1n), 0n, "wasm hume Is->Ought blocked");
assertEq(se.hume_firewall_ok(1n, 1n), 1n, "wasm hume Ought->Ought ok");
assertEq(se.hohfeld_dual(se.hohfeld_dual(5n)), 5n, "wasm hohfeld_dual involution");
assertEq(se.z4_coboundary_face(1n, 2n, 1n), 0n, "wasm z4 exact 0");
assertEq(se.z4_holonomy_obstructed(1n, 1n, 1n), 1n, "wasm z4 obstructed");

const GL_P = 0xFFFFFFFF00000001n;
const u64 = (v) => BigInt.asUintN(64, v);
assertEq(u64(se.gl_is_canonical(GL_P - 1n)), 1n, "wasm gl_is_canonical max");
assertEq(u64(se.gl_is_canonical(GL_P)), 0n, "wasm gl_is_canonical p");
assertEq(u64(se.gl_add(GL_P - 1n, 5n)), 4n, "wasm gl_add wrap");
assertEq(u64(se.gl_sub(3n, 5n)), GL_P - 2n, "wasm gl_sub borrow");
assertEq(u64(se.gl_neg(0n)), 0n, "wasm gl_neg 0");
assertEq(u64(se.gl_neg(5n)), GL_P - 5n, "wasm gl_neg 5");
const ga = 0x123456789ABCDEF0n;
const gb = 0xFEDCBA9876543210n;
assertEq(u64(se.gl_mul(ga, gb)), (ga * gb) % GL_P, "wasm gl_mul exact mod p");
assertEq(u64(se.gl_mul(GL_P - 1n, GL_P - 1n)), 1n, "wasm gl_mul (-1)*(-1)=1");

// NIST SP 800-232 reference Ascon-p[12] fold cross-check
function rotr64(x, k) {
  const m = 0xFFFFFFFFFFFFFFFFn;
  return ((x >> BigInt(k)) | (x << BigInt(64 - k))) & m;
}
function refAsconP12Fold(x0, x1, x2, x3, x4) {
  const M = 0xFFFFFFFFFFFFFFFFn;
  for (let i = 0; i < 12; i++) {
    const rc = BigInt(0xF0 - i * 0x0F);
    x2 ^= rc;
    x0 ^= x4; x4 ^= x3; x2 ^= x1;
    const t0 = (~x0) & x1 & M, t1 = (~x1) & x2 & M, t2 = (~x2) & x3 & M, t3 = (~x3) & x4 & M, t4 = (~x4) & x0 & M;
    x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0;
    x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 = (~x2) & M;
    x0 = (x0 ^ rotr64(x0, 19) ^ rotr64(x0, 28)) & M;
    x1 = (x1 ^ rotr64(x1, 61) ^ rotr64(x1, 39)) & M;
    x2 = (x2 ^ rotr64(x2, 1)  ^ rotr64(x2, 6))  & M;
    x3 = (x3 ^ rotr64(x3, 10) ^ rotr64(x3, 17)) & M;
    x4 = (x4 ^ rotr64(x4, 7)  ^ rotr64(x4, 41)) & M;
  }
  return (x0 ^ x1 ^ x2 ^ x3 ^ x4) & M;
}
const wantAscon = refAsconP12Fold(0x00001000808c0001n, 1n, 2n, 3n, 4n);
const gotAscon = BigInt.asUintN(64, se.ascon_p12(0x00001000808c0001n, 1n, 2n, 3n, 4n));
assertEq(gotAscon, wantAscon, "wasm ascon_p12 NIST SP 800-232 exact fold");

// 10. std_bloom_spatial.wasm (v0.5 BLOOM: Grounding ID, CCD, Visibility-DAG)
const blBytes = readFileSync(`${ROOT}build/std_bloom_spatial.wasm`);
const bl = (await WebAssembly.instantiate(blBytes, {})).instance.exports;
const gid = bl.bloom_ground_pack(2n, 1234n, 77n, 200n);
assertEq(bl.bloom_ground_domain(gid), 2n, "wasm ground domain");
assertEq(bl.bloom_ground_slot(gid), 1234n, "wasm ground slot");
assertEq(bl.bloom_ground_part(gid), 77n, "wasm ground part");
assertEq(bl.bloom_ground_depth_q8(gid), 200n, "wasm ground depth");
assertEq(bl.ccd_1d_tunnel(10n, 12n, 5n, 20n), 1n, "wasm ccd tunnel");
assertEq(bl.ccd_1d_swept_hit(10n, 12n, 5n, 20n), 1n, "wasm ccd swept hit");
assertEq(bl.ccd_1d_swept_hit(10n, 12n, 20n, 5n), 0n, "wasm ccd swept miss");
assertEq(bl.ccd_sphere_plane_hit(50n, -50n, 5n), 1n, "wasm ccd sphere plane hit");
assertEq(bl.vis_node_mask(4n), 0xFn, "wasm vis_node_mask");
assertEq(bl.vis_pick_first(0b101000n), 3n, "wasm vis_pick_first ctz");
assertEq(bl.vis_remaining_count(0b101101n), 4n, "wasm vis_remaining_count popcnt");
assertEq(bl.vis_has_cycle_step(0b111n, 0b111n), 1n, "wasm vis_has_cycle_step true");
assertEq(bl.vis_has_cycle_step(0b111n, 0b110n), 0n, "wasm vis_has_cycle_step false");

// 11. Verify zero-dependency JS DataView POD ABI (64-byte Cell64 exact!)
assertEq(ManifoldCell64_SIZE, 64, "ManifoldCell64_SIZE");
assertEq(LedgerCell64_SIZE, 64, "LedgerCell64_SIZE");
assertEq(RiemannCell64_SIZE, 64, "RiemannCell64_SIZE");
const buf = new ArrayBuffer(64);
const dv = new DataView(buf);
dv.setBigInt64(0, 123456n, true);
dv.setBigInt64(8, 789n, true);
dv.setUint8(32, 7);
dv.setUint8(33, 0xA5);
const cell = read_ManifoldCell64(buf, 0);
assertEq(cell.num, 123456n, "pod num");
assertEq(cell.den, 789n, "pod den");
assertEq(cell.chart, 7, "pod chart");
assertEq(cell.flags, 0xA5, "pod flags");

console.log(`BUN_WASM_PASS modules=10 math=${mathBytes.length}B superpos=${spBytes.length}B jet2=${jetBytes.length}B searu=${searuBytes.length}B lift=${lfBytes.length}B rs=${rsBytes.length}B ledger=${ledBytes.length}B info=${iuBytes.length}B sound=${seBytes.length}B bloom=${blBytes.length}B abi=0x${POD_ABI_HASH.toString(16).toUpperCase()} ledger_10000_days_sum=0 ascon_kat=MATCH`);
