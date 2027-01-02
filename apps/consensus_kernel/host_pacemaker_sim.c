/*
 * host_pacemaker_sim.c — External C17 Pacemaker & Adversarial Fault Injector
 * Drives the clockless Ring-0 BFT Safety Kernel generated from safety_kernel.seed.
 * Zero heap allocation, zero signed-overflow UB, wall-clock benchmark strictly in host.
 */
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "consensus_kernel_gen.h"

/* Deterministic SplitMix64 PRNG (host-only fault injector). */
static uint64_t sim_next_u64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static void write_u64_le(uint8_t *dst, uint64_t v) {
    dst[0] = (uint8_t)(v & 0xFFU);
    dst[1] = (uint8_t)((v >> 8) & 0xFFU);
    dst[2] = (uint8_t)((v >> 16) & 0xFFU);
    dst[3] = (uint8_t)((v >> 24) & 0xFFU);
    dst[4] = (uint8_t)((v >> 32) & 0xFFU);
    dst[5] = (uint8_t)((v >> 40) & 0xFFU);
    dst[6] = (uint8_t)((v >> 48) & 0xFFU);
    dst[7] = (uint8_t)((v >> 56) & 0xFFU);
}

/* Build an exact (n - f)-validator quorum mask rotated by `offset`. */
static uint64_t make_quorum_mask(uint64_t n, uint64_t f, uint64_t offset) {
    uint64_t need = n - f;
    uint64_t mask = 0U;
    uint64_t i;
    for (i = 0U; i < need; ++i) {
        uint64_t idx = (offset + i) % n;
        mask |= (UINT64_C(1) << idx);
    }
    return mask;
}

static int run_scenario_partial_sync(uint64_t n, uint64_t f, uint64_t views,
                                     uint64_t *rng, uint64_t *out_commits) {
    uint64_t lock_view = 0U;
    uint64_t v0 = 0U, v1 = 0U;
    uint64_t q0 = 0U, q1 = 0U;
    uint64_t commits = 0U;
    uint64_t i;

    if (seed_fn_bft_threshold_ok(n, f) != 1U) {
        return 1;
    }
    for (i = 1U; i <= views; ++i) {
        uint64_t off = sim_next_u64(rng) % n;
        uint64_t qm = make_quorum_mask(n, f, off);
        uint64_t q_ok = seed_fn_quorum_valid(qm, n, f);
        uint64_t st = seed_fn_hotstuff_step_view(lock_view, i, i, qm, 1U, n, f);
        if (st != 2U) {
            return 2;
        }
        lock_view = i;
        if (seed_fn_hotstuff_commit_rule(v0, v1, i, q0, q1, q_ok) == 1U) {
            commits += 1U;
        }
        v0 = v1;
        q0 = q1;
        v1 = i;
        q1 = q_ok;
    }
    /* First 3-chain completes at view 3 => exactly (views - 2) commits. */
    if (commits != (views - 2U)) {
        return 3;
    }
    *out_commits = commits;
    return 0;
}

static int run_scenario_byz_equivocation(uint64_t *out_detected_bits) {
    /* n = 10, f = 3: Byzantine validators {1, 4, 7} double-vote across honest partitions. */
    uint64_t n = 10U;
    uint64_t f = 3U;
    uint64_t byz_mask = (UINT64_C(1) << 1) | (UINT64_C(1) << 4) | (UINT64_C(1) << 7);
    uint64_t honest_a = (UINT64_C(1) << 0) | (UINT64_C(1) << 2) | (UINT64_C(1) << 3) | (UINT64_C(1) << 5);
    uint64_t honest_b = (UINT64_C(1) << 6) | (UINT64_C(1) << 8) | (UINT64_C(1) << 9);
    uint64_t votes_a = honest_a | byz_mask;
    uint64_t votes_b = honest_b | byz_mask;
    uint64_t eq = seed_fn_sheaf_equivocation_mask(votes_a, votes_b, n);

    if (eq != byz_mask) {
        return 1;
    }
    /* Honest partition A forms quorum (7), B cannot (6 < 7) -> no split-brain. */
    if (seed_fn_quorum_valid(votes_a, n, f) != 1U) {
        return 2;
    }
    if (seed_fn_quorum_valid(votes_b, n, f) != 0U) {
        return 3;
    }
    /* Twisted cocycle (0, 0, 1) triggers H^1 != 0 obstruction; coboundaries stay 0. */
    if (seed_fn_sheaf_h1_holonomy3(0U, 0U, 1U) != 1U) {
        return 4;
    }
    if (seed_fn_sheaf_h1_holonomy3(1U, 1U, 0U) != 0U) {
        return 5;
    }
    *out_detected_bits = seed_fn_quorum_count(eq, n);
    return 0;
}

static int run_scenario_partition_recovery(uint64_t *rng, uint64_t *out_stalls,
                                           uint64_t *out_resumed) {
    uint64_t n = 4U, f = 1U;
    uint64_t lock_view = 10U;
    uint64_t stalls = 0U;
    uint64_t resumed = 0U;
    uint64_t v0 = 0U, v1 = 0U, q0 = 0U, q1 = 0U;
    uint64_t i;

    /* 200 stalled view changes with stale QCs (qc_view <= lock_view) & conflicting blocks. */
    for (i = 0U; i < 200U; ++i) {
        uint64_t prop_v = lock_view + 1U + i;
        uint64_t stale_qv = sim_next_u64(rng) % (lock_view + 1U);
        uint64_t qm = make_quorum_mask(n, f, i % n);
        uint64_t st = seed_fn_hotstuff_step_view(lock_view, prop_v, stale_qv, qm, 0U, n, f);
        if (st != 0U) {
            return 1;
        }
        stalls += 1U;
    }
    /* Also verify undersized partition quorum (2 < 3) is always rejected. */
    if (seed_fn_hotstuff_step_view(lock_view, lock_view + 201U, lock_view + 201U,
                                   UINT64_C(0x3), 1U, n, f) != 0U) {
        return 2;
    }
    /* GST heals partition: 50 consecutive valid views resume 3-chain commits cleanly. */
    uint64_t base_v = lock_view + 202U;
    for (i = 0U; i < 50U; ++i) {
        uint64_t v = base_v + i;
        uint64_t qm = make_quorum_mask(n, f, i % n);
        uint64_t q_ok = seed_fn_quorum_valid(qm, n, f);
        uint64_t st = seed_fn_hotstuff_step_view(lock_view, v, v, qm, 1U, n, f);
        if (st != 2U) {
            return 3;
        }
        lock_view = v;
        if (seed_fn_hotstuff_commit_rule(v0, v1, v, q0, q1, q_ok) == 1U) {
            resumed += 1U;
        }
        v0 = v1;
        q0 = q1;
        v1 = v;
        q1 = q_ok;
    }
    if (resumed != 48U) {
        return 4;
    }
    *out_stalls = stalls;
    *out_resumed = resumed;
    return 0;
}

static int run_scenario_threshold_dag_batch(uint64_t *out_batch_commits) {
    uint8_t dag[16];
    uint8_t wire[32 * 12];
    seed_slice_u8_t ps, ws;
    uint64_t i;

    /* Sharp BFT threshold: n = 3, f = 1 must be rejected. */
    if (seed_fn_bft_threshold_ok(3U, 1U) != 0U) {
        return 1;
    }
    /* Valid 16-node stratified causal DAG. */
    dag[0] = 0U;
    for (i = 1U; i < 16U; ++i) {
        dag[i] = (uint8_t)(i - 1U);
    }
    ps.ptr = dag;
    ps.len = 16U;
    if (seed_fn_causal_dag_verify_acyclic(ps, 16U) != 1U) {
        return 2;
    }
    /* Self-loop rejection at node 5. */
    dag[5] = 5U;
    if (seed_fn_causal_dag_verify_acyclic(ps, 16U) != 0U) {
        return 3;
    }
    /* Forward-edge cycle rejection at node 2 -> 9. */
    dag[5] = 4U;
    dag[2] = 9U;
    if (seed_fn_causal_dag_verify_acyclic(ps, 16U) != 0U) {
        return 4;
    }
    /* Wire batch of 12 consecutive valid views => 10 three-chain commits. */
    memset(wire, 0, sizeof(wire));
    for (i = 0U; i < 12U; ++i) {
        uint8_t *rec = wire + (i * 32U);
        uint64_t v = i + 1U;
        write_u64_le(rec + 0U, v);
        write_u64_le(rec + 8U, v);
        write_u64_le(rec + 16U, v);
        write_u64_le(rec + 24U, make_quorum_mask(4U, 1U, i));
    }
    ws.ptr = wire;
    ws.len = sizeof(wire);
    *out_batch_commits = seed_fn_kernel_verify_batch(ws, 4U, 1U);
    if (*out_batch_commits != 10U) {
        return 5;
    }
    /* Tamper record 7 with stale qc_view & conflicting block -> must fail closed. */
    write_u64_le(wire + (7U * 32U) + 8U, 0U);
    write_u64_le(wire + (7U * 32U) + 16U, 1U);
    if (seed_fn_kernel_verify_batch(ws, 4U, 1U) != UINT64_MAX) {
        return 6;
    }
    return 0;
}

static uint64_t bench_step_view_ns(uint64_t iters, volatile uint64_t *sink) {
    struct timespec t0, t1;
    uint64_t lock_v = 0U;
    uint64_t acc = 0U;
    volatile uint64_t live_mask0 = UINT64_C(0x7);
    volatile uint64_t live_mask1 = UINT64_C(0xE);
    uint64_t i;

    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (i = 1U; i <= iters; ++i) {
        uint64_t qm = (i & 1U) ? live_mask0 : live_mask1;
        uint64_t st = seed_fn_hotstuff_step_view(lock_v, i, i, qm, 1U, 4U, 1U);
        acc += st;
        lock_v = i;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    *sink = acc;
    uint64_t s0 = (uint64_t)t0.tv_sec;
    uint64_t s1 = (uint64_t)t1.tv_sec;
    uint64_t n0 = (uint64_t)t0.tv_nsec;
    uint64_t n1 = (uint64_t)t1.tv_nsec;
    uint64_t total_ns = (s1 - s0) * UINT64_C(1000000000) + n1 - n0;
    return (total_ns > 0U) ? total_ns : 1U;
}

int main(void) {
    uint64_t rng = UINT64_C(0x5EED202701020304);
    uint64_t c4 = 0U, c10 = 0U;
    uint64_t eq_bits = 0U;
    uint64_t stalls = 0U, resumed = 0U;
    uint64_t batch_c = 0U;
    volatile uint64_t sink = 0U;
    uint64_t mac_a = seed_fn_ct_vote_mac(UINT64_C(0x0123456789ABCDEF), 42U, 99U);
    uint64_t mac_b = seed_fn_ct_vote_mac(UINT64_C(0x0123456789ABCDEF), 42U, 100U);
    if (mac_a == mac_b) {
        fprintf(stderr, "FAIL: ct_vote_mac collision\n");
        return 10;
    }
    if (run_scenario_partial_sync(4U, 1U, 1000U, &rng, &c4) != 0) {
        fprintf(stderr, "FAIL: scenario1 n=4\n");
        return 1;
    }
    if (run_scenario_partial_sync(10U, 3U, 1000U, &rng, &c10) != 0) {
        fprintf(stderr, "FAIL: scenario1 n=10\n");
        return 2;
    }
    if (run_scenario_byz_equivocation(&eq_bits) != 0) {
        fprintf(stderr, "FAIL: scenario2 equivocation\n");
        return 3;
    }
    if (run_scenario_partition_recovery(&rng, &stalls, &resumed) != 0) {
        fprintf(stderr, "FAIL: scenario3 partition\n");
        return 4;
    }
    if (run_scenario_threshold_dag_batch(&batch_c) != 0) {
        fprintf(stderr, "FAIL: scenario4 dag/batch\n");
        return 5;
    }
    const uint64_t iters = UINT64_C(100000);
    uint64_t total_ns = bench_step_view_ns(iters, &sink);
    uint64_t vps = (iters * UINT64_C(1000000000)) / total_ns;
    uint64_t ns_x100 = (total_ns * UINT64_C(100)) / iters;
    printf("CONSENSUS_SIM_PASS c4=%llu c10=%llu eq_detected=%llu stalls=%llu resumed=%llu batch=%llu sink=%llu views_per_sec=%llu ns_per_view=%llu.%02llu\n",
           (unsigned long long)c4,
           (unsigned long long)c10,
           (unsigned long long)eq_bits,
           (unsigned long long)stalls,
           (unsigned long long)resumed,
           (unsigned long long)batch_c,
           (unsigned long long)sink,
           (unsigned long long)vps,
           (unsigned long long)(ns_x100 / 100U),
           (unsigned long long)(ns_x100 % 100U));
    return 0;
}
