/*
 * host_crdt_sim.c — Pure-C17 Zero-Heap, Zero-Float Reversible CRDT Simulator
 * Drives the Ring-0 Erase(0) delta CRDT kernel generated from crdt_kernel.seed.
 * Verifies:
 *   - 4 replicas under 1,000 random out-of-order delta deliveries (SplitMix64)
 *   - Identical converged state across all permutations with zero tombstones
 *   - Full out-of-order undo/redo rewind back to genesis (exact 0 residual)
 *   - Bounds-proved crdt_merge_batch (normal + truncated slice clamping)
 *   - Explicit [Observe] tombstone_compact_barrier boundary
 *   - Bennett clean-uncomputation delta_apply_with_check & delta_seal_tag
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "crdt_kernel_gen.h"

#define NUM_REPLICAS 4U
#define NUM_DELTAS   1000U

typedef struct {
    uint64_t add_d;
    uint64_t xor_d;
    uint64_t pn_pos_d;
    uint64_t pn_neg_d;
    seed_r4_t r4_d;
    seed_r4_t r4_neg_d;
} delta_pkt_t;

typedef struct {
    seed_pod_CrdtReplica64 cell;
    seed_r4_t r4_add_state;
    seed_r4_t r4_xor_state;
} replica_state_t;

/* Deterministic SplitMix64 PRNG (unsigned-only, zero UB). */
static uint64_t splitmix64_next(uint64_t *state) {
    uint64_t s = (*state) + UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = s;
    *state = s;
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

static uint64_t read_u64_le(const uint8_t *src) {
    return ((uint64_t)src[0])
         | (((uint64_t)src[1]) << 8)
         | (((uint64_t)src[2]) << 16)
         | (((uint64_t)src[3]) << 24)
         | (((uint64_t)src[4]) << 32)
         | (((uint64_t)src[5]) << 40)
         | (((uint64_t)src[6]) << 48)
         | (((uint64_t)src[7]) << 56);
}

static uint32_t u32_neg(uint32_t x) {
    return (uint32_t)(0U - x);
}

static void shuffle_u32(uint32_t *perm, uint32_t n, uint64_t *rng) {
    uint32_t i;
    for (i = 0U; i < n; ++i) {
        perm[i] = i;
    }
    if (n < 2U) {
        return;
    }
    for (i = n - 1U; i > 0U; --i) {
        uint64_t r = splitmix64_next(rng);
        uint32_t j = (uint32_t)(r % ((uint64_t)i + 1U));
        uint32_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }
}

static void replica_init(replica_state_t *rep, uint64_t id) {
    memset(rep, 0, sizeof(*rep));
    rep->cell.replica_id = id;
    rep->r4_add_state = seed_r4_pack(0U, 0U, 0U, 0U);
    rep->r4_xor_state = seed_r4_pack(0U, 0U, 0U, 0U);
}

static void replica_apply(replica_state_t *rep, const delta_pkt_t *d) {
    rep->cell.counter_pos = seed_fn_delta_apply_add(rep->cell.counter_pos, d->pn_pos_d);
    rep->cell.counter_neg = seed_fn_delta_apply_add(rep->cell.counter_neg, d->pn_neg_d);
    rep->cell.xor_state = seed_fn_delta_apply_xor(rep->cell.xor_state, d->xor_d);
    rep->cell.lamport_epoch = seed_fn_delta_apply_add(rep->cell.lamport_epoch, d->add_d);
    rep->cell.delta_count = seed_fn_delta_apply_add(rep->cell.delta_count, 1U);
    rep->r4_add_state = seed_fn_delta_apply_r4(rep->r4_add_state, d->r4_d);
    rep->r4_xor_state = seed_fn_delta_xor_r4(rep->r4_xor_state, d->r4_d);
}

static void replica_undo(replica_state_t *rep, const delta_pkt_t *d) {
    rep->cell.counter_pos = seed_fn_delta_undo_add(rep->cell.counter_pos, d->pn_pos_d);
    rep->cell.counter_neg = seed_fn_delta_undo_add(rep->cell.counter_neg, d->pn_neg_d);
    rep->cell.xor_state = seed_fn_delta_apply_xor(rep->cell.xor_state, d->xor_d);
    rep->cell.lamport_epoch = seed_fn_delta_undo_add(rep->cell.lamport_epoch, d->add_d);
    rep->cell.delta_count = seed_fn_delta_undo_add(rep->cell.delta_count, 1U);
    rep->r4_add_state = seed_fn_delta_undo_r4(rep->r4_add_state, d->r4_neg_d);
    rep->r4_xor_state = seed_fn_delta_xor_r4(rep->r4_xor_state, d->r4_d);
}

static int r4_equal(seed_r4_t a, seed_r4_t b) {
    uint32_t i;
    for (i = 0U; i < 4U; ++i) {
        if (seed_r4_lane(a, i) != seed_r4_lane(b, i)) {
            return 0;
        }
    }
    return 1;
}

static int replica_states_match(const replica_state_t *a, const replica_state_t *b) {
    if (a->cell.counter_pos != b->cell.counter_pos) { return 0; }
    if (a->cell.counter_neg != b->cell.counter_neg) { return 0; }
    if (a->cell.xor_state != b->cell.xor_state) { return 0; }
    if (a->cell.lamport_epoch != b->cell.lamport_epoch) { return 0; }
    if (a->cell.delta_count != b->cell.delta_count) { return 0; }
    if (a->cell.tombstones != 0U || b->cell.tombstones != 0U) { return 0; }
    if (!r4_equal(a->r4_add_state, b->r4_add_state)) { return 0; }
    if (!r4_equal(a->r4_xor_state, b->r4_xor_state)) { return 0; }
    return 1;
}

static int replica_is_genesis(const replica_state_t *r) {
    seed_r4_t z = seed_r4_pack(0U, 0U, 0U, 0U);
    if (r->cell.counter_pos != 0U) { return 0; }
    if (r->cell.counter_neg != 0U) { return 0; }
    if (r->cell.xor_state != 0U) { return 0; }
    if (r->cell.lamport_epoch != 0U) { return 0; }
    if (r->cell.delta_count != 0U) { return 0; }
    if (r->cell.tombstones != 0U) { return 0; }
    if (!r4_equal(r->r4_add_state, z)) { return 0; }
    if (!r4_equal(r->r4_xor_state, z)) { return 0; }
    return 1;
}

static int test_batch_merge(uint64_t *rng, uint64_t *out_merged) {
    uint8_t buf_a[512];
    uint8_t buf_b[512];
    uint8_t buf_out[512];
    seed_slice_u8_t sa, sb, so;
    uint64_t i;

    memset(buf_out, 0, sizeof(buf_out));
    for (i = 0U; i < 64U; ++i) {
        uint64_t va = splitmix64_next(rng);
        uint64_t vb = splitmix64_next(rng);
        write_u64_le(buf_a + (i * 8U), va);
        write_u64_le(buf_b + (i * 8U), vb);
    }
    sa.ptr = buf_a;
    sa.len = sizeof(buf_a);
    sb.ptr = buf_b;
    sb.len = sizeof(buf_b);
    so.ptr = buf_out;
    so.len = sizeof(buf_out);

    uint64_t n = seed_fn_crdt_merge_batch(sa, sb, so, 64U);
    if (n != 64U) {
        return 1;
    }
    for (i = 0U; i < 64U; ++i) {
        uint64_t va = read_u64_le(buf_a + (i * 8U));
        uint64_t vb = read_u64_le(buf_b + (i * 8U));
        uint64_t vo = read_u64_le(buf_out + (i * 8U));
        if (vo != (va + vb)) {
            return 2;
        }
    }

    /* Truncated output slice safely clamps merged count to 11 lanes (90 / 8 = 11). */
    so.len = 90U;
    if (seed_fn_crdt_merge_batch(sa, sb, so, 64U) != 11U) {
        return 3;
    }
    *out_merged = n;
    return 0;
}

static delta_pkt_t g_deltas[NUM_DELTAS];
static uint32_t g_perm[NUM_REPLICAS][NUM_DELTAS];
static uint32_t g_undo_perm[NUM_REPLICAS][NUM_DELTAS];
static replica_state_t g_reps[NUM_REPLICAS];

int main(void) {
    uint64_t rng = UINT64_C(0xC8D7202701020304);
    uint32_t r, i;
    uint64_t batch_merged = 0U;

    if (sizeof(seed_pod_CrdtReplica64) != 64U) {
        fprintf(stderr, "FAIL: CrdtReplica64 size=%zu != 64\n", sizeof(seed_pod_CrdtReplica64));
        return 1;
    }

    /* 1. Generate 1,000 random deltas deterministically. */
    for (i = 0U; i < NUM_DELTAS; ++i) {
        uint32_t l0 = (uint32_t)splitmix64_next(&rng);
        uint32_t l1 = (uint32_t)splitmix64_next(&rng);
        uint32_t l2 = (uint32_t)splitmix64_next(&rng);
        uint32_t l3 = (uint32_t)splitmix64_next(&rng);
        g_deltas[i].add_d = splitmix64_next(&rng);
        g_deltas[i].xor_d = splitmix64_next(&rng);
        g_deltas[i].pn_pos_d = splitmix64_next(&rng);
        g_deltas[i].pn_neg_d = splitmix64_next(&rng);
        g_deltas[i].r4_d = seed_r4_pack(l0, l1, l2, l3);
        g_deltas[i].r4_neg_d = seed_r4_pack(u32_neg(l0), u32_neg(l1), u32_neg(l2), u32_neg(l3));
    }

    /* 2. Init 4 replicas with distinct out-of-order apply & undo permutations. */
    for (r = 0U; r < NUM_REPLICAS; ++r) {
        replica_init(&g_reps[r], (uint64_t)r + 1U);
        shuffle_u32(g_perm[r], NUM_DELTAS, &rng);
        shuffle_u32(g_undo_perm[r], NUM_DELTAS, &rng);
    }

    /* 3. Forward delivery pass (1,000 out-of-order deltas per replica). */
    for (r = 0U; r < NUM_REPLICAS; ++r) {
        for (i = 0U; i < NUM_DELTAS; ++i) {
            replica_apply(&g_reps[r], &g_deltas[g_perm[r][i]]);
        }
    }

    /* Verify exact convergence across all 4 replicas with zero tombstones. */
    for (r = 1U; r < NUM_REPLICAS; ++r) {
        if (!replica_states_match(&g_reps[0], &g_reps[r])) {
            fprintf(stderr, "FAIL: replica %u diverged after forward pass\n", r);
            return 2;
        }
    }
    uint64_t saved_pos = g_reps[0].cell.counter_pos;
    uint64_t saved_neg = g_reps[0].cell.counter_neg;
    uint64_t saved_pn = seed_fn_delta_merge_pn(saved_pos, saved_neg);
    uint64_t saved_xor = g_reps[0].cell.xor_state;
    uint64_t saved_epoch = g_reps[0].cell.lamport_epoch;
    uint32_t saved_r4_l0 = seed_r4_lane(g_reps[0].r4_add_state, 0U);

    /* 4. Full out-of-order undo rewind back to genesis (exact 0 residual). */
    for (r = 0U; r < NUM_REPLICAS; ++r) {
        for (i = 0U; i < NUM_DELTAS; ++i) {
            replica_undo(&g_reps[r], &g_deltas[g_undo_perm[r][i]]);
        }
        if (!replica_is_genesis(&g_reps[r])) {
            fprintf(stderr, "FAIL: replica %u non-zero residual after undo\n", r);
            return 3;
        }
    }

    /* 5. Redo in original order -> verify exact match to saved converged state. */
    for (r = 0U; r < NUM_REPLICAS; ++r) {
        for (i = 0U; i < NUM_DELTAS; ++i) {
            replica_apply(&g_reps[r], &g_deltas[i]);
        }
        if (g_reps[r].cell.counter_pos != saved_pos ||
            g_reps[r].cell.counter_neg != saved_neg ||
            seed_fn_delta_merge_pn(g_reps[r].cell.counter_pos, g_reps[r].cell.counter_neg) != saved_pn ||
            g_reps[r].cell.xor_state != saved_xor ||
            g_reps[r].cell.lamport_epoch != saved_epoch ||
            seed_r4_lane(g_reps[r].r4_add_state, 0U) != saved_r4_l0) {
            fprintf(stderr, "FAIL: replica %u mismatch after redo\n", r);
            return 4;
        }
    }

    /* 6. Final undo rewind back to genesis (exact 0 residual). */
    for (r = 0U; r < NUM_REPLICAS; ++r) {
        for (i = 0U; i < NUM_DELTAS; ++i) {
            replica_undo(&g_reps[r], &g_deltas[g_perm[r][i]]);
        }
        if (!replica_is_genesis(&g_reps[r])) {
            fprintf(stderr, "FAIL: replica %u non-zero residual after second undo\n", r);
            return 5;
        }
    }

    /* 7. Verify Bennett clean-uncomputation helper, seal bijection, and Observe barrier. */
    if (seed_fn_delta_apply_with_check(UINT64_C(0x123456789ABCDEF0), UINT64_C(0xAABBCCDD00000010))
        != UINT64_C(0x123456789ABCDF00)) {
        fprintf(stderr, "FAIL: delta_apply_with_check\n");
        return 6;
    }
    if (seed_fn_delta_seal_tag(42U) == seed_fn_delta_seal_tag(43U)) {
        fprintf(stderr, "FAIL: delta_seal_tag collision\n");
        return 7;
    }
    if (seed_fn_tombstone_compact_barrier(1000U, 0U) != 1000U) {
        fprintf(stderr, "FAIL: tombstone_compact_barrier\n");
        return 8;
    }

    /* 8. Verify bounds-proved batch merge. */
    if (test_batch_merge(&rng, &batch_merged) != 0) {
        fprintf(stderr, "FAIL: crdt_merge_batch\n");
        return 9;
    }

    printf("CRDT_SIM_PASS replicas=%u deltas=%u cell_bytes=%zu tombstones=0 genesis_residual=0 "
           "batch_merged=%llu pn=0x%016llx xor=0x%016llx r4_l0=0x%08x\n",
           NUM_REPLICAS,
           NUM_DELTAS,
           sizeof(seed_pod_CrdtReplica64),
           (unsigned long long)batch_merged,
           (unsigned long long)saved_pn,
           (unsigned long long)saved_xor,
           saved_r4_l0);
    return 0;
}
