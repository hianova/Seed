/*
 * host_adc_sim.c — Continuous-to-Discrete Measurement & Decoherence Simulator
 * Drives the zero-float, zero-div Ring-0 kernel generated from adc_shaper.seed.
 * Zero heap allocation, zero floating-point, NSW-clean (uint64_t two's complement).
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "adc_shaper_gen.h"

_Static_assert(sizeof(seed_pod_ShaperState64) == 64U, "ShaperState64 must be exact 64 bytes");

/* Deterministic SplitMix64 PRNG (host test stimulus generator). */
static uint64_t sim_next_u64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static int64_t u64_to_i64_bits(uint64_t u) {
    int64_t s;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static uint64_t i64_to_u64_bits(int64_t s) {
    uint64_t u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static uint64_t abs_tc_u64(uint64_t u) {
    uint64_t is_neg = u >> 63;
    return is_neg ? (UINT64_C(0) - u) : u;
}

/* Host reference memoryless floor truncation (truncQ) in pure uint64_t two's complement. */
static uint64_t host_trunc_q(uint64_t u, uint64_t shift_k) {
    uint64_t k = shift_k & UINT64_C(15);
    uint64_t mask = UINT64_C(0) - (UINT64_C(1) << k);
    return u & mask;
}

static void write_u64_le(uint8_t *dst, uint64_t v) {
    dst[0] = (uint8_t)(v & UINT64_C(0xFF));
    dst[1] = (uint8_t)((v >> 8) & UINT64_C(0xFF));
    dst[2] = (uint8_t)((v >> 16) & UINT64_C(0xFF));
    dst[3] = (uint8_t)((v >> 24) & UINT64_C(0xFF));
    dst[4] = (uint8_t)((v >> 32) & UINT64_C(0xFF));
    dst[5] = (uint8_t)((v >> 40) & UINT64_C(0xFF));
    dst[6] = (uint8_t)((v >> 48) & UINT64_C(0xFF));
    dst[7] = (uint8_t)((v >> 56) & UINT64_C(0xFF));
}

static uint64_t read_u64_le(const uint8_t *src) {
    return ((uint64_t)src[0]) |
           ((uint64_t)src[1] << 8) |
           ((uint64_t)src[2] << 16) |
           ((uint64_t)src[3] << 24) |
           ((uint64_t)src[4] << 32) |
           ((uint64_t)src[5] << 40) |
           ((uint64_t)src[6] << 48) |
           ((uint64_t)src[7] << 56);
}

static int verify_sigma_delta_100k(uint64_t *out_naive_drift, uint64_t *out_sd_err) {
    const uint64_t N = UINT64_C(100000);
    const uint64_t K = UINT64_C(8);
    const uint64_t Q = UINT64_C(1) << K; /* 256 */
    uint64_t rng = UINT64_C(0xF2ADC5164D0E17A1);

    uint64_t sum_in = UINT64_C(0);
    uint64_t sum_naive = UINT64_C(0);
    uint64_t sum_sd = UINT64_C(0);
    uint64_t err = UINT64_C(0);
    uint64_t max_err = UINT64_C(0);
    uint64_t i;

    for (i = UINT64_C(0); i < N; ++i) {
        /* Sub-LSB constant signal (127) + zero-mean bounded noise in [-64, +63]. */
        uint64_t noise = (sim_next_u64(&rng) & UINT64_C(0x7F)) - UINT64_C(64);
        uint64_t x = UINT64_C(127) + noise;

        uint64_t q_naive = host_trunc_q(x, K);
        uint64_t q_sd = seed_fn_sd1_quant_step(x, err, K);
        uint64_t err_next = seed_fn_sd1_next_err(x, err, K);

        /* Exact single-step conservation check. */
        if ((x + err) != (q_sd + err_next)) {
            fprintf(stderr, "FAIL: sd1 single-step conservation at i=%llu\n",
                    (unsigned long long)i);
            return 1;
        }
        /* Strict universal residual bound 0 <= err_next < 2^K. */
        if (err_next >= Q) {
            fprintf(stderr, "FAIL: sd1 residual out of range at i=%llu\n",
                    (unsigned long long)i);
            return 2;
        }

        sum_in += x;
        sum_naive += q_naive;
        sum_sd += q_sd;
        err = err_next;
        if (err > max_err) {
            max_err = err;
        }
    }

    uint64_t naive_drift = sum_in - sum_naive;
    uint64_t sd_cum_err = sum_in - sum_sd;

    /* Exact telescoping identity: sum_in - sum_sd == err_final - err_init (0). */
    if (sd_cum_err != err) {
        fprintf(stderr, "FAIL: sd1 telescoping mismatch\n");
        return 3;
    }
    if (naive_drift <= UINT64_C(1000000)) {
        fprintf(stderr, "FAIL: expected naive drift > 1,000,000\n");
        return 4;
    }
    if (sd_cum_err >= Q || max_err >= Q) {
        fprintf(stderr, "FAIL: sd1 cumulative error exceeded 2^K\n");
        return 5;
    }

    *out_naive_drift = naive_drift;
    *out_sd_err = sd_cum_err;
    return 0;
}

static int verify_stream_batches(uint64_t *out_batch_count) {
    const uint64_t K = UINT64_C(8);
    const uint64_t Q = UINT64_C(1) << K;
    const uint64_t BATCHES = UINT64_C(200);
    uint64_t rng = UINT64_C(0x572EA4B47C4E0001);
    uint8_t in_bytes[512];
    uint8_t out_bytes[512];
    uint64_t b;

    for (b = UINT64_C(0); b < BATCHES; ++b) {
        uint64_t sum_in = UINT64_C(0);
        uint64_t sum_out = UINT64_C(0);
        uint64_t j;
        for (j = UINT64_C(0); j < UINT64_C(64); ++j) {
            uint64_t noise = (sim_next_u64(&rng) & UINT64_C(0x1FF)) - UINT64_C(256);
            uint64_t x = UINT64_C(99) + noise;
            sum_in += x;
            write_u64_le(&in_bytes[j * UINT64_C(8)], x);
        }

        seed_slice_u8_t in_slice = { in_bytes, UINT64_C(512) };
        seed_slice_u8_t out_slice = { out_bytes, UINT64_C(512) };
        uint64_t final_err = seed_fn_shaper_process_stream(
            in_slice, out_slice, UINT64_C(64), K);

        for (j = UINT64_C(0); j < UINT64_C(64); ++j) {
            sum_out += read_u64_le(&out_bytes[j * UINT64_C(8)]);
        }

        if ((sum_in - sum_out) != final_err) {
            fprintf(stderr, "FAIL: stream batch telescoping mismatch at b=%llu\n",
                    (unsigned long long)b);
            return 1;
        }
        if (final_err >= Q) {
            fprintf(stderr, "FAIL: stream batch residual out of bounds at b=%llu\n",
                    (unsigned long long)b);
            return 2;
        }
    }

    *out_batch_count = BATCHES;
    return 0;
}

static int verify_schmitt_50k(uint64_t *out_schmitt_toggles, uint64_t *out_zero_hyst_toggles) {
    const uint64_t N = UINT64_C(50000);
    const uint64_t low_th = i64_to_u64_bits(-50);
    const uint64_t high_th = i64_to_u64_bits(50);
    uint64_t rng = UINT64_C(0x5C44177D3B004CE1);

    uint64_t schmitt_st = UINT64_C(0);
    uint64_t schmitt_tog = UINT64_C(0);
    uint64_t zh_st = UINT64_C(0);
    uint64_t zh_tog = UINT64_C(0);
    uint64_t i;

    for (i = UINT64_C(0); i < N; ++i) {
        /* Bounded noisy oscillation inside [-50, +50] alternating across 0. */
        uint64_t mag = UINT64_C(1) + (sim_next_u64(&rng) % UINT64_C(50));
        uint64_t sample = (i & UINT64_C(1)) ? (UINT64_C(0) - mag) : mag;

        uint64_t next_schmitt = seed_fn_schmitt_debounce(sample, schmitt_st, low_th, high_th);
        if (next_schmitt != schmitt_st) {
            schmitt_tog += UINT64_C(1);
        }
        schmitt_st = next_schmitt;

        /* Zero-hysteresis comparator at threshold 0. */
        uint64_t next_zh = ((sample >> 63) == UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0);
        if (next_zh != zh_st) {
            zh_tog += UINT64_C(1);
        }
        zh_st = next_zh;
    }

    if (schmitt_tog != UINT64_C(0)) {
        fprintf(stderr, "FAIL: schmitt spurious toggles=%llu\n",
                (unsigned long long)schmitt_tog);
        return 1;
    }
    if (zh_tog < UINT64_C(10000)) {
        fprintf(stderr, "FAIL: expected thousands of zero-hyst toggles, got %llu\n",
                (unsigned long long)zh_tog);
        return 2;
    }

    /* Confirm genuine excursions DO switch cleanly. */
    if (seed_fn_schmitt_debounce(i64_to_u64_bits(51), UINT64_C(0), low_th, high_th) != UINT64_C(1)) {
        fprintf(stderr, "FAIL: schmitt failed to switch high\n");
        return 3;
    }
    if (seed_fn_schmitt_debounce(i64_to_u64_bits(-51), UINT64_C(1), low_th, high_th) != UINT64_C(0)) {
        fprintf(stderr, "FAIL: schmitt failed to switch low\n");
        return 4;
    }

    *out_schmitt_toggles = schmitt_tog;
    *out_zero_hyst_toggles = zh_tog;
    return 0;
}

static int verify_lyapunov_convergence(uint64_t *out_steps_pos, uint64_t *out_steps_neg) {
    const uint64_t K = UINT64_C(6);
    const uint64_t Q = UINT64_C(1) << K; /* 64 */
    const uint64_t DELTA = UINT64_C(8);
    const uint64_t TWO_DELTA = DELTA * UINT64_C(2); /* 16 */
    const uint64_t DEADBAND = UINT64_C(2) * (Q + TWO_DELTA); /* 160 */
    uint64_t rng = UINT64_C(0x11A0904000000001);
    int trial;

    for (trial = 0; trial < 2; ++trial) {
        uint64_t x = (trial == 0) ? UINT64_C(100000) : (UINT64_C(0) - UINT64_C(100000));
        uint64_t err = UINT64_C(0);
        uint64_t steps = UINT64_C(0);

        while (abs_tc_u64(x) > DEADBAND) {
            uint64_t prev_abs = abs_tc_u64(x);
            uint64_t noise = (sim_next_u64(&rng) % (TWO_DELTA * UINT64_C(2) + UINT64_C(1))) - TWO_DELTA;
            /* Target matches lyapunov_quant_ctrl internal ashr(x, 1). */
            uint64_t is_neg = x >> 63;
            uint64_t target = (x >> 1) | (is_neg << 63);
            uint64_t u = seed_fn_lyapunov_quant_ctrl(x, err, K);
            err = seed_fn_sd1_next_err(target, err, K);
            x = (x - u) + noise;

            if (abs_tc_u64(x) >= prev_abs) {
                fprintf(stderr, "FAIL: lyapunov non-decreasing outside deadband\n");
                return 1;
            }
            steps += UINT64_C(1);
            if (steps > UINT64_C(64)) {
                fprintf(stderr, "FAIL: lyapunov did not converge within 64 steps\n");
                return 2;
            }
        }
        if (trial == 0) {
            *out_steps_pos = steps;
        } else {
            *out_steps_neg = steps;
        }
    }

    return 0;
}

static int verify_walsh4_savings(uint64_t *out_naive_err, uint64_t *out_walsh_err) {
    const uint64_t K = UINT64_C(8);
    const uint64_t c = UINT64_C(64); /* quarter-LSB: individually < 256, 4*c = 256 */
    uint64_t nq = host_trunc_q(c, K);
    uint64_t naive_err = (c - nq) * UINT64_C(4);
    uint64_t wq = seed_fn_walsh4_pre_quant(c, c, c, c, K);
    uint64_t walsh_err = (c * UINT64_C(4)) - wq;

    if (nq != UINT64_C(0) || naive_err != UINT64_C(256)) {
        fprintf(stderr, "FAIL: expected naive quarter-LSB total erasure\n");
        return 1;
    }
    if (wq != UINT64_C(256) || walsh_err != UINT64_C(0)) {
        fprintf(stderr, "FAIL: expected exact Walsh-4 quarter-LSB recovery, got %lld\n",
                (long long)u64_to_i64_bits(wq));
        return 2;
    }

    *out_naive_err = naive_err;
    *out_walsh_err = walsh_err;
    return 0;
}

int main(void) {
    uint64_t naive_drift = 0U, sd_err = 0U, batches = 0U;
    uint64_t schmitt_tog = 0U, zh_tog = 0U;
    uint64_t lyap_pos = 0U, lyap_neg = 0U;
    uint64_t w_naive_err = 0U, w_err = 0U;

    if (verify_sigma_delta_100k(&naive_drift, &sd_err) != 0) {
        return 1;
    }
    if (verify_stream_batches(&batches) != 0) {
        return 2;
    }
    if (verify_schmitt_50k(&schmitt_tog, &zh_tog) != 0) {
        return 3;
    }
    if (verify_lyapunov_convergence(&lyap_pos, &lyap_neg) != 0) {
        return 4;
    }
    if (verify_walsh4_savings(&w_naive_err, &w_err) != 0) {
        return 5;
    }

    printf("ADC_SIM_PASS samples=100000 naive_drift=%llu sd_err=%llu "
           "batches=%llu schmitt_toggles=%llu zero_hyst_toggles=%llu "
           "lyap_steps_pos=%llu lyap_steps_neg=%llu "
           "walsh4_naive_err=%llu walsh4_err=%llu state64=%zu\n",
           (unsigned long long)naive_drift,
           (unsigned long long)sd_err,
           (unsigned long long)batches,
           (unsigned long long)schmitt_tog,
           (unsigned long long)zh_tog,
           (unsigned long long)lyap_pos,
           (unsigned long long)lyap_neg,
           (unsigned long long)w_naive_err,
           (unsigned long long)w_err,
           sizeof(seed_pod_ShaperState64));
    return 0;
}
