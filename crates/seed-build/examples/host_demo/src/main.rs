// SPDX-License-Identifier: MIT
//! Demonstrates calling both `NativeArm64` (zero-clang) and `C17Ring0` Seed kernels from safe Rust.
//!
//! Because `include!` expands into this crate, crate-root `#![forbid(unsafe_code)]` cannot allow
//! the generated `extern "C"` call inside the wrapper module; all user code and tests live under
//! `#[forbid(unsafe_code)]`.

mod safety_kernel {
    include!(concat!(env!("OUT_DIR"), "/safety_kernel.rs"));
}

mod adc_shaper {
    include!(concat!(env!("OUT_DIR"), "/adc_shaper.rs"));
}

#[forbid(unsafe_code)]
mod app {
    use core::mem::size_of;

    use crate::adc_shaper::{
        schmitt_debounce, sd1_next_err, sd1_quant_step, shaper_process_stream, ShaperState64,
    };
    use crate::safety_kernel::{
        bft_threshold_ok, causal_dag_verify_acyclic, ct_vote_mac, hotstuff_step_view,
        quorum_valid, sheaf_h1_holonomy3, ConsensusCell64,
    };

    pub struct DemoSummary {
        pub consensus_cell_bytes: usize,
        pub shaper_state_bytes: usize,
        pub mac_tag: u64,
        pub stream_sum_q: i64,
        pub stream_final_err: i64,
    }

    pub fn run_and_verify() -> DemoSummary {
        // --- safety_kernel (NativeArm64, zero-clang) ---
        let consensus_cell_bytes = size_of::<ConsensusCell64>();
        assert_eq!(consensus_cell_bytes, 64);

        assert_eq!(bft_threshold_ok(3, 1), 0);
        assert_eq!(bft_threshold_ok(4, 1), 1);
        assert_eq!(bft_threshold_ok(7, 2), 1);
        assert_eq!(quorum_valid(0x7, 4, 1), 1);
        assert_eq!(quorum_valid(0x3, 4, 1), 0);
        assert_eq!(sheaf_h1_holonomy3(0, 0, 0), 0);
        assert_eq!(sheaf_h1_holonomy3(1, 0, 0), 1);
        assert_eq!(hotstuff_step_view(5, 6, 6, 0x7, 0, 4, 1), 2);
        assert_eq!(hotstuff_step_view(5, 6, 4, 0x7, 1, 4, 1), 1);
        assert_eq!(hotstuff_step_view(5, 6, 4, 0x7, 0, 4, 1), 0);

        assert_eq!(causal_dag_verify_acyclic(&[0, 0, 1, 2], 4), 1);
        assert_eq!(causal_dag_verify_acyclic(&[0, 0, 3, 2], 4), 0);

        let mac_tag = ct_vote_mac(0x0123_4567_89AB_CDEF, 42, 7);
        assert_ne!(mac_tag, 0);
        assert_eq!(mac_tag, ct_vote_mac(0x0123_4567_89AB_CDEF, 42, 7));

        // --- adc_shaper (C17Ring0) ---
        let shaper_state_bytes = size_of::<ShaperState64>();
        assert_eq!(shaper_state_bytes, 64);

        assert_eq!(sd1_quant_step(127, 0, 8), 0);
        assert_eq!(sd1_next_err(127, 0, 8), 127);
        assert_eq!(sd1_quant_step(127, 254, 8), 256);
        assert_eq!(sd1_next_err(127, 254, 8), 125);
        assert_eq!(sd1_quant_step(-1, 0, 8), -256);
        assert_eq!(sd1_next_err(-1, 0, 8), 255);

        assert_eq!(schmitt_debounce(0, 0, -50, 50), 0);
        assert_eq!(schmitt_debounce(50, 0, -50, 50), 0);
        assert_eq!(schmitt_debounce(51, 0, -50, 50), 1);
        assert_eq!(schmitt_debounce(-50, 1, -50, 50), 1);
        assert_eq!(schmitt_debounce(-51, 1, -50, 50), 0);

        // 8 samples, shift_k=4 (grid step q=16): exact telescoping conservation sum(in) == sum(q) + err.
        let samples: [i64; 8] = [7, 7, 7, 7, 7, 7, 7, 7];
        let mut in_buf = [0u8; 64];
        let mut out_buf = [0u8; 64];
        for (i, s) in samples.iter().enumerate() {
            in_buf[i * 8..(i + 1) * 8].copy_from_slice(&s.to_le_bytes());
        }

        let stream_final_err = shaper_process_stream(&in_buf, &mut out_buf, 8, 4);
        let mut stream_sum_q: i64 = 0;
        for i in 0..8 {
            let bytes: [u8; 8] = out_buf[i * 8..(i + 1) * 8].try_into().unwrap();
            let q = i64::from_le_bytes(bytes);
            assert_eq!(q & 0xF, 0);
            stream_sum_q = stream_sum_q.wrapping_add(q);
        }
        let sum_in: i64 = samples.iter().copied().sum();
        assert_eq!(sum_in, 56);
        assert_eq!(stream_sum_q, 48);
        assert_eq!(stream_final_err, 8);
        assert_eq!(stream_sum_q.wrapping_add(stream_final_err), sum_in);

        DemoSummary {
            consensus_cell_bytes,
            shaper_state_bytes,
            mac_tag,
            stream_sum_q,
            stream_final_err,
        }
    }
}

#[forbid(unsafe_code)]
fn main() {
    let s = app::run_and_verify();
    println!(
        "RUST_SEED_BRIDGE_PASS arm64_cell={} c17_cell={} mac=0x{:016X} sum_q={} final_err={}",
        s.consensus_cell_bytes,
        s.shaper_state_bytes,
        s.mac_tag,
        s.stream_sum_q,
        s.stream_final_err
    );
}

#[cfg(test)]
#[forbid(unsafe_code)]
mod tests {
    use super::app;

    #[test]
    fn host_demo_verifies_both_backends() {
        let s = app::run_and_verify();
        assert_eq!(s.consensus_cell_bytes, 64);
        assert_eq!(s.shaper_state_bytes, 64);
        assert_eq!(s.stream_sum_q + s.stream_final_err, 56);
    }
}
