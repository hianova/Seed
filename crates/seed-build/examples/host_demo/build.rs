// SPDX-License-Identifier: MIT
fn main() {
    seed_build::Builder::new("../../../../apps/consensus_kernel/safety_kernel.seed")
        .backend(seed_build::Backend::NativeArm64)
        .strict_bounds(true)
        .prove(true)
        .compile()
        .expect("failed to build safety_kernel via NativeArm64");

    seed_build::Builder::new("../../../../apps/measurement_bridge/adc_shaper.seed")
        .backend(seed_build::Backend::C17Ring0)
        .strict_bounds(true)
        .prove(true)
        .compile()
        .expect("failed to build adc_shaper via C17Ring0");
}
