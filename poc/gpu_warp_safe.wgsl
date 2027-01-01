// SPDX-License-Identifier: MIT
// Seed Layer 2 GPU Compute Shader (Uniform/Lane WarpDRF-safe)
// Audited via: auditor gpu poc/gpu_warp_safe.wgsl --strict

@group(0) @binding(0) var<storage, read_write> data: array<u32>;
@group(0) @binding(1) var<uniform> params: vec4<u32>;

var<workgroup> smem: array<u32, 64>;

@compute @workgroup_size(64, 1, 1)
fn seed_walsh_lifting_kernel(
    @builtin(local_invocation_index) lid: u32,
    @builtin(global_invocation_id) gid: vec3<u32>,
) {
    // Load into workgroup shared memory (1 element per lane, 0 bank conflicts)
    let x = data[gid.x];
    smem[lid] = x ^ params.x;

    // Barrier ONLY in strictly Uniform control flow (never inside Lane branch!)
    workgroupBarrier();

    // 4-point Walsh butterfly pair step (pure XOR/add/sub, 0 float, 0 div)
    let partner = lid ^ 1u;
    let a = smem[lid];
    let b = smem[partner];
    workgroupBarrier();

    let out_val = select(b - a, a + b, (lid & 1u) == 0u);
    smem[lid] = out_val;
    workgroupBarrier();

    data[gid.x] = smem[lid];
}
