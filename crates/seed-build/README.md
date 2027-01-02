# seed-build

Zero-dependency Rust build-time bridge (pure `std`) for compiling proof-carrying `.seed` kernels into static libraries and safe Rust bindings.

## Backends

- `Backend::NativeArm64`: zero-clang direct Pure-GPR AArch64 object (`seed emit-arm64` + `seed audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict` + `ar`).
- `Backend::C17Ring0`: strict Ring-0 C17 header (`seed build --with-pod --ring0-strict`) + generated `seed_abi_*` shim (`cc -std=c17 -O2 -Wall -Wextra -Werror -c` + `ar`).
- `Backend::Auto`: picks `NativeArm64` on `aarch64-apple-darwin`, `C17Ring0` elsewhere.

## Quickstart

In `Cargo.toml`:

```toml
[build-dependencies]
seed-build = { path = "crates/seed-build" }
```

In `build.rs`:

```rust
fn main() {
    seed_build::Builder::new("path/to/kernel.seed")
        .strict_bounds(true)
        .prove(true)
        .backend(seed_build::Backend::Auto)
        .compile()
        .expect("seed kernel build failed");
}
```

Include the generated module from `OUT_DIR`:

```rust
mod kernel {
    include!(concat!(env!("OUT_DIR"), "/kernel.rs"));
}

#[forbid(unsafe_code)]
mod app {
    // All user code stays safe Rust; the FFI `unsafe` block is confined to `kernel`.
}
```

> Note: Because `include!` expands into the including crate, crate-root `#![forbid(unsafe_code)]` would reject the generated `unsafe` FFI call inside `kernel`. Place `#[forbid(unsafe_code)]` on all user modules/functions/tests (or put the `include!` in a dedicated FFI wrapper crate if you require crate-root `#![forbid(unsafe_code)]`).

Run the demo and tests:

```sh
cargo test
cd examples/host_demo && cargo test -- --nocapture && cargo run
```
