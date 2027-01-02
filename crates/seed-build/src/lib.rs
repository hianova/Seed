// SPDX-License-Identifier: MIT
//! Zero-dependency Rust build-time bridge for Seed proof-carrying kernels.
//!
//! Supports two backends:
//! - [`Backend::NativeArm64`]: `seed emit-arm64` + `seed audit-bin --strict` + `ar` (zero clang).
//! - [`Backend::C17Ring0`]: `seed build --with-pod --ring0-strict` + generated C17 ABI shim + `cc` + `ar`.
//!
//! Both backends emit a safe Rust module into `$OUT_DIR/<lib>.rs` wrapping the FFI boundary
//! and `#[repr(C, align(64))]` `cell64` definitions with compile-time size assertions.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Code-generation backend for compiling a `.seed` kernel into a static library.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Selects `NativeArm64` on `aarch64-apple-darwin`, `C17Ring0` elsewhere.
    Auto,
    /// Zero-clang direct Pure-GPR AArch64 Mach-O object emitter + `seed audit-bin --strict`.
    NativeArm64,
    /// Strict Ring-0 C17 header (`--with-pod --ring0-strict`) + generated `seed_abi_*` shim.
    C17Ring0,
}

impl Backend {
    fn resolve(self) -> Self {
        match self {
            Self::Auto => {
                let is_arm64_darwin = match (
                    env::var("CARGO_CFG_TARGET_ARCH").ok().as_deref(),
                    env::var("CARGO_CFG_TARGET_OS").ok().as_deref(),
                ) {
                    (Some("aarch64"), Some("macos")) => true,
                    (Some(_), Some(_)) => false,
                    _ => cfg!(all(target_arch = "aarch64", target_os = "macos")),
                };
                if is_arm64_darwin {
                    Self::NativeArm64
                } else {
                    Self::C17Ring0
                }
            }
            other => other,
        }
    }
}

/// Output paths and resolved backend produced by [`Builder::compile`].
#[derive(Clone, Debug)]
pub struct CompiledKernel {
    pub rs_path: PathBuf,
    pub lib_path: PathBuf,
    pub backend: Backend,
}

/// Builder configuring verification, backend selection, and binding generation for a `.seed` file.
#[derive(Clone, Debug)]
pub struct Builder {
    seed_path: PathBuf,
    seed_bin: Option<PathBuf>,
    strict_bounds: bool,
    prove: bool,
    backend: Backend,
    lib_name: Option<String>,
}

impl Builder {
    pub fn new(seed_path: impl Into<PathBuf>) -> Self {
        Self {
            seed_path: seed_path.into(),
            seed_bin: None,
            strict_bounds: true,
            prove: false,
            backend: Backend::Auto,
            lib_name: None,
        }
    }

    pub fn seed_bin(mut self, path: impl Into<PathBuf>) -> Self {
        self.seed_bin = Some(path.into());
        self
    }

    pub fn strict_bounds(mut self, enabled: bool) -> Self {
        self.strict_bounds = enabled;
        self
    }

    pub fn prove(mut self, enabled: bool) -> Self {
        self.prove = enabled;
        self
    }

    pub fn backend(mut self, backend: Backend) -> Self {
        self.backend = backend;
        self
    }

    pub fn lib_name(mut self, name: impl Into<String>) -> Self {
        self.lib_name = Some(name.into());
        self
    }

    /// Runs Seed checks/proofs, builds the static library in `$OUT_DIR`, emits Cargo link directives,
    /// and writes the generated safe Rust wrapper module to `$OUT_DIR/<lib>.rs`.
    pub fn compile(self) -> Result<CompiledKernel, String> {
        if !self.seed_path.exists() {
            return Err(format!("seed source not found: {}", self.seed_path.display()));
        }
        println!("cargo:rerun-if-changed={}", self.seed_path.display());
        println!("cargo:rerun-if-env-changed=SEED_BIN");

        let out_dir = PathBuf::from(
            env::var("OUT_DIR").map_err(|_| "OUT_DIR is not set (call from build.rs)".to_string())?,
        );
        fs::create_dir_all(&out_dir)
            .map_err(|e| format!("failed to create OUT_DIR {}: {e}", out_dir.display()))?;

        let lib_name = match self.lib_name {
            Some(n) if !n.is_empty() => sanitize_ident(&n),
            _ => self
                .seed_path
                .file_stem()
                .and_then(|s| s.to_str())
                .map(sanitize_ident)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| format!("cannot derive lib name from {}", self.seed_path.display()))?,
        };

        let seed_bin = discover_seed_bin(self.seed_bin.as_deref(), &self.seed_path)?;
        let backend = self.backend.resolve();

        if self.strict_bounds {
            let out = run_cmd(
                Command::new(&seed_bin)
                    .arg("check")
                    .arg("--strict-bounds")
                    .arg("--bounds-report")
                    .arg(&self.seed_path),
                "seed check --strict-bounds",
            )?;
            if !out.contains("unproved=0") || !out.contains("oob=0") {
                return Err(format!(
                    "strict bounds check did not prove all accesses (expected unproved=0 and oob=0):\n{out}"
                ));
            }
        }

        if self.prove {
            let out = run_cmd(
                Command::new(&seed_bin)
                    .arg("prove")
                    .arg(&self.seed_path)
                    .arg("--strict"),
                "seed prove --strict",
            )?;
            if !out.contains("refuted=0") || !out.contains("skipped=0") {
                return Err(format!(
                    "seed prove did not verify all properties (expected refuted=0 and skipped=0):\n{out}"
                ));
            }
        }

        let src = fs::read_to_string(&self.seed_path)
            .map_err(|e| format!("failed to read {}: {e}", self.seed_path.display()))?;
        let module = parse_seed_module(&src)?;

        let lib_path = out_dir.join(format!("lib{lib_name}.a"));
        let obj_path = out_dir.join(format!("{lib_name}.o"));
        let _ = fs::remove_file(&lib_path);

        match backend {
            Backend::NativeArm64 => {
                run_cmd(
                    Command::new(&seed_bin)
                        .arg("emit-arm64")
                        .arg(&self.seed_path)
                        .arg("-o")
                        .arg(&obj_path),
                    "seed emit-arm64",
                )?;
                let audit = run_cmd(
                    Command::new(&seed_bin)
                        .arg("audit-bin")
                        .arg("--arm64")
                        .arg("--pure-gpr")
                        .arg("--zero-undef")
                        .arg("--no-path-leaks")
                        .arg("--strict")
                        .arg(&obj_path),
                    "seed audit-bin --strict",
                )?;
                if !audit.contains("ok=true") {
                    return Err(format!("seed audit-bin did not report ok=true:\n{audit}"));
                }
                run_cmd(
                    Command::new("ar").arg("rcs").arg(&lib_path).arg(&obj_path),
                    "ar rcs (NativeArm64)",
                )?;
            }
            Backend::C17Ring0 => {
                let hdr_name = format!("{lib_name}_gen.h");
                let hdr_path = out_dir.join(&hdr_name);
                let abi_path = out_dir.join(format!("{lib_name}_abi.c"));
                run_cmd(
                    Command::new(&seed_bin)
                        .arg("build")
                        .arg(&self.seed_path)
                        .arg("-o")
                        .arg(&hdr_path)
                        .arg("--with-pod")
                        .arg("--ring0-strict"),
                    "seed build --with-pod --ring0-strict",
                )?;
                let abi_c = emit_c17_abi_shim(&hdr_name, &module);
                fs::write(&abi_path, abi_c)
                    .map_err(|e| format!("failed to write {}: {e}", abi_path.display()))?;
                let cc = env::var("CC").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| "cc".into());
                run_cmd(
                    Command::new(cc)
                        .arg("-std=c17")
                        .arg("-O2")
                        .arg("-Wall")
                        .arg("-Wextra")
                        .arg("-Werror")
                        .arg("-Wno-unused-function")
                        .arg("-Wno-unused-variable")
                        .arg(format!("-I{}", out_dir.display()))
                        .arg("-c")
                        .arg(&abi_path)
                        .arg("-o")
                        .arg(&obj_path),
                    "cc -std=c17 -O2 -Wall -Wextra -Werror",
                )?;
                run_cmd(
                    Command::new("ar").arg("rcs").arg(&lib_path).arg(&obj_path),
                    "ar rcs (C17Ring0)",
                )?;
            }
            Backend::Auto => unreachable!("backend is always resolved"),
        }

        let rs_path = out_dir.join(format!("{lib_name}.rs"));
        let rs_src = emit_rust_bindings(&module, backend);
        fs::write(&rs_path, rs_src)
            .map_err(|e| format!("failed to write {}: {e}", rs_path.display()))?;

        println!("cargo:rustc-link-search=native={}", out_dir.display());
        println!("cargo:rustc-link-lib=static={lib_name}");

        Ok(CompiledKernel {
            rs_path,
            lib_path,
            backend,
        })
    }
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn discover_seed_bin(explicit: Option<&Path>, seed_path: &Path) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return if p.exists() {
            Ok(p.to_path_buf())
        } else {
            Err(format!("explicit seed binary not found: {}", p.display()))
        };
    }
    if let Ok(env_bin) = env::var("SEED_BIN") {
        if !env_bin.is_empty() {
            let p = PathBuf::from(&env_bin);
            return if p.exists() {
                Ok(p)
            } else {
                Err(format!("SEED_BIN does not exist: {}", p.display()))
            };
        }
    }
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Ok(manifest) = env::var("CARGO_MANIFEST_DIR") {
        roots.push(PathBuf::from(manifest));
    }
    if let Ok(canon) = fs::canonicalize(seed_path) {
        roots.push(canon);
    } else {
        roots.push(seed_path.to_path_buf());
    }
    for root in roots {
        for anc in root.ancestors() {
            let cand = anc.join("build").join("seed");
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join("seed");
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    Err("could not locate `seed` binary (set .seed_bin(), SEED_BIN, or build build/seed)".into())
}

fn run_cmd(cmd: &mut Command, label: &str) -> Result<String, String> {
    let output = cmd
        .output()
        .map_err(|e| format!("{label}: failed to spawn process: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = if stderr.is_empty() {
        stdout.into_owned()
    } else if stdout.is_empty() {
        stderr.into_owned()
    } else {
        format!("{stdout}\n{stderr}")
    };
    if !output.status.success() {
        return Err(format!("{label} failed ({}):\n{combined}", output.status));
    }
    Ok(combined)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Cell64Def {
    name: String,
    fields: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ParamTy {
    Scalar { rust_ty: &'static str, signed: bool },
    SliceU8 { is_mut: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FnDef {
    name: String,
    params: Vec<(String, ParamTy)>,
    ret_rust_ty: &'static str,
    ret_signed: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct SeedModule {
    cells: Vec<Cell64Def>,
    fns: Vec<FnDef>,
}

fn strip_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn parse_cell_field_type(ty: &str) -> Option<String> {
    let t = ty.trim();
    match t {
        "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "u128" | "i128"
        | "bool" => Some(t.to_string()),
        _ if t.starts_with("Scaled<") && t.ends_with('>') => Some("i64".to_string()),
        _ if t.starts_with("Vector<") && t.ends_with('>') => {
            let inner = &t["Vector<".len()..t.len() - 1];
            let mut parts = inner.split(',');
            let elem = parts.next()?.trim();
            let len_str = parts.next()?.trim();
            if parts.next().is_some() || elem != "u8" {
                return None;
            }
            let len: usize = len_str.parse().ok()?;
            Some(format!("[u8; {len}]"))
        }
        _ => None,
    }
}

fn parse_param_type(ty: &str, is_mut: bool) -> Option<ParamTy> {
    let t = ty.trim();
    match t {
        "Slice<u8>" => Some(ParamTy::SliceU8 { is_mut }),
        "Secret<u64>" | "u64" => Some(ParamTy::Scalar { rust_ty: "u64", signed: false }),
        "i64" => Some(ParamTy::Scalar { rust_ty: "i64", signed: true }),
        "u32" => Some(ParamTy::Scalar { rust_ty: "u32", signed: false }),
        "i32" => Some(ParamTy::Scalar { rust_ty: "i32", signed: true }),
        "u16" => Some(ParamTy::Scalar { rust_ty: "u16", signed: false }),
        "i16" => Some(ParamTy::Scalar { rust_ty: "i16", signed: true }),
        "u8" => Some(ParamTy::Scalar { rust_ty: "u8", signed: false }),
        "i8" => Some(ParamTy::Scalar { rust_ty: "i8", signed: true }),
        "bool" => Some(ParamTy::Scalar { rust_ty: "bool", signed: false }),
        _ => None,
    }
}

fn parse_ret_type(ty: &str) -> Option<(&'static str, bool)> {
    match ty.trim() {
        "Secret<u64>" | "u64" => Some(("u64", false)),
        "i64" => Some(("i64", true)),
        "u32" => Some(("u32", false)),
        "i32" => Some(("i32", true)),
        "u16" => Some(("u16", false)),
        "i16" => Some(("i16", true)),
        "u8" => Some(("u8", false)),
        "i8" => Some(("i8", true)),
        "bool" => Some(("bool", false)),
        _ => None,
    }
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(s[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn parse_ident(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let end = s.find(|c: char| !is_ident_char(c)).unwrap_or(s.len());
    if end == 0 {
        None
    } else {
        Some((&s[..end], &s[end..]))
    }
}

fn parse_seed_module(src: &str) -> Result<SeedModule, String> {
    let clean = strip_comments(src);
    let mut module = SeedModule::default();
    let mut idx = 0;
    let bytes = clean.as_bytes();

    while idx < bytes.len() {
        // Match keyword `pub` at a word boundary and top-level brace depth (skip body blocks).
        if bytes[idx] == b'{' {
            let mut depth = 1i32;
            idx += 1;
            while idx < bytes.len() && depth > 0 {
                if bytes[idx] == b'{' {
                    depth += 1;
                } else if bytes[idx] == b'}' {
                    depth -= 1;
                }
                idx += 1;
            }
            continue;
        }
        let rest = &clean[idx..];
        let at_boundary = idx == 0 || !is_ident_char(clean[..idx].chars().next_back().unwrap());
        if at_boundary && rest.starts_with("pub") && rest[3..].starts_with(char::is_whitespace) {
            let after_pub = rest[3..].trim_start();
            if let Some(after_kw) = after_pub.strip_prefix("cell64") {
                if after_kw.starts_with(char::is_whitespace) {
                    if let Some((name, rem)) = parse_ident(after_kw) {
                        if let Some(brace_rel) = rem.find('{') {
                            let body_start = idx + (clean[idx..].len() - rem.len()) + brace_rel + 1;
                            if let Some(body_rel_end) = clean[body_start..].find('}') {
                                let body = &clean[body_start..body_start + body_rel_end];
                                let mut fields = Vec::new();
                                let mut ok = true;
                                for line in body.lines() {
                                    let entry = line.trim().trim_end_matches(',');
                                    if entry.is_empty() {
                                        continue;
                                    }
                                    let Some((fname, fty)) = entry.split_once(':') else {
                                        ok = false;
                                        break;
                                    };
                                    let Some(rust_ty) = parse_cell_field_type(fty) else {
                                        ok = false;
                                        break;
                                    };
                                    fields.push((fname.trim().to_string(), rust_ty));
                                }
                                if ok && !fields.is_empty() {
                                    module.cells.push(Cell64Def {
                                        name: name.to_string(),
                                        fields,
                                    });
                                }
                                idx = body_start + body_rel_end + 1;
                                continue;
                            }
                        }
                    }
                }
            } else if let Some(after_kw) = after_pub.strip_prefix("fn") {
                if after_kw.starts_with(char::is_whitespace) {
                    if let Some((name, rem)) = parse_ident(after_kw) {
                        let rem_ws = rem.trim_start();
                        if let Some(after_lp) = rem_ws.strip_prefix('(') {
                            if let Some(rp_rel) = after_lp.find(')') {
                                let params_str = &after_lp[..rp_rel];
                                let after_rp = after_lp[rp_rel + 1..].trim_start();
                                // Skip past optional `needs [...]` / `where ...` up to `{`.
                                let header_end = after_rp.find('{').unwrap_or(after_rp.len());
                                let ret_clause = after_rp[..header_end].trim();
                                let ret_opt = ret_clause.strip_prefix("->").and_then(|r| {
                                    let before_needs = r.split("needs").next().unwrap_or(r);
                                    let before_where =
                                        before_needs.split("where").next().unwrap_or(before_needs);
                                    parse_ret_type(before_where)
                                });
                                if let Some((ret_rust_ty, ret_signed)) = ret_opt {
                                    let mut params = Vec::new();
                                    let mut supported = true;
                                    for raw_p in split_top_level_commas(params_str) {
                                        let Some((lhs, rhs)) = raw_p.split_once(':') else {
                                            supported = false;
                                            break;
                                        };
                                        let lhs_t = lhs.trim();
                                        let (is_mut, pname) =
                                            if let Some(rest_p) = lhs_t.strip_prefix("mut") {
                                                if rest_p.starts_with(char::is_whitespace) {
                                                    (true, rest_p.trim())
                                                } else {
                                                    (false, lhs_t)
                                                }
                                            } else {
                                                (false, lhs_t)
                                            };
                                        let Some(pty) = parse_param_type(rhs, is_mut) else {
                                            supported = false;
                                            break;
                                        };
                                        params.push((pname.to_string(), pty));
                                    }
                                    if supported {
                                        module.fns.push(FnDef {
                                            name: name.to_string(),
                                            params,
                                            ret_rust_ty,
                                            ret_signed,
                                        });
                                    }
                                }
                                let advance = clean[idx..].len() - after_rp.len() + header_end;
                                idx += advance;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        let ch = clean[idx..].chars().next().unwrap();
        idx += ch.len_utf8();
    }

    Ok(module)
}

fn emit_c17_abi_shim(hdr_name: &str, module: &SeedModule) -> String {
    let mut out = String::new();
    out.push_str("/* Generated by seed-build (C17Ring0 ABI shim) */\n");
    out.push_str("#include <stdint.h>\n");
    out.push_str(&format!("#include \"{hdr_name}\"\n\n"));

    for f in &module.fns {
        let mut c_params = Vec::new();
        let mut c_args = Vec::new();
        let mut body = String::new();
        for (pname, pty) in &f.params {
            match pty {
                ParamTy::Scalar { .. } => {
                    c_params.push(format!("uint64_t {pname}"));
                    c_args.push(pname.clone());
                }
                ParamTy::SliceU8 { is_mut: false } => {
                    c_params.push(format!("const uint8_t *{pname}_ptr"));
                    c_params.push(format!("uint64_t {pname}_len"));
                    body.push_str(&format!(
                        "    seed_slice_u8_t {pname}_s;\n    {pname}_s.ptr = (uint8_t *)(uintptr_t){pname}_ptr;\n    {pname}_s.len = {pname}_len;\n"
                    ));
                    c_args.push(format!("{pname}_s"));
                }
                ParamTy::SliceU8 { is_mut: true } => {
                    c_params.push(format!("uint8_t *{pname}_ptr"));
                    c_params.push(format!("uint64_t {pname}_len"));
                    body.push_str(&format!(
                        "    seed_slice_u8_t {pname}_s;\n    {pname}_s.ptr = {pname}_ptr;\n    {pname}_s.len = {pname}_len;\n"
                    ));
                    c_args.push(format!("{pname}_s"));
                }
            }
        }
        let sig_params = if c_params.is_empty() {
            "void".to_string()
        } else {
            c_params.join(", ")
        };
        out.push_str(&format!("uint64_t seed_abi_{}({sig_params}) {{\n", f.name));
        out.push_str(&body);
        out.push_str(&format!(
            "    return seed_fn_{}({});\n}}\n\n",
            f.name,
            c_args.join(", ")
        ));
    }
    out
}

fn emit_rust_bindings(module: &SeedModule, backend: Backend) -> String {
    let mut out = String::new();
    let backend_label = match backend {
        Backend::NativeArm64 => "NativeArm64",
        Backend::C17Ring0 => "C17Ring0",
        Backend::Auto => "Auto",
    };
    out.push_str(&format!(
        "// Generated by seed-build (backend: {backend_label}). Do not edit.\n\n"
    ));

    for cell in &module.cells {
        out.push_str("#[allow(dead_code)]\n");
        out.push_str("#[repr(C, align(64))]\n");
        out.push_str("#[derive(Clone, Copy, Debug)]\n");
        out.push_str(&format!("pub struct {} {{\n", cell.name));
        for (fname, fty) in &cell.fields {
            out.push_str(&format!("    pub {fname}: {fty},\n"));
        }
        out.push_str("}\n");
        out.push_str(&format!(
            "const _: () = assert!(core::mem::size_of::<{}>() == 64);\n\n",
            cell.name
        ));
    }

    // Both NativeArm64 (seed_emit_arm64.c) and C17Ring0 (seed_abi_*) pass Slice<u8> as two
    // separate scalar register/stack slots: (ptr, len), and all scalars as 64-bit GPR bits.
    let prefix = match backend {
        Backend::NativeArm64 => "",
        Backend::C17Ring0 => "seed_abi_",
        Backend::Auto => "",
    };

    if !module.fns.is_empty() {
        out.push_str("#[allow(dead_code)]\nmod ffi {\n    extern \"C\" {\n");
        for f in &module.fns {
            let mut ffi_params = Vec::new();
            for (pname, pty) in &f.params {
                match pty {
                    ParamTy::Scalar { .. } => ffi_params.push(format!("{pname}: u64")),
                    ParamTy::SliceU8 { is_mut: false } => {
                        ffi_params.push(format!("{pname}_ptr: *const u8"));
                        ffi_params.push(format!("{pname}_len: u64"));
                    }
                    ParamTy::SliceU8 { is_mut: true } => {
                        ffi_params.push(format!("{pname}_ptr: *mut u8"));
                        ffi_params.push(format!("{pname}_len: u64"));
                    }
                }
            }
            out.push_str(&format!(
                "        pub(super) fn {prefix}{}({}) -> u64;\n",
                f.name,
                ffi_params.join(", ")
            ));
        }
        out.push_str("    }\n}\n\n");
    }

    for f in &module.fns {
        let mut pub_params = Vec::new();
        let mut call_args = Vec::new();
        for (pname, pty) in &f.params {
            match pty {
                ParamTy::Scalar { rust_ty, signed } => {
                    pub_params.push(format!("{pname}: {rust_ty}"));
                    let arg = if *rust_ty == "bool" {
                        format!("u64::from({pname})")
                    } else if *signed {
                        format!("({pname} as i64) as u64")
                    } else {
                        format!("{pname} as u64")
                    };
                    call_args.push(arg);
                }
                ParamTy::SliceU8 { is_mut: false } => {
                    pub_params.push(format!("{pname}: &[u8]"));
                    call_args.push(format!("{pname}.as_ptr()"));
                    call_args.push(format!("{pname}.len() as u64"));
                }
                ParamTy::SliceU8 { is_mut: true } => {
                    pub_params.push(format!("{pname}: &mut [u8]"));
                    call_args.push(format!("{pname}.as_mut_ptr()"));
                    call_args.push(format!("{pname}.len() as u64"));
                }
            }
        }
        let call_expr = format!("unsafe {{ ffi::{prefix}{}({}) }}", f.name, call_args.join(", "));
        let ret_expr = if f.ret_rust_ty == "bool" {
            format!("{call_expr} != 0")
        } else if f.ret_rust_ty == "u64" {
            call_expr
        } else if f.ret_signed {
            format!("({call_expr} as i64) as {}", f.ret_rust_ty)
        } else {
            format!("{call_expr} as {}", f.ret_rust_ty)
        };
        out.push_str("#[allow(dead_code)]\n");
        out.push_str(&format!(
            "pub fn {}({}) -> {} {{\n    {ret_expr}\n}}\n\n",
            f.name,
            pub_params.join(", "),
            f.ret_rust_ty
        ));
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_cell64_scalars_secret_slices_and_needs() {
        let src = r#"
// Leading comment
pub cell64 Packet64 {
    seq: u64
    delta: i64
    flag: bool
    fixed: Scaled<i64, 16>
    pad: Vector<u8, 32>
}

/* Block comment with pub fn ignored() -> u64 {} */
pub fn mix_secret(secret_key: Secret<u64>, x: i64, ok: bool) -> Secret<u64> needs [Erase(0)] {
    secret_key ^ (x as u64)
}

pub fn stream_op(
    src: Slice<u8>,
    mut dst: Slice<u8>,
    count: u64
) -> i64 {
    0
}

pub fn exotic_skip(v: R4) -> R4 {
    v
}

fn private_ignored(a: u64) -> u64 {
    a
}
"#;
        let m = parse_seed_module(src).expect("parse should succeed");
        assert_eq!(m.cells.len(), 1);
        assert_eq!(m.cells[0].name, "Packet64");
        assert_eq!(
            m.cells[0].fields,
            vec![
                ("seq".into(), "u64".into()),
                ("delta".into(), "i64".into()),
                ("flag".into(), "bool".into()),
                ("fixed".into(), "i64".into()),
                ("pad".into(), "[u8; 32]".into()),
            ]
        );
        assert_eq!(m.fns.len(), 2);
        assert_eq!(m.fns[0].name, "mix_secret");
        assert_eq!(m.fns[0].ret_rust_ty, "u64");
        assert_eq!(m.fns[0].params.len(), 3);
        assert_eq!(m.fns[1].name, "stream_op");
        assert_eq!(m.fns[1].ret_rust_ty, "i64");
        assert!(m.fns[1].ret_signed);
        assert_eq!(
            m.fns[1].params[0].1,
            ParamTy::SliceU8 { is_mut: false }
        );
        assert_eq!(
            m.fns[1].params[1].1,
            ParamTy::SliceU8 { is_mut: true }
        );
    }

    #[test]
    fn emits_distinct_symbols_for_arm64_and_c17_backends() {
        let src = r#"
pub fn f(src: Slice<u8>, mut dst: Slice<u8>, shift: u64) -> i64 {
    0
}
"#;
        let m = parse_seed_module(src).unwrap();
        let arm = emit_rust_bindings(&m, Backend::NativeArm64);
        assert!(arm.contains("pub(super) fn f(src_ptr: *const u8, src_len: u64, dst_ptr: *mut u8, dst_len: u64, shift: u64) -> u64;"));
        assert!(arm.contains("unsafe { ffi::f("));
        assert!(arm.contains("pub fn f(src: &[u8], dst: &mut [u8], shift: u64) -> i64"));

        let c17 = emit_rust_bindings(&m, Backend::C17Ring0);
        assert!(c17.contains("pub(super) fn seed_abi_f(src_ptr: *const u8, src_len: u64, dst_ptr: *mut u8, dst_len: u64, shift: u64) -> u64;"));
        assert!(c17.contains("unsafe { ffi::seed_abi_f("));

        let shim = emit_c17_abi_shim("test_gen.h", &m);
        assert!(shim.contains("uint64_t seed_abi_f(const uint8_t *src_ptr, uint64_t src_len, uint8_t *dst_ptr, uint64_t dst_len, uint64_t shift)"));
        assert!(shim.contains("return seed_fn_f(src_s, dst_s, shift);"));
    }
}
