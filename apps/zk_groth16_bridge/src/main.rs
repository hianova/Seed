// SPDX-License-Identifier: MIT
//! External cryptographic Groth16 (BN254) prover & verifier bridge for Seed.
//!
//! Parses official `iden3` `.r1cs` v1 and `.wtns` v2 binary artifacts emitted by
//! `seed_emit_r1cs_bn254_iden3` / `seed_emit_wtns_bn254_iden3`, checks every
//! constraint natively in `ark_bn254::Fr`, runs trusted setup + Groth16 prove +
//! Groth16 verify, and verifies that mutating `public_inputs[0]` is rejected.

use ark_bn254::{Bn254, Fr};
use ark_ff::{BigInteger, One, PrimeField, Zero};
use ark_groth16::Groth16;
use ark_relations::r1cs::{
    ConstraintSynthesizer, ConstraintSystemRef, LinearCombination, SynthesisError, Variable,
};
use ark_serialize::CanonicalSerialize;
use ark_snark::SNARK;
use rand::rngs::StdRng;
use rand::SeedableRng;
use std::env;
use std::fs;
use std::path::Path;
use std::process;
use std::time::Instant;

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| "binary offset overflow".to_string())?;
        if end > self.data.len() {
            return Err(format!(
                "unexpected EOF at offset {} (need {} bytes, have {})",
                self.pos,
                n,
                self.data.len() - self.pos
            ));
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u32_le(&mut self) -> Result<u32, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64_le(&mut self) -> Result<u64, String> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn read_fr_le(&mut self) -> Result<Fr, String> {
        let b = self.take(32)?;
        // Verify canonical representative < Fr::MODULUS
        let mut limbs = [0u64; 4];
        for i in 0..4 {
            let off = i * 8;
            limbs[i] = u64::from_le_bytes([
                b[off],
                b[off + 1],
                b[off + 2],
                b[off + 3],
                b[off + 4],
                b[off + 5],
                b[off + 6],
                b[off + 7],
            ]);
        }
        let modulus = Fr::MODULUS.0;
        let mut lt = false;
        for i in (0..4).rev() {
            if limbs[i] < modulus[i] {
                lt = true;
                break;
            } else if limbs[i] > modulus[i] {
                return Err("field element exceeds BN254 Fr modulus".to_string());
            }
        }
        if !lt {
            return Err("field element equals or exceeds BN254 Fr modulus".to_string());
        }
        Ok(Fr::from_le_bytes_mod_order(b))
    }
}

fn check_bn254_prime(prime_bytes: &[u8], label: &str) -> Result<(), String> {
    let expected = Fr::MODULUS.to_bytes_le();
    if prime_bytes != expected.as_slice() {
        return Err(format!("{label}: prime does not match BN254 Fr::MODULUS"));
    }
    Ok(())
}

type R1csLc = Vec<(u32, Fr)>;
type R1csCon = (R1csLc, R1csLc, R1csLc);

struct ParsedR1cs {
    n_wires: u32,
    n_pub_out: u32,
    n_pub_in: u32,
    n_prv_in: u32,
    constraints: Vec<R1csCon>,
    wire_to_label: Vec<u64>,
}

fn read_lc(r: &mut Reader<'_>, n_wires: u32) -> Result<R1csLc, String> {
    let n_terms = r.read_u32_le()? as usize;
    let mut lc = Vec::with_capacity(n_terms);
    for _ in 0..n_terms {
        let wire = r.read_u32_le()?;
        if wire >= n_wires {
            return Err(format!(
                "constraint wire index {wire} out of range (n_wires={n_wires})"
            ));
        }
        let coeff = r.read_fr_le()?;
        lc.push((wire, coeff));
    }
    Ok(lc)
}

fn parse_r1cs(bytes: &[u8]) -> Result<ParsedR1cs, String> {
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    if magic != b"r1cs" {
        return Err("invalid .r1cs magic (expected 'r1cs')".to_string());
    }
    let version = r.read_u32_le()?;
    if version != 1 {
        return Err(format!("unsupported .r1cs version {version} (expected 1)"));
    }
    let n_sections = r.read_u32_le()?;
    if n_sections < 3 {
        return Err(format!("expected >= 3 .r1cs sections, got {n_sections}"));
    }

    let mut sec1: Option<&[u8]> = None;
    let mut sec2: Option<&[u8]> = None;
    let mut sec3: Option<&[u8]> = None;

    for _ in 0..n_sections {
        let stype = r.read_u32_le()?;
        let ssize = r.read_u64_le()? as usize;
        let payload = r.take(ssize)?;
        match stype {
            1 => sec1 = Some(payload),
            2 => sec2 = Some(payload),
            3 => sec3 = Some(payload),
            _ => {}
        }
    }

    let s1 = sec1.ok_or_else(|| "missing .r1cs section 1 (header)".to_string())?;
    let s2 = sec2.ok_or_else(|| "missing .r1cs section 2 (constraints)".to_string())?;
    let s3 = sec3.ok_or_else(|| "missing .r1cs section 3 (wire2LabelId)".to_string())?;

    let mut hr = Reader::new(s1);
    let field_size = hr.read_u32_le()?;
    if field_size != 32 {
        return Err(format!(
            "unsupported .r1cs fieldSize {field_size} (expected 32)"
        ));
    }
    let prime = hr.take(32)?;
    check_bn254_prime(prime, ".r1cs")?;
    let n_wires = hr.read_u32_le()?;
    let n_pub_out = hr.read_u32_le()?;
    let n_pub_in = hr.read_u32_le()?;
    let n_prv_in = hr.read_u32_le()?;
    let _n_labels = hr.read_u64_le()?;
    let m_constraints = hr.read_u32_le()?;
    if hr.pos != s1.len() {
        return Err("unexpected trailing bytes in .r1cs section 1".to_string());
    }

    let min_wires = 1u64 + n_pub_out as u64 + n_pub_in as u64 + n_prv_in as u64;
    if (n_wires as u64) < min_wires {
        return Err(format!(
            "invalid .r1cs wire count {n_wires} < {min_wires}"
        ));
    }

    let mut cr = Reader::new(s2);
    let mut constraints = Vec::with_capacity(m_constraints as usize);
    for _ in 0..m_constraints {
        let a = read_lc(&mut cr, n_wires)?;
        let b = read_lc(&mut cr, n_wires)?;
        let c = read_lc(&mut cr, n_wires)?;
        constraints.push((a, b, c));
    }
    if cr.pos != s2.len() {
        return Err("unexpected trailing bytes in .r1cs section 2".to_string());
    }

    let mut mr = Reader::new(s3);
    let mut wire_to_label = Vec::with_capacity(n_wires as usize);
    for _ in 0..n_wires {
        wire_to_label.push(mr.read_u64_le()?);
    }
    if mr.pos != s3.len() {
        return Err("unexpected trailing bytes in .r1cs section 3".to_string());
    }

    Ok(ParsedR1cs {
        n_wires,
        n_pub_out,
        n_pub_in,
        n_prv_in,
        constraints,
        wire_to_label,
    })
}

fn parse_wtns(bytes: &[u8]) -> Result<Vec<Fr>, String> {
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    if magic != b"wtns" {
        return Err("invalid .wtns magic (expected 'wtns')".to_string());
    }
    let version = r.read_u32_le()?;
    if version != 2 {
        return Err(format!("unsupported .wtns version {version} (expected 2)"));
    }
    let n_sections = r.read_u32_le()?;
    if n_sections < 2 {
        return Err(format!("expected >= 2 .wtns sections, got {n_sections}"));
    }

    let mut sec1: Option<&[u8]> = None;
    let mut sec2: Option<&[u8]> = None;

    for _ in 0..n_sections {
        let stype = r.read_u32_le()?;
        let ssize = r.read_u64_le()? as usize;
        let payload = r.take(ssize)?;
        match stype {
            1 => sec1 = Some(payload),
            2 => sec2 = Some(payload),
            _ => {}
        }
    }

    let s1 = sec1.ok_or_else(|| "missing .wtns section 1 (header)".to_string())?;
    let s2 = sec2.ok_or_else(|| "missing .wtns section 2 (witness)".to_string())?;

    let mut hr = Reader::new(s1);
    let field_size = hr.read_u32_le()?;
    if field_size != 32 {
        return Err(format!(
            "unsupported .wtns fieldSize {field_size} (expected 32)"
        ));
    }
    let prime = hr.take(32)?;
    check_bn254_prime(prime, ".wtns")?;
    let n_wires = hr.read_u32_le()? as usize;
    if hr.pos != s1.len() {
        return Err("unexpected trailing bytes in .wtns section 1".to_string());
    }

    let mut wr = Reader::new(s2);
    let mut witness = Vec::with_capacity(n_wires);
    for _ in 0..n_wires {
        witness.push(wr.read_fr_le()?);
    }
    if wr.pos != s2.len() {
        return Err("unexpected trailing bytes in .wtns section 2".to_string());
    }
    if witness.is_empty() || witness[0] != Fr::one() {
        return Err("invalid .wtns: wire 0 must equal 1".to_string());
    }
    Ok(witness)
}

fn eval_lc(lc: &R1csLc, wtns: &[Fr]) -> Fr {
    let mut acc = Fr::zero();
    for (wire, coeff) in lc {
        acc += *coeff * wtns[*wire as usize];
    }
    acc
}

fn verify_r1cs_native(r1cs: &ParsedR1cs, wtns: &[Fr]) -> Result<(), String> {
    if wtns.len() != r1cs.n_wires as usize {
        return Err(format!(
            "wire count mismatch: .r1cs has {}, .wtns has {}",
            r1cs.n_wires,
            wtns.len()
        ));
    }
    if r1cs.wire_to_label.len() != r1cs.n_wires as usize {
        return Err("wire2LabelId length mismatch".to_string());
    }
    for (idx, (a, b, c)) in r1cs.constraints.iter().enumerate() {
        let av = eval_lc(a, wtns);
        let bv = eval_lc(b, wtns);
        let cv = eval_lc(c, wtns);
        if av * bv != cv {
            return Err(format!(
                "constraint {idx} unsatisfied in BN254 Fr: ({av}) * ({bv}) != ({cv})"
            ));
        }
    }
    Ok(())
}

struct Iden3Circuit<'a> {
    r1cs: &'a ParsedR1cs,
    witness: Option<&'a [Fr]>,
}

impl<'a> ConstraintSynthesizer<Fr> for Iden3Circuit<'a> {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let n_wires = self.r1cs.n_wires as usize;
        let n_pub = (self.r1cs.n_pub_out + self.r1cs.n_pub_in) as usize;
        let mut vars = Vec::with_capacity(n_wires);
        vars.push(Variable::One);

        for i in 1..n_wires {
            let val_opt = self.witness.map(|w| w[i]);
            let v = if i <= n_pub {
                cs.new_input_variable(|| val_opt.ok_or(SynthesisError::AssignmentMissing))?
            } else {
                cs.new_witness_variable(|| val_opt.ok_or(SynthesisError::AssignmentMissing))?
            };
            vars.push(v);
        }

        let to_lc = |terms: &R1csLc| -> LinearCombination<Fr> {
            let mut lc = LinearCombination::zero();
            for (wire, coeff) in terms {
                lc += (*coeff, vars[*wire as usize]);
            }
            lc
        };

        for (a, b, c) in &self.r1cs.constraints {
            cs.enforce_constraint(to_lc(a), to_lc(b), to_lc(c))?;
        }
        Ok(())
    }
}

fn fr_to_dec(v: Fr) -> String {
    let mut limbs = v.into_bigint().0;
    if limbs == [0, 0, 0, 0] {
        return "0".to_string();
    }
    let mut digits = Vec::new();
    while limbs != [0, 0, 0, 0] {
        let mut rem: u128 = 0;
        for i in (0..4).rev() {
            let cur = (rem << 64) | (limbs[i] as u128);
            limbs[i] = (cur / 10) as u64;
            rem = cur % 10;
        }
        digits.push((b'0' + rem as u8) as char);
    }
    digits.into_iter().rev().collect()
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        return Err(format!(
            "usage: {} <circuit.r1cs> <witness.wtns>",
            args.first().map(String::as_str).unwrap_or("zk_groth16_bridge")
        ));
    }

    let r1cs_path = Path::new(&args[1]);
    let wtns_path = Path::new(&args[2]);
    let fn_name = r1cs_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("circuit");

    let r1cs_bytes = fs::read(r1cs_path)
        .map_err(|e| format!("failed to read {}: {e}", r1cs_path.display()))?;
    let wtns_bytes = fs::read(wtns_path)
        .map_err(|e| format!("failed to read {}: {e}", wtns_path.display()))?;

    let r1cs = parse_r1cs(&r1cs_bytes)?;
    let wtns = parse_wtns(&wtns_bytes)?;
    verify_r1cs_native(&r1cs, &wtns)?;

    let n_pub = (r1cs.n_pub_out + r1cs.n_pub_in) as usize;
    if r1cs.n_pub_out < 1 || 1 + n_pub > wtns.len() {
        return Err("expected at least 1 public output wire".to_string());
    }
    let public_inputs: Vec<Fr> = wtns[1..(1 + n_pub)].to_vec();

    // Deterministic RNG seed strictly for reproducible trusted setup / proving demo
    let mut rng = StdRng::seed_from_u64(0x5EED_B175_2540_0001u64);

    let setup_circuit = Iden3Circuit {
        r1cs: &r1cs,
        witness: None,
    };
    let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(setup_circuit, &mut rng)
        .map_err(|e| format!("circuit_specific_setup failed: {e}"))?;
    let pvk = Groth16::<Bn254>::process_vk(&vk)
        .map_err(|e| format!("process_vk failed: {e}"))?;

    let prove_circuit = Iden3Circuit {
        r1cs: &r1cs,
        witness: Some(&wtns),
    };
    let t_prove = Instant::now();
    let proof = Groth16::<Bn254>::prove(&pk, prove_circuit, &mut rng)
        .map_err(|e| format!("prove failed: {e}"))?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;

    let t_verify = Instant::now();
    let valid = Groth16::<Bn254>::verify_proof(&pvk, &proof, &public_inputs)
        .map_err(|e| format!("verify_proof failed: {e}"))?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;
    if !valid {
        return Err("honest Groth16 proof FAILED verification".to_string());
    }

    // Negative forgery test: tamper with public output wire w1
    let mut forged_inputs = public_inputs.clone();
    forged_inputs[0] += Fr::from(1u64);
    let forged_ok = Groth16::<Bn254>::verify_proof(&pvk, &proof, &forged_inputs)
        .map_err(|e| format!("forgery verify_proof errored: {e}"))?;
    if forged_ok {
        return Err("SECURITY FAILURE: forged public_inputs[0] was accepted!".to_string());
    }

    let mut proof_bytes_vec = Vec::new();
    proof
        .serialize_compressed(&mut proof_bytes_vec)
        .map_err(|e| format!("proof serialize failed: {e}"))?;

    let pub_out_str = fr_to_dec(public_inputs[0]);
    println!(
        "GROTH16_EXTERNAL_VERIFY_PASS fn={} vars={} cons={} pub_out={} pub_in={} prv_in={} proof_bytes={} prove_ms={:.3} verify_ms={:.3} forgery_rejected=1",
        fn_name,
        r1cs.n_wires,
        r1cs.constraints.len(),
        pub_out_str,
        r1cs.n_pub_in,
        r1cs.n_prv_in,
        proof_bytes_vec.len(),
        prove_ms,
        verify_ms
    );
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("GROTH16_EXTERNAL_VERIFY_FAIL error={e}");
        process::exit(1);
    }
}
