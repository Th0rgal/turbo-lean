//! Phase 5 Lane 3 end-to-end integration tests:
//! 1. Diff-scoped `--delta-from` `.tlpack` export (1-file edit exports only affected cone delta blobs)
//!    and clean-store base+delta import round-trip (including `DeltaManifest` JSON base).
//! 2. Fail-closed `BaseAttestation` verification on import: missing base, tampered base,
//!    tampered signed `base_attestation`, untrusted-base-to-trusted-delta promotion, and
//!    untrusted delta rejected as trusted.
//! 3. `impact --changed-from <git-rev> --json` exact multi-file union & Lake-input invalidation,
//!    plus `hydrate-traces` restoring Lake `.trace` sidecars so `lake build --no-build` exits 0.

use ed25519_dalek::SigningKey;
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_p5_lane3_{}_{}_{}",
            prefix,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn turbo_bin() -> &'static str {
    env!("CARGO_BIN_EXE_turbo-lean")
}

fn run_turbo(cache_dir: Option<&Path>, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(turbo_bin());
    if let Some(cd) = cache_dir {
        cmd.arg("--cache-dir").arg(cd);
    }
    cmd.args(args)
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
        .env("LEAN_NUM_THREADS", "2");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn turbo-lean")
}

fn run_turbo_json(cache_dir: Option<&Path>, args: &[&str], extra_env: &[(&str, &str)]) -> Value {
    let out = run_turbo(cache_dir, args, extra_env);
    assert!(
        out.status.success(),
        "turbo-lean {:?} failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "Invalid JSON from turbo-lean {:?}: {e}\nstdout:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout)
        )
    })
}

fn git_cmd(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn git_init_and_commit(dir: &Path, msg: &str) -> String {
    if !dir.join(".git").exists() {
        git_cmd(dir, &["init", "-q"]);
    }
    git_cmd(dir, &["add", "-A"]);
    git_cmd(
        dir,
        &[
            "-c",
            "user.name=P5 Lane3 Test",
            "-c",
            "user.email=p5-lane3@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            msg,
        ],
    );
    git_cmd(dir, &["rev-parse", "HEAD"])
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write file");
}

fn read_tlpack_header(path: &Path) -> (Vec<u8>, Value, Vec<u8>) {
    let bytes = fs::read(path).expect("read .tlpack");
    assert!(bytes.len() >= 16, "pack too short");
    assert!(
        bytes.starts_with(b"TLPK\x00\x00\x00\x02") || bytes.starts_with(b"TLPK\x00\x00\x00\x03"),
        "expected TLPK v2/v3 header"
    );
    let hlen = u64::from_le_bytes(bytes[8..16].try_into().unwrap()) as usize;
    let hdr_bytes = bytes[16..16 + hlen].to_vec();
    let manifest: Value = serde_json::from_slice(&hdr_bytes).expect("parse pack header JSON");
    let payload = bytes[16 + hlen..].to_vec();
    (bytes[0..8].to_vec(), manifest, payload)
}

fn write_tlpack(path: &Path, magic: &[u8], manifest: &Value, payload: &[u8]) {
    let hdr = serde_json::to_vec(manifest).expect("serialize pack manifest");
    let mut out = Vec::with_capacity(16 + hdr.len() + payload.len());
    out.extend_from_slice(magic);
    out.extend_from_slice(&(hdr.len() as u64).to_le_bytes());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(payload);
    fs::write(path, out).expect("write mutated .tlpack");
}

fn create_multi_module_project(dir: &Path) {
    write_file(&dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &dir.join("lakefile.toml"),
        "name = \"delta_demo\"\ndefaultTargets = [\"DeltaDemo\"]\n\n[[lean_lib]]\nname = \"DeltaDemo\"\n",
    );
    write_file(
        &dir.join("DeltaDemo/Base.lean"),
        "namespace DeltaDemo.Base\n\
         def baseVal (n : Nat) : Nat := n + 1\n\
         theorem base_pos (n : Nat) : baseVal n > 0 := by simp [baseVal]\n\
         theorem base_add (a b : Nat) : baseVal (a + b) = a + baseVal b := by simp [baseVal, Nat.add_assoc]\n\
         end DeltaDemo.Base\n",
    );
    for (idx, name) in ["ModA", "ModB", "ModC", "ModD", "ModE"].iter().enumerate() {
        let k = idx + 2;
        let mut src = format!(
            "import DeltaDemo.Base\nnamespace DeltaDemo.{name}\n\
             def fn_{name} (n : Nat) : Nat := DeltaDemo.Base.baseVal n + {k}\n"
        );
        for t in 0..8 {
            src.push_str(&format!(
                "theorem thm_{name}_{t} (n : Nat) : fn_{name} n + {t} = DeltaDemo.Base.baseVal n + {sum} := by simp [fn_{name}, Nat.add_assoc]\n",
                sum = k + t
            ));
        }
        src.push_str(&format!("end DeltaDemo.{name}\n"));
        write_file(&dir.join(format!("DeltaDemo/{name}.lean")), &src);
    }
    write_file(
        &dir.join("DeltaDemo/Leaf.lean"),
        "import DeltaDemo.ModA\n\
         namespace DeltaDemo.Leaf\n\
         def leafVal (n : Nat) : Nat := DeltaDemo.ModA.fn_ModA n + 10\n\
         theorem leaf_eq (n : Nat) : leafVal n = n + 13 := by simp [leafVal, DeltaDemo.ModA.fn_ModA, DeltaDemo.Base.baseVal, Nat.add_assoc]\n\
         end DeltaDemo.Leaf\n",
    );
    write_file(
        &dir.join("DeltaDemo.lean"),
        "import DeltaDemo.Base\n\
         import DeltaDemo.ModA\n\
         import DeltaDemo.ModB\n\
         import DeltaDemo.ModC\n\
         import DeltaDemo.ModD\n\
         import DeltaDemo.ModE\n\
         import DeltaDemo.Leaf\n",
    );
}

#[test]
fn delta_tlpack_1file_edit_exports_only_affected_cone_and_roundtrips() {
    let tmp = TempDir::new("delta_roundtrip");
    let proj = tmp.path.join("proj");
    let src_cache = tmp.path.join("src_cache");
    let dst_cache = tmp.path.join("dst_cache");
    let dst_cache_dm = tmp.path.join("dst_cache_dm");
    let clean_proj = tmp.path.join("clean_proj");
    fs::create_dir_all(&proj).unwrap();

    create_multi_module_project(&proj);
    let base_sha = git_init_and_commit(&proj, "baseline");

    // 1. Cold build baseline and export full base.tlpack.
    let build1 = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "build",
            "--audit",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(build1["status"], "built", "baseline build: {build1}");

    let base_pack = tmp.path.join("base.tlpack");
    let base_exp = run_turbo_json(
        Some(&src_cache),
        &["--json", "export", "-o", base_pack.to_str().unwrap()],
        &[],
    );
    let full_blobs = base_exp["exported_blobs"].as_u64().unwrap();
    let full_archive_bytes = base_exp["archive_bytes"].as_u64().unwrap();
    let base_att_digest = base_exp["attestation_digest"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(full_blobs >= 16, "expected >=16 base blobs, got {full_blobs}");
    assert_eq!(base_att_digest.len(), 64);

    // Also synthesize a DeltaManifest JSON matching the base pack to verify `--delta-from <manifest.json>`.
    let (_, base_manifest_json, _) = read_tlpack_header(&base_pack);
    let base_dm = serde_json::json!({
        "action_keys": base_manifest_json["actions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a["action_key"].as_str().unwrap())
            .collect::<Vec<_>>(),
        "blob_hashes": base_manifest_json["blobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["blob_hash"].as_str().unwrap())
            .collect::<Vec<_>>(),
    });
    let base_manifest_path = tmp.path.join("base_manifest.json");
    fs::write(
        &base_manifest_path,
        serde_json::to_vec_pretty(&base_dm).unwrap(),
    )
    .unwrap();

    // 2. Edit ONLY 1 file (`DeltaDemo/Leaf.lean`) with a public definition change.
    write_file(
        &proj.join("DeltaDemo/Leaf.lean"),
        "import DeltaDemo.ModA\n\
         namespace DeltaDemo.Leaf\n\
         def leafVal (n : Nat) : Nat := DeltaDemo.ModA.fn_ModA n + 42\n\
         theorem leaf_eq (n : Nat) : leafVal n = n + 45 := by simp [leafVal, DeltaDemo.ModA.fn_ModA, DeltaDemo.Base.baseVal, Nat.add_assoc]\n\
         end DeltaDemo.Leaf\n",
    );

    // Check `impact --changed-from <base_sha>` reports ONLY the affected cone.
    let imp = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let affected: Vec<&str> = imp["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        affected,
        vec!["DeltaDemo", "DeltaDemo.Leaf"],
        "unexpected affected_modules: {imp}"
    );
    let cone_arg = imp["cone_arg"].as_str().unwrap().to_string();
    assert_eq!(cone_arg, "DeltaDemo,DeltaDemo.Leaf");

    // 3. Rebuild edited project.
    let build2 = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "build",
            "--audit",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(build2["status"], "built", "incremental build: {build2}");

    // 4. Export diff-scoped delta pack using `--cone <cone_arg> --delta-from base.tlpack`.
    let delta_pack = tmp.path.join("delta.tlpack");
    let delta_exp = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_pack.to_str().unwrap(),
            "--cone",
            &cone_arg,
            "--project-dir",
            proj.to_str().unwrap(),
            "--delta-from",
            base_pack.to_str().unwrap(),
        ],
        &[],
    );
    let delta_blobs = delta_exp["exported_blobs"].as_u64().unwrap();
    let delta_archive_bytes = delta_exp["archive_bytes"].as_u64().unwrap();
    assert!(
        delta_blobs > 0 && delta_blobs < full_blobs / 2,
        "expected delta blobs ({delta_blobs}) << full blobs ({full_blobs})"
    );
    assert!(
        delta_archive_bytes < full_archive_bytes / 2,
        "expected delta archive ({delta_archive_bytes} B) << full archive ({full_archive_bytes} B)"
    );
    assert_eq!(
        delta_exp["base_attestation"]["base_attestation_digest"].as_str(),
        Some(base_att_digest.as_str())
    );
    assert_eq!(
        delta_exp["base_attestation"]["base_trust_domain"].as_str(),
        Some("trusted")
    );

    // 5. Import base + delta into a clean store and verify clean checkout builds with 0 compiles!
    let _imp_base = run_turbo_json(
        Some(&dst_cache),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let imp_delta = run_turbo_json(
        Some(&dst_cache),
        &[
            "--json",
            "import",
            delta_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(imp_delta["imported_actions"].as_u64().unwrap() >= 1);

    // Copy edited sources (without .lake/build) to a clean checkout and build from dst_cache.
    create_multi_module_project(&clean_proj);
    write_file(
        &clean_proj.join("DeltaDemo/Leaf.lean"),
        "import DeltaDemo.ModA\n\
         namespace DeltaDemo.Leaf\n\
         def leafVal (n : Nat) : Nat := DeltaDemo.ModA.fn_ModA n + 42\n\
         theorem leaf_eq (n : Nat) : leafVal n = n + 45 := by simp [leafVal, DeltaDemo.ModA.fn_ModA, DeltaDemo.Base.baseVal, Nat.add_assoc]\n\
         end DeltaDemo.Leaf\n",
    );
    let clean_build = run_turbo_json(
        Some(&dst_cache),
        &[
            "--json",
            "build",
            "--audit",
            "--project-dir",
            clean_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        clean_build["modules_compiled"].as_u64(),
        Some(0),
        "clean checkout after base+delta import should compile 0 modules: {clean_build}"
    );

    // 6. Also verify `--delta-from base_manifest.json` round-trip onto a store seeded with base.tlpack.
    let delta_from_dm_pack = tmp.path.join("delta_from_dm.tlpack");
    let _delta_dm_exp = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_from_dm_pack.to_str().unwrap(),
            "--cone",
            &cone_arg,
            "--project-dir",
            proj.to_str().unwrap(),
            "--delta-from",
            base_manifest_path.to_str().unwrap(),
        ],
        &[],
    );
    let _ = run_turbo_json(
        Some(&dst_cache_dm),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let imp_delta_dm = run_turbo_json(
        Some(&dst_cache_dm),
        &[
            "--json",
            "import",
            delta_from_dm_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(imp_delta_dm["imported_actions"].as_u64().unwrap() >= 1);
}

#[test]
fn delta_tlpack_base_attestation_fails_closed() {
    let tmp = TempDir::new("delta_security");
    let proj = tmp.path.join("proj");
    let src_cache = tmp.path.join("src_cache");
    fs::create_dir_all(&proj).unwrap();

    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"sec_demo\"\ndefaultTargets = [\"SecDemo\"]\n\n[[lean_lib]]\nname = \"SecDemo\"\n",
    );
    write_file(
        &proj.join("SecDemo/A.lean"),
        "def secA : Nat := 1\ntheorem secA_eq : secA = 1 := rfl\n",
    );
    write_file(
        &proj.join("SecDemo.lean"),
        "import SecDemo.A\ndef secTop : Nat := secA + 1\n",
    );

    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );

    // Deterministic test Ed25519 keypair.
    let sk_bytes = [0x42u8; 32];
    let sk = SigningKey::from_bytes(&sk_bytes);
    let sk_hex: String = sk_bytes.iter().map(|b| format!("{b:02x}")).collect();
    let pk_hex: String = sk
        .verifying_key()
        .as_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();

    let base_pack = tmp.path.join("base_signed.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            base_pack.to_str().unwrap(),
            "--signing-key",
            &sk_hex,
        ],
        &[],
    );

    // Edit SecDemo.lean and rebuild to produce delta artifacts.
    write_file(
        &proj.join("SecDemo.lean"),
        "import SecDemo.A\ndef secTop : Nat := secA + 99\n",
    );
    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );

    let delta_signed = tmp.path.join("delta_signed.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_signed.to_str().unwrap(),
            "--delta-from",
            base_pack.to_str().unwrap(),
            "--signing-key",
            &sk_hex,
        ],
        &[],
    );
    let delta_unsigned = tmp.path.join("delta_unsigned.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_unsigned.to_str().unwrap(),
            "--delta-from",
            base_pack.to_str().unwrap(),
        ],
        &[],
    );

    // (a) Missing base pack in clean store MUST fail closed on base_attestation_digest.
    let cache_missing = tmp.path.join("cache_missing");
    let missing_out = run_turbo(
        Some(&cache_missing),
        &[
            "import",
            delta_signed.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    assert!(
        !missing_out.status.success(),
        "importing delta without base must fail closed"
    );
    let missing_err = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_err.contains("base_attestation_digest"),
        "expected base_attestation_digest error, got: {missing_err}"
    );

    // (b) Tampered base pack (mutated created_at -> different attestation digest) MUST fail closed.
    let tampered_base = tmp.path.join("base_tampered.tlpack");
    {
        let (magic, mut m, payload) = read_tlpack_header(&base_pack);
        m["created_at"] = serde_json::json!(m["created_at"].as_i64().unwrap() + 12345);
        m.as_object_mut().unwrap().remove("ed25519_pubkey");
        m.as_object_mut().unwrap().remove("ed25519_signature");
        write_tlpack(&tampered_base, &magic, &m, &payload);
    }
    let cache_tampered = tmp.path.join("cache_tampered");
    let _ = run_turbo_json(
        Some(&cache_tampered),
        &[
            "--json",
            "import",
            tampered_base.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let tampered_delta_out = run_turbo(
        Some(&cache_tampered),
        &[
            "import",
            delta_unsigned.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        !tampered_delta_out.status.success(),
        "importing delta onto tampered base must fail closed"
    );
    let tampered_err = String::from_utf8_lossy(&tampered_delta_out.stderr);
    assert!(
        tampered_err.contains("base_attestation_digest"),
        "expected base_attestation_digest mismatch, got: {tampered_err}"
    );

    // (c) Mutating base_attestation inside a signed delta pack breaks Ed25519 verification!
    let mutated_signed_delta = tmp.path.join("delta_mutated_att.tlpack");
    {
        let (magic, mut m, payload) = read_tlpack_header(&delta_signed);
        let old_dig = m["base_attestation"]["base_attestation_digest"]
            .as_str()
            .unwrap()
            .to_string();
        let flipped = if old_dig.starts_with('0') {
            format!("1{}", &old_dig[1..])
        } else {
            format!("0{}", &old_dig[1..])
        };
        m["base_attestation"]["base_attestation_digest"] = Value::String(flipped);
        write_tlpack(&mutated_signed_delta, &magic, &m, &payload);
    }
    let cache_good = tmp.path.join("cache_good");
    let _ = run_turbo_json(
        Some(&cache_good),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    let sig_fail = run_turbo(
        Some(&cache_good),
        &[
            "import",
            mutated_signed_delta.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    assert!(
        !sig_fail.status.success(),
        "tampering base_attestation in signed delta must fail Ed25519 verification"
    );

    // Importing the genuine signed delta onto cache_good succeeds!
    let ok_signed = run_turbo_json(
        Some(&cache_good),
        &[
            "--json",
            "import",
            delta_signed.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    assert!(ok_signed["imported_actions"].as_u64().unwrap() >= 1);

    // (d) Untrusted base pack MUST NOT be promoted to trusted via delta import!
    let cache_untrusted_base = tmp.path.join("cache_untrusted_base");
    let _ = run_turbo_json(
        Some(&cache_untrusted_base),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--trust-domain",
            "untrusted",
        ],
        &[],
    );
    let promo_fail = run_turbo(
        Some(&cache_untrusted_base),
        &[
            "import",
            delta_signed.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    assert!(
        !promo_fail.status.success(),
        "importing trusted delta onto untrusted base must fail closed"
    );
    let promo_err = String::from_utf8_lossy(&promo_fail.stderr);
    assert!(
        promo_err.contains("untrusted"),
        "expected untrusted base promotion error, got: {promo_err}"
    );

    // (e) Unsigned/untrusted delta pack cannot be imported as trusted without attestation!
    let cache_untrusted_delta = tmp.path.join("cache_untrusted_delta");
    let _ = run_turbo_json(
        Some(&cache_untrusted_delta),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--trusted-pubkey",
            &pk_hex,
        ],
        &[],
    );
    let unsigned_as_trusted = run_turbo(
        Some(&cache_untrusted_delta),
        &[
            "import",
            delta_unsigned.to_str().unwrap(),
            "--trust-domain",
            "trusted",
        ],
        &[],
    );
    assert!(
        !unsigned_as_trusted.status.success(),
        "unsigned delta pack must fail closed when imported as trusted without attestation"
    );

    // And a delta pack declaring `base_trust_domain: "untrusted"` cannot be imported as trusted
    // even with `--allow-unattested-trusted`!
    let untrusted_decl_delta = tmp.path.join("delta_untrusted_base_decl.tlpack");
    {
        let (magic, mut m, payload) = read_tlpack_header(&delta_unsigned);
        m["base_attestation"]["base_trust_domain"] = Value::String("untrusted".to_string());
        write_tlpack(&untrusted_decl_delta, &magic, &m, &payload);
    }
    let untrusted_decl_fail = run_turbo(
        Some(&cache_untrusted_delta),
        &[
            "import",
            untrusted_decl_delta.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        !untrusted_decl_fail.status.success(),
        "delta pack with base_trust_domain=untrusted must never import as trusted"
    );
}

#[test]
fn impact_changed_from_and_hydrate_traces_make_lake_up_to_date() {
    let tmp = TempDir::new("impact_hydrate");
    let proj = tmp.path.join("proj");
    let cache = tmp.path.join("cache");
    fs::create_dir_all(&proj).unwrap();

    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"imp_demo\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"imp_demo\"\ndefaultTargets = [\"ImpDemo\", \"imp_exe\"]\n\n[[lean_lib]]\nname = \"ImpDemo\"\nglobs = [\"ImpDemo\", \"ImpDemo.+\"]\n\n[[lean_exe]]\nname = \"imp_exe\"\nroot = \"Main\"\n",
    );
    write_file(
        &proj.join("ImpDemo/Base.lean"),
        "namespace ImpDemo.Base\n\
         def baseN : Nat := 10\n\
         theorem base_thm : baseN = 10 := by rfl\n\
         end ImpDemo.Base\n",
    );
    write_file(
        &proj.join("ImpDemo/Mid.lean"),
        "import ImpDemo.Base\n\
         namespace ImpDemo.Mid\n\
         def midN : Nat := ImpDemo.Base.baseN + 5\n\
         end ImpDemo.Mid\n",
    );
    write_file(
        &proj.join("ImpDemo/Top.lean"),
        "import ImpDemo.Mid\n\
         namespace ImpDemo.Top\n\
         def topN : Nat := ImpDemo.Mid.midN + 1\n\
         end ImpDemo.Top\n",
    );
    write_file(
        &proj.join("ImpDemo/Side.lean"),
        "namespace ImpDemo.Side\n\
         def sideN : Nat := 7\n\
         end ImpDemo.Side\n",
    );
    write_file(
        &proj.join("ImpDemo.lean"),
        "import ImpDemo.Top\nimport ImpDemo.Side\n",
    );
    write_file(
        &proj.join("Main.lean"),
        "import ImpDemo\ndef main : IO Unit := IO.println ImpDemo.Top.topN\n",
    );

    let base_sha = git_init_and_commit(&proj, "initial");

    // 1. Build with turbo-lean so .lake/build & CAS are populated.
    let built = run_turbo_json(
        Some(&cache),
        &[
            "--json",
            "build",
            "--audit",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(built["status"], "built", "initial build: {built}");

    // 2. Delete all Lake `.trace`, `.hash`, and `.turbo_verified_sources.json` files to simulate
    //    portable `.olean`/`.ilean`/`.c` artifacts restored without Lake trace sidecars.
    let build_dir = proj.join(".lake/build");
    let _ = fs::remove_file(build_dir.join(".turbo_verified_sources.json"));
    fn purge_traces(dir: &Path) {
        if let Ok(rd) = fs::read_dir(dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.is_dir() {
                    purge_traces(&p);
                } else if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                    if name.ends_with(".trace") || name.ends_with(".hash") {
                        let _ = fs::remove_file(&p);
                    }
                }
            }
        }
    }
    purge_traces(&build_dir);

    // Before `hydrate-traces`, `lake build --no-build ImpDemo` MUST fail because `.trace` files are absent.
    let lake_before = Command::new("lake")
        .current_dir(&proj)
        .args(["build", "--no-build", "ImpDemo"])
        .env("LEAN_NUM_THREADS", "2")
        .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
        .output()
        .expect("spawn lake build --no-build ImpDemo");
    assert!(
        !lake_before.status.success(),
        "lake build --no-build ImpDemo should fail when .trace files are missing"
    );

    // Run `turbo-lean hydrate-traces` pointing at our cache dir via TURBO_LEAN_HOME.
    let hydrated = run_turbo_json(
        None,
        &[
            "--json",
            "hydrate-traces",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_HOME", cache.to_str().unwrap())],
    );
    assert_eq!(hydrated["status"], "hydrated", "hydrate output: {hydrated}");
    assert!(
        hydrated["lake_traces_hydrated"].as_u64().unwrap() >= 5,
        "expected >=5 Lake .trace files restored: {hydrated}"
    );
    assert!(
        hydrated["entries_written"].as_u64().unwrap() >= 5,
        "expected >=5 verified manifest entries written: {hydrated}"
    );

    // After `hydrate-traces`, `lake build --no-build ImpDemo` MUST exit 0 (treats hydrated modules as up-to-date)!
    let lake_after = Command::new("lake")
        .current_dir(&proj)
        .args(["build", "--no-build", "ImpDemo"])
        .env("LEAN_NUM_THREADS", "2")
        .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
        .output()
        .expect("spawn lake build --no-build ImpDemo");
    assert!(
        lake_after.status.success(),
        "lake build --no-build ImpDemo failed after hydrate-traces:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_after.stdout),
        String::from_utf8_lossy(&lake_after.stderr)
    );

    // 3. Multi-file `impact --changed-from <base_sha>` checks:
    // (a) Proof-body-only edit to Base.lean -> only ImpDemo.Base is affected (dependents pruned).
    write_file(
        &proj.join("ImpDemo/Base.lean"),
        "namespace ImpDemo.Base\n\
         def baseN : Nat := 10\n\
         theorem base_thm : baseN = 10 := by simp [baseN]\n\
         end ImpDemo.Base\n",
    );
    let imp_proof = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let affected_proof: Vec<&str> = imp_proof["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        affected_proof,
        vec!["ImpDemo.Base"],
        "proof-body-only edit should prune dependents: {imp_proof}"
    );

    // (b) Public edit to Mid.lean + Side.lean -> union is {ImpDemo, ImpDemo.Base, ImpDemo.Mid, ImpDemo.Side, ImpDemo.Top}
    //     Wait: revert Base.lean first so we prove Base is NOT included when only Mid & Side change!
    git_cmd(&proj, &["checkout", "--", "ImpDemo/Base.lean"]);
    write_file(
        &proj.join("ImpDemo/Mid.lean"),
        "import ImpDemo.Base\n\
         namespace ImpDemo.Mid\n\
         def midN : Nat := ImpDemo.Base.baseN + 9\n\
         end ImpDemo.Mid\n",
    );
    write_file(
        &proj.join("ImpDemo/Side.lean"),
        "namespace ImpDemo.Side\n\
         def sideN : Nat := 11\n\
         end ImpDemo.Side\n",
    );
    let imp_union = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let affected_union: Vec<&str> = imp_union["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        affected_union,
        vec![
            "ImpDemo",
            "ImpDemo.Mid",
            "ImpDemo.Side",
            "ImpDemo.Top",
            "Main"
        ],
        "exact union across Mid+Side edits should exclude unaffected Base: {imp_union}"
    );

    // (c) Editing `lakefile.toml` invalidates the entire project.
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"imp_demo\"\ndefaultTargets = [\"ImpDemo\", \"imp_exe\"]\n\n# comment edit\n[[lean_lib]]\nname = \"ImpDemo\"\nglobs = [\"ImpDemo\", \"ImpDemo.+\"]\n\n[[lean_exe]]\nname = \"imp_exe\"\nroot = \"Main\"\n",
    );
    let imp_lake = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(imp_lake["full_project_invalidated"], true, "{imp_lake}");
    let affected_lake: Vec<&str> = imp_lake["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        affected_lake,
        vec![
            "ImpDemo",
            "ImpDemo.Base",
            "ImpDemo.Mid",
            "ImpDemo.Side",
            "ImpDemo.Top",
            "Main"
        ],
        "lakefile edit must invalidate all modules: {imp_lake}"
    );
}

#[test]
fn hydrate_traces_rejects_tampered_c_and_stale_manifest_and_honors_cache_dir_deferred_spool() {
    let tmp = TempDir::new("hydrate_hardening");
    let proj = tmp.path.join("proj");
    let src_cache = tmp.path.join("src_cache");
    let cold_cache = tmp.path.join("cold_cache");
    fs::create_dir_all(&proj).unwrap();

    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"hyd_sec\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"hyd_sec\"\ndefaultTargets = [\"HydSec\", \"hyd_exe\"]\n\n[[lean_lib]]\nname = \"HydSec\"\nglobs = [\"HydSec\", \"HydSec.+\"]\n\n[[lean_exe]]\nname = \"hyd_exe\"\nroot = \"Main\"\n",
    );
    write_file(
        &proj.join("HydSec/Base.lean"),
        "namespace HydSec.Base\ndef val : Nat := 7\nend HydSec.Base\n",
    );
    write_file(
        &proj.join("HydSec.lean"),
        "import HydSec.Base\ndef topVal : Nat := HydSec.Base.val + 1\n",
    );
    write_file(
        &proj.join("Main.lean"),
        "import HydSec\ndef main : IO Unit := IO.println topVal\n",
    );

    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );

    // (a1) Tamper with on-disk `.c` for HydSec.Base and remove its `.trace`;
    //      `hydrate-traces` MUST refuse to synthesize `Base.trace` for a tampered `.c` file!
    let base_c = proj.join(".lake/build/ir/HydSec/Base.c");
    let orig_c = fs::read(&base_c).expect("read original Base.c");
    let base_trace = proj.join(".lake/build/lib/lean/HydSec/Base.trace");
    fs::remove_file(&base_trace).unwrap();
    let _ = fs::remove_file(proj.join(".lake/build/.turbo_verified_sources.json"));
    fs::write(&base_c, b"/* tampered C payload */\n").unwrap();

    let hyd_tampered = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "hydrate-traces",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !base_trace.exists(),
        "hydrate-traces must NOT bless tampered .c file: {hyd_tampered}"
    );

    // Restore original `.c`, export `base.tlpack`, and import it into a cold `--cache-dir`
    // (which writes a deferred spool record before SQLite `state.db` exists).
    fs::write(&base_c, &orig_c).unwrap();
    let base_pack = tmp.path.join("hyd_base.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "export", "-o", base_pack.to_str().unwrap()],
        &[],
    );
    let _ = run_turbo_json(
        Some(&cold_cache),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );

    // Purge all `.trace` and `.hash` files and run `turbo-lean --cache-dir <cold_cache> hydrate-traces`
    // (explicitly pointing `TURBO_LEAN_HOME` at an empty dir so ONLY `--cache-dir` + deferred replay works!).
    let empty_home = tmp.path.join("empty_home");
    fs::create_dir_all(&empty_home).unwrap();
    for rel in [
        ".lake/build/lib/lean/HydSec/Base.trace",
        ".lake/build/lib/lean/HydSec/Base.olean.hash",
        ".lake/build/lib/lean/HydSec.trace",
        ".lake/build/lib/lean/HydSec.olean.hash",
        ".lake/build/lib/lean/Main.trace",
        ".lake/build/lib/lean/Main.olean.hash",
        ".lake/build/.turbo_verified_sources.json",
    ] {
        let _ = fs::remove_file(proj.join(rel));
    }
    let hyd_cold = run_turbo_json(
        Some(&cold_cache),
        &[
            "--json",
            "hydrate-traces",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_HOME", empty_home.to_str().unwrap())],
    );
    assert!(
        hyd_cold["lake_traces_hydrated"].as_u64().unwrap() >= 3,
        "expected >=3 traces restored via --cache-dir + deferred pack replay: {hyd_cold}"
    );
    assert!(base_trace.is_file(), "Base.trace should be restored");

    // (a2) Stale `import_olean_digests` in `.turbo_verified_sources.json` (on a non-`.c` lib)
    //      MUST be rejected when CAS is empty!
    let proj_lib = tmp.path.join("proj_lib");
    let lib_cache = tmp.path.join("lib_cache");
    let empty_cache = tmp.path.join("empty_cache");
    fs::create_dir_all(&proj_lib).unwrap();
    fs::create_dir_all(&empty_cache).unwrap();
    write_file(&proj_lib.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj_lib.join("lakefile.toml"),
        "name = \"lib_sec\"\ndefaultTargets = [\"LibSec\"]\n\n[[lean_lib]]\nname = \"LibSec\"\nglobs = [\"LibSec\", \"LibSec.+\"]\n",
    );
    write_file(&proj_lib.join("LibSec/Base.lean"), "def libBase : Nat := 1\n");
    write_file(
        &proj_lib.join("LibSec.lean"),
        "import LibSec.Base\ndef libTop : Nat := libBase + 2\n",
    );
    let _ = run_turbo_json(
        Some(&lib_cache),
        &[
            "--json",
            "build",
            "--audit",
            "--project-dir",
            proj_lib.to_str().unwrap(),
        ],
        &[],
    );
    // Corrupt `import_olean_digests` for `LibSec.lean` in `.turbo_verified_sources.json`,
    // remove `LibSec.trace`, and run `hydrate-traces` with an empty cache.
    let man_path = proj_lib.join(".lake/build/.turbo_verified_sources.json");
    let mut man: Value = serde_json::from_slice(&fs::read(&man_path).unwrap()).unwrap();
    man["modules"]["LibSec.lean"]["import_olean_digests"]["LibSec.Base"] =
        Value::String("00".repeat(32));
    fs::write(&man_path, serde_json::to_vec(&man).unwrap()).unwrap();
    let lib_top_trace = proj_lib.join(".lake/build/lib/lean/LibSec.trace");
    fs::remove_file(&lib_top_trace).unwrap();

    let hyd_stale = run_turbo_json(
        Some(&empty_cache),
        &[
            "--json",
            "hydrate-traces",
            "--project-dir",
            proj_lib.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_HOME", empty_home.to_str().unwrap())],
    );
    assert!(
        !lib_top_trace.exists(),
        "stale import_olean_digests must NOT synthesize LibSec.trace: {hyd_stale}"
    );
}

#[test]
fn delta_tlpack_untrusted_pr_flow_and_gc_invalidation() {
    let tmp = TempDir::new("untrusted_and_gc");
    let proj = tmp.path.join("proj");
    let src_cache = tmp.path.join("src_cache");
    fs::create_dir_all(&proj).unwrap();

    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"unt_demo\"\ndefaultTargets = [\"UntDemo\"]\n\n[[lean_lib]]\nname = \"UntDemo\"\n",
    );
    write_file(&proj.join("UntDemo/A.lean"), "def untA : Nat := 1\n");
    write_file(
        &proj.join("UntDemo.lean"),
        "import UntDemo.A\ndef untTop : Nat := untA + 1\n",
    );

    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    let base_pack = tmp.path.join("base.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "export", "-o", base_pack.to_str().unwrap()],
        &[],
    );

    write_file(
        &proj.join("UntDemo.lean"),
        "import UntDemo.A\ndef untTop : Nat := untA + 55\n",
    );
    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    let delta_pack = tmp.path.join("delta.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_pack.to_str().unwrap(),
            "--delta-from",
            base_pack.to_str().unwrap(),
        ],
        &[],
    );

    // (b) PR untrusted flow: importing trusted-origin base.tlpack as `--trust-domain untrusted`
    //     followed by delta.tlpack as `--trust-domain untrusted` MUST succeed (staying untrusted),
    //     while attempting to import delta.tlpack as `--trust-domain trusted` MUST still fail closed!
    let cache_untrusted = tmp.path.join("cache_untrusted");
    let _ = run_turbo_json(
        Some(&cache_untrusted),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--trust-domain",
            "untrusted",
        ],
        &[],
    );
    let imp_unt_delta = run_turbo_json(
        Some(&cache_untrusted),
        &[
            "--json",
            "import",
            delta_pack.to_str().unwrap(),
            "--trust-domain",
            "untrusted",
        ],
        &[],
    );
    assert!(imp_unt_delta["imported_actions"].as_u64().unwrap() >= 1);

    let promo_attempt = run_turbo(
        Some(&cache_untrusted),
        &[
            "import",
            delta_pack.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        !promo_attempt.status.success(),
        "untrusted base must NEVER be promoted to trusted via delta import"
    );

    // (e) GC eviction MUST invalidate `imported_pack_attestations.json` so a subsequent delta
    //     import against the evicted base pack fails closed!
    let cache_gc = tmp.path.join("cache_gc");
    let _ = run_turbo_json(
        Some(&cache_gc),
        &[
            "--json",
            "import",
            base_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let gc_res = run_turbo_json(
        Some(&cache_gc),
        &[
            "--json",
            "gc",
            "--max-reclaimable-bytes",
            "0",
            "--prune-worktrees-older-than-secs=-1",
        ],
        &[],
    );
    assert!(
        gc_res["evicted_actions"].as_u64().unwrap() >= 1,
        "expected GC to evict base actions: {gc_res}"
    );
    let delta_after_gc = run_turbo(
        Some(&cache_gc),
        &[
            "import",
            delta_pack.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        !delta_after_gc.status.success(),
        "importing delta after GC evicted base pack must fail closed"
    );
}

#[test]
fn impact_changed_from_subdir_untracked_deleted_root_config_and_rev_conflict() {
    let tmp = TempDir::new("impact_subdir");
    let repo = tmp.path.join("repo");
    let proj = repo.join("sub").join("proj");
    fs::create_dir_all(&proj).unwrap();

    write_file(
        &repo.join("turbo-lean.toml"),
        "[project]\nexclude = [\"Ignored/**\"]\n",
    );
    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"sub_demo\"\ndefaultTargets = [\"SubDemo\"]\n\n[[lean_lib]]\nname = \"SubDemo\"\nglobs = [\"SubDemo\", \"SubDemo.+\"]\n",
    );
    write_file(&proj.join("SubDemo/Base.lean"), "def subBase : Nat := 1\n");
    write_file(&proj.join("SubDemo/Extra.lean"), "def subExtra : Nat := 2\n");
    write_file(
        &proj.join("SubDemo.lean"),
        "import SubDemo.Base\ndef subTop : Nat := subBase + 1\n",
    );

    let base_sha = git_init_and_commit(&repo, "subdir baseline");

    // Combining `--rev` and `--changed-from` MUST fail closed.
    let conflict = run_turbo(
        None,
        &[
            "--json",
            "impact",
            "--rev",
            &base_sha,
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !conflict.status.success(),
        "combining --rev and --changed-from must fail closed"
    );

    // Excluded untracked `.lean` file (from repo-root `turbo-lean.toml` `[project] exclude`)
    // MUST be ignored by `impact --changed-from`.
    write_file(&proj.join("Ignored/Skip.lean"), "def ignoredFn : Nat := 0\n");
    let imp_ignored = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        imp_ignored["affected_modules"]
            .as_array()
            .unwrap()
            .is_empty(),
        "excluded untracked file should produce no affected modules: {imp_ignored}"
    );
    fs::remove_dir_all(proj.join("Ignored")).unwrap();

    // Untracked `.lean` inside a subdirectory `--project-dir` MUST be detected (`--full-name`).
    write_file(&proj.join("SubDemo/NewMod.lean"), "def newMod : Nat := 9\n");
    let imp_untracked = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let mods_untracked: Vec<&str> = imp_untracked["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        mods_untracked.contains(&"SubDemo.NewMod"),
        "subdir untracked .lean must be detected: {imp_untracked}"
    );
    fs::remove_file(proj.join("SubDemo/NewMod.lean")).unwrap();

    // Deleting a globbed module MUST set `full_project_invalidated = true` and include `SubDemo.Extra`.
    fs::remove_file(proj.join("SubDemo/Extra.lean")).unwrap();
    let imp_deleted = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(imp_deleted["full_project_invalidated"], true, "{imp_deleted}");
    let mods_deleted: Vec<&str> = imp_deleted["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        mods_deleted.contains(&"SubDemo.Extra"),
        "deleted module must appear in affected_modules: {imp_deleted}"
    );
    git_cmd(&repo, &["checkout", "--", "sub/proj/SubDemo/Extra.lean"]);

    // Editing repo-root `turbo-lean.toml` above subdirectory `--project-dir` MUST trigger full invalidation.
    write_file(
        &repo.join("turbo-lean.toml"),
        "[project]\nexclude = [\"Ignored/**\"]\n# root config edit\n",
    );
    let imp_root_cfg = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(imp_root_cfg["full_project_invalidated"], true, "{imp_root_cfg}");
    let lake_inps: Vec<&str> = imp_root_cfg["changed_lake_inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        lake_inps.contains(&"turbo-lean.toml"),
        "repo-root turbo-lean.toml edit must be recorded in changed_lake_inputs: {imp_root_cfg}"
    );
}

#[test]
fn impact_changed_from_exclude_order_ancestor_prefix_and_sibling_path_dep() {
    let tmp = TempDir::new("impact_v3_edges");
    let repo = tmp.path.join("repo");
    let dep = repo.join("sub").join("dep");
    let proj = repo.join("sub").join("proj");
    fs::create_dir_all(&dep).unwrap();
    fs::create_dir_all(&proj).unwrap();

    // Repo-root `turbo-lean.toml` configures BOTH a project-relative exclude (`Ignored/**`)
    // and a repo-root-prefixed exclude (`sub/proj/RepoIgnored/**`).
    write_file(
        &repo.join("turbo-lean.toml"),
        "[project]\nexclude = [\"Ignored/**\", \"sub/proj/RepoIgnored/**\"]\n",
    );

    // Sibling local path dependency `sub/dep` outside `sub/proj`.
    write_file(&dep.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &dep.join("lakefile.toml"),
        "name = \"sibdep\"\ndefaultTargets = [\"SibDep\"]\n\n[[lean_lib]]\nname = \"SibDep\"\n",
    );
    write_file(&dep.join("SibDep.lean"), "def sibVal : Nat := 3\n");

    // Subdirectory project `sub/proj` requiring `../dep`.
    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [\n  {\"type\": \"path\",\n   \"scope\": \"\",\n   \"name\": \"sibdep\",\n   \"manifestFile\": \"lake-manifest.json\",\n   \"inherited\": false,\n   \"dir\": \"../dep\",\n   \"configFile\": \"lakefile.toml\"}\n ],\n \"name\": \"edge_proj\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"edge_proj\"\ndefaultTargets = [\"EdgeProj\"]\n\n[[require]]\nname = \"sibdep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"EdgeProj\"\nglobs = [\"EdgeProj\", \"EdgeProj.+\"]\n\n[[lean_lib]]\nname = \"Ignored\"\nglobs = [\"Ignored.+\"]\n",
    );
    write_file(&proj.join("EdgeProj/Base.lean"), "def edgeBase : Nat := 1\n");
    write_file(
        &proj.join("Ignored/Imported.lean"),
        "def importedFromExcluded : Nat := 42\n",
    );
    write_file(
        &proj.join("EdgeProj.lean"),
        "import EdgeProj.Base\nimport Ignored.Imported\nimport SibDep\ndef edgeTop : Nat := edgeBase + importedFromExcluded + sibVal\n",
    );

    let base_sha = git_init_and_commit(&repo, "v3 edge baseline");

    // (a) Editing a `.lean` file under `[project] exclude` that IS imported by `EdgeProj`
    //     MUST NOT be skipped!
    write_file(
        &proj.join("Ignored/Imported.lean"),
        "def importedFromExcluded : Nat := 99\n",
    );
    let imp_excl_imp = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let mods_excl_imp: Vec<&str> = imp_excl_imp["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        mods_excl_imp.contains(&"EdgeProj"),
        "imported .lean file under [project] exclude must NOT be skipped: {imp_excl_imp}"
    );
    git_cmd(&repo, &["checkout", "--", "sub/proj/Ignored/Imported.lean"]);

    // (b) Adding a non-`.lean` file under `[project] exclude` (e.g. `include_str` asset)
    //     MUST fail closed with `full_project_invalidated = true`!
    write_file(&proj.join("Ignored/msg.txt"), "hello world\n");
    let imp_non_lean = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_non_lean["full_project_invalidated"], true,
        "non-.lean file under [project] exclude must trigger full invalidation: {imp_non_lean}"
    );
    let inps_non_lean: Vec<&str> = imp_non_lean["changed_lake_inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        inps_non_lean.contains(&"Ignored/msg.txt"),
        "expected Ignored/msg.txt in changed_lake_inputs: {imp_non_lean}"
    );
    fs::remove_file(proj.join("Ignored/msg.txt")).unwrap();

    // (c) Ancestor `repo/turbo-lean.toml` exclude with subdir prefix (`sub/proj/RepoIgnored/**`)
    //     MUST skip untracked `sub/proj/RepoIgnored/Skip.lean` (not in DAG or buildable target).
    write_file(
        &proj.join("RepoIgnored/Skip.lean"),
        "def repoIgnoredSkip : Nat := 0\n",
    );
    let imp_repo_excl = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_repo_excl["full_project_invalidated"], false,
        "ancestor-prefixed excluded .lean must not invalidate project: {imp_repo_excl}"
    );
    assert!(
        imp_repo_excl["affected_modules"]
            .as_array()
            .unwrap()
            .is_empty(),
        "ancestor-prefixed excluded .lean must be skipped: {imp_repo_excl}"
    );
    fs::remove_dir_all(proj.join("RepoIgnored")).unwrap();

    // (d) Editing a sibling local path dependency outside `canon_dir` (`../dep`) MUST trigger
    //     `full_project_invalidated = true`!
    write_file(&dep.join("SibDep.lean"), "def sibVal : Nat := 77\n");
    let imp_sib_dep = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_sib_dep["full_project_invalidated"], true,
        "sibling local path dep edit must trigger full invalidation: {imp_sib_dep}"
    );
    let inps_sib: Vec<&str> = imp_sib_dep["changed_lake_inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        inps_sib.contains(&"sub/dep/SibDep.lean"),
        "expected sub/dep/SibDep.lean in changed_lake_inputs: {imp_sib_dep}"
    );
    git_cmd(&repo, &["checkout", "--", "sub/dep/SibDep.lean"]);

    // Also verify untracked file inside sibling local path dep triggers full invalidation.
    write_file(&dep.join("NewSib.lean"), "def newSib : Nat := 1\n");
    let imp_sib_untracked = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_sib_untracked["full_project_invalidated"], true,
        "untracked file in sibling local path dep must trigger full invalidation: {imp_sib_untracked}"
    );
    fs::remove_file(dep.join("NewSib.lean")).unwrap();

    // (e) V3-A: Deleting an excluded `.lean` module imported by `EdgeProj.lean` breaks the strict
    //     module graph; `impact --changed-from` MUST fail closed (`full_project_invalidated = true`,
    //     not swallow `Err` and skip the excluded file!).
    fs::remove_file(proj.join("Ignored/Imported.lean")).unwrap();
    let imp_del_excl_imp = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_del_excl_imp["full_project_invalidated"], true,
        "V3-A: deleting excluded imported module must fail closed with full_project_invalidated=true: {imp_del_excl_imp}"
    );
    let mods_del_excl: Vec<&str> = imp_del_excl_imp["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        mods_del_excl.contains(&"Ignored.Imported")
            && mods_del_excl.contains(&"EdgeProj")
            && mods_del_excl.contains(&"EdgeProj.Base"),
        "V3-A: deleted excluded imported module + surviving root lean_lib modules must appear in affected_modules: {imp_del_excl_imp}"
    );
    let files_del_excl: Vec<&str> = imp_del_excl_imp["affected_files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        files_del_excl.contains(&"EdgeProj.lean") && files_del_excl.contains(&"EdgeProj/Base.lean"),
        "V3-A: surviving root lean_lib files must appear in affected_files: {imp_del_excl_imp}"
    );
    git_cmd(&repo, &["checkout", "--", "sub/proj/Ignored/Imported.lean"]);

    // (f) V3-B: Deleting `../dep/SibDep.lean` (imported by `EdgeProj.lean`) breaks the strict
    //     module graph; `impact --changed-from` MUST still resolve `external_dep_roots`, fail
    //     closed (`full_project_invalidated = true`), and include surviving root `lean_lib` modules!
    fs::remove_file(dep.join("SibDep.lean")).unwrap();
    let imp_del_sib = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_del_sib["full_project_invalidated"], true,
        "V3-B: deleting imported sibling path dep module must fail closed with full_project_invalidated=true: {imp_del_sib}"
    );
    let inps_del_sib: Vec<&str> = imp_del_sib["changed_lake_inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        inps_del_sib.contains(&"sub/dep/SibDep.lean"),
        "V3-B: deleted sibling path dep must appear in changed_lake_inputs: {imp_del_sib}"
    );
    let mods_del_sib: Vec<&str> = imp_del_sib["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        mods_del_sib.contains(&"EdgeProj") && mods_del_sib.contains(&"EdgeProj.Base"),
        "V3-B: surviving root lean_lib modules must appear in affected_modules: {imp_del_sib}"
    );
    let files_del_sib: Vec<&str> = imp_del_sib["affected_files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        files_del_sib.contains(&"EdgeProj.lean") && files_del_sib.contains(&"EdgeProj/Base.lean"),
        "V3-B: surviving root lean_lib files must appear in affected_files: {imp_del_sib}"
    );
    git_cmd(&repo, &["checkout", "--", "sub/dep/SibDep.lean"]);
}

#[test]
fn impact_changed_from_fresh_checkout_uncloned_git_dep_fallback() {
    let tmp = TempDir::new("impact_uncloned_git_dep");
    let proj = tmp.path.join("proj");
    fs::create_dir_all(&proj).unwrap();

    // Fresh checkout with a git dependency declared in `lake-manifest.json` that has NOT yet
    // been cloned into `.lake/packages/extdep` (common right after `actions/checkout`).
    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [\n  {\"url\": \"https://example.invalid/extdep.git\",\n   \"type\": \"git\",\n   \"subDir\": null,\n   \"scope\": \"\",\n   \"rev\": \"1111111111111111111111111111111111111111\",\n   \"name\": \"extdep\",\n   \"manifestFile\": \"lake-manifest.json\",\n   \"inputRev\": \"main\",\n   \"inherited\": false,\n   \"configFile\": \"lakefile.toml\"}\n ],\n \"name\": \"foo_proj\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"foo_proj\"\ndefaultTargets = [\"Foo\"]\n\n[[require]]\nname = \"extdep\"\ngit = \"https://example.invalid/extdep.git\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Foo\", \"Foo.+\"]\n",
    );
    write_file(
        &proj.join("Foo/Base.lean"),
        "import ExtDep\ndef fooBase : Nat := 1\n",
    );
    write_file(
        &proj.join("Foo/Mid.lean"),
        "import Foo.Base\ndef fooMid : Nat := fooBase + 1\n",
    );
    write_file(
        &proj.join("Foo.lean"),
        "import Foo.Mid\ndef fooTop : Nat := fooMid + 1\n",
    );

    let base_sha = git_init_and_commit(&proj, "fresh checkout baseline");

    // (1) With 0 changed files on a fresh checkout (uncloned git dep), `full_project_invalidated`
    //     MUST stay `false` and `affected_modules` MUST be empty!
    let imp_clean = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_clean["full_project_invalidated"], false,
        "0 changed files on fresh checkout must NOT set full_project_invalidated=true: {imp_clean}"
    );
    assert!(
        imp_clean["affected_modules"]
            .as_array()
            .unwrap()
            .is_empty(),
        "0 changed files on fresh checkout must report empty affected_modules: {imp_clean}"
    );

    // (2) Editing `Foo/Base.lean` when strict DAG fails (uncloned git dep) MUST fail closed with
    //     `full_project_invalidated = true` AND include ALL root `lean_lib` modules (`Foo`,
    //     `Foo.Mid`, `Foo.Base`)!
    write_file(
        &proj.join("Foo/Base.lean"),
        "import ExtDep\ndef fooBase : Nat := 2\n",
    );
    let imp_edit_lean = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_edit_lean["full_project_invalidated"], true,
        "editing Foo/Base.lean with uncloned git dep must set full_project_invalidated=true: {imp_edit_lean}"
    );
    let mods_edit_lean: Vec<&str> = imp_edit_lean["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        mods_edit_lean,
        vec!["Foo", "Foo.Base", "Foo.Mid"],
        "editing Foo/Base.lean on fresh checkout must include all root modules: {imp_edit_lean}"
    );
    git_cmd(&proj, &["checkout", "--", "Foo/Base.lean"]);

    // (3) Editing `lakefile.toml` with uncloned git dep MUST also populate all root modules!
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"foo_proj\"\ndefaultTargets = [\"Foo\"]\n# comment\n\n[[require]]\nname = \"extdep\"\ngit = \"https://example.invalid/extdep.git\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Foo\", \"Foo.+\"]\n",
    );
    let imp_edit_lake = run_turbo_json(
        None,
        &[
            "--json",
            "impact",
            "--changed-from",
            &base_sha,
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        imp_edit_lake["full_project_invalidated"], true,
        "editing lakefile.toml with uncloned git dep must set full_project_invalidated=true: {imp_edit_lake}"
    );
    let mods_edit_lake: Vec<&str> = imp_edit_lake["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        mods_edit_lake,
        vec!["Foo", "Foo.Base", "Foo.Mid"],
        "editing lakefile.toml on fresh checkout must include all root modules: {imp_edit_lake}"
    );
}

#[test]
fn delta_tlpack_untrusted_zstd_repack_does_not_clobber_trusted_base_pack_digest() {
    let tmp = TempDir::new("zstd_repack_ledger");
    let proj = tmp.path.join("proj");
    let src_cache = tmp.path.join("src_cache");
    let target_cache = tmp.path.join("target_cache");
    fs::create_dir_all(&proj).unwrap();

    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"zst_demo\"\ndefaultTargets = [\"ZstDemo\"]\n\n[[lean_lib]]\nname = \"ZstDemo\"\n",
    );
    write_file(&proj.join("ZstDemo/A.lean"), "def zstA : Nat := 1\n");
    write_file(
        &proj.join("ZstDemo.lean"),
        "import ZstDemo.A\ndef zstTop : Nat := zstA + 1\n",
    );

    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );

    // Export uncompressed `base_raw.tlpack` and compress it into `base_zst.tlpack` using `zstd`:
    // identical inner `PackManifest` & `attestation_digest`, distinct outer `pack_digest`s.
    let base_raw = tmp.path.join("base_raw.tlpack");
    let base_zst = tmp.path.join("base_zst.tlpack");
    let _exp_raw = run_turbo_json(
        Some(&src_cache),
        &["--json", "export", "-o", base_raw.to_str().unwrap()],
        &[],
    );
    let zstd_status = Command::new("zstd")
        .args([
            "-q",
            "-f",
            "-1",
            base_raw.to_str().unwrap(),
            "-o",
            base_zst.to_str().unwrap(),
        ])
        .status()
        .expect("spawn zstd");
    assert!(zstd_status.success(), "zstd compression of base_raw failed");
    assert_ne!(
        fs::read(&base_raw).unwrap(),
        fs::read(&base_zst).unwrap(),
        "raw and zstd archives must have distinct outer bytes/pack_digests"
    );

    // Edit module, rebuild, and export deltas against both `base_raw` and `base_zst`.
    write_file(
        &proj.join("ZstDemo.lean"),
        "import ZstDemo.A\ndef zstTop : Nat := zstA + 77\n",
    );
    let _ = run_turbo_json(
        Some(&src_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    let delta_raw = tmp.path.join("delta_raw.tlpack");
    let delta_zst = tmp.path.join("delta_zst.tlpack");
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_raw.to_str().unwrap(),
            "--delta-from",
            base_raw.to_str().unwrap(),
        ],
        &[],
    );
    let _ = run_turbo_json(
        Some(&src_cache),
        &[
            "--json",
            "export",
            "-o",
            delta_zst.to_str().unwrap(),
            "--delta-from",
            base_zst.to_str().unwrap(),
        ],
        &[],
    );

    // 1. Import `base_raw.tlpack` as trusted.
    let _ = run_turbo_json(
        Some(&target_cache),
        &[
            "--json",
            "import",
            base_raw.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    // 2. Import `base_zst.tlpack` (same attestation_digest, different outer pack_digest) as UNTRUSTED.
    let _ = run_turbo_json(
        Some(&target_cache),
        &[
            "--json",
            "import",
            base_zst.to_str().unwrap(),
            "--trust-domain",
            "untrusted",
        ],
        &[],
    );
    // 3. Importing `delta_raw.tlpack` as trusted MUST STILL SUCCEED (the untrusted zstd import
    //    must NOT have clobbered the trusted `base_raw` ledger entry's `pack_digest`!).
    let imp_delta_raw = run_turbo_json(
        Some(&target_cache),
        &[
            "--json",
            "import",
            delta_raw.to_str().unwrap(),
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        imp_delta_raw["imported_actions"].as_u64().unwrap() >= 1,
        "trusted delta against base_raw must succeed after untrusted zstd repack import: {imp_delta_raw}"
    );
    // 4. Meanwhile importing `delta_zst.tlpack` as trusted MUST FAIL CLOSED because `base_zst`
    //    was only imported as untrusted!
    let promo_zst = run_turbo(
        Some(&target_cache),
        &[
            "import",
            delta_zst.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--allow-unattested-trusted",
        ],
        &[],
    );
    assert!(
        !promo_zst.status.success(),
        "trusted delta against untrusted base_zst must fail closed"
    );
}

#[test]
fn hydrate_traces_verified_sources_succeeds_with_transitive_external_dep() {
    let tmp = TempDir::new("hydrate_ext_transitive");
    let dep = tmp.path.join("dep_pkg");
    let proj = tmp.path.join("root_pkg");
    let build_cache = tmp.path.join("build_cache");
    let empty_cache = tmp.path.join("empty_cache");
    let empty_home = tmp.path.join("empty_home");
    fs::create_dir_all(&dep).unwrap();
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&empty_cache).unwrap();
    fs::create_dir_all(&empty_home).unwrap();

    // Local dependency package with 2 modules: `DepPkg.Leaf` and `DepPkg.Mid` (imports `DepPkg.Leaf`).
    write_file(&dep.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &dep.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"dep_pkg\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &dep.join("lakefile.toml"),
        "name = \"dep_pkg\"\ndefaultTargets = [\"DepPkg\"]\n\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n",
    );
    write_file(&dep.join("DepPkg/Leaf.lean"), "def depLeaf : Nat := 11\n");
    write_file(
        &dep.join("DepPkg/Mid.lean"),
        "import DepPkg.Leaf\ndef depMid : Nat := depLeaf + 2\n",
    );
    let dep_built = run_turbo_json(
        Some(&build_cache),
        &["--json", "build", "--audit", "--project-dir", dep.to_str().unwrap()],
        &[],
    );
    assert_eq!(dep_built["status"], "built", "dep build: {dep_built}");

    // Root package imports ONLY `DepPkg.Mid` (so `DepPkg.Leaf` is a transitive external dep,
    // NOT in `RootMod.lean`'s direct `header.imports`).
    write_file(&proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n");
    write_file(
        &proj.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [\n  {\"type\": \"path\",\n   \"scope\": \"\",\n   \"name\": \"dep_pkg\",\n   \"manifestFile\": \"lake-manifest.json\",\n   \"inherited\": false,\n   \"dir\": \"../dep_pkg\",\n   \"configFile\": \"lakefile.toml\"}\n ],\n \"name\": \"root_pkg\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.join("lakefile.toml"),
        "name = \"root_pkg\"\ndefaultTargets = [\"RootMod\"]\n\n[[require]]\nname = \"dep_pkg\"\npath = \"../dep_pkg\"\n\n[[lean_lib]]\nname = \"RootMod\"\n",
    );
    write_file(
        &proj.join("RootMod.lean"),
        "import DepPkg.Mid\ndef rootVal : Nat := depMid + 3\n",
    );

    let root_built = run_turbo_json(
        Some(&build_cache),
        &["--json", "build", "--audit", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    assert_eq!(root_built["status"], "built", "root build: {root_built}");

    // Remove `RootMod.trace` while keeping `.turbo_verified_sources.json` and `.olean` intact,
    // then run `hydrate-traces` against an EMPTY cache (forcing Path 1 `.turbo_verified_sources.json`!).
    let root_trace = proj.join(".lake/build/lib/lean/RootMod.trace");
    let _ = fs::remove_file(&root_trace);
    assert!(!root_trace.exists());

    let hyd = run_turbo_json(
        Some(&empty_cache),
        &[
            "--json",
            "hydrate-traces",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_HOME", empty_home.to_str().unwrap())],
    );
    assert_eq!(hyd["status"], "hydrated", "hydrate output: {hyd}");
    assert!(
        hyd["lake_traces_hydrated"].as_u64().unwrap() >= 1,
        "Path 1 (.turbo_verified_sources.json) must restore RootMod.trace even with transitive external dep DepPkg.Leaf: {hyd}"
    );
    assert!(
        root_trace.is_file(),
        "RootMod.trace must exist on disk after Path 1 hydration: {hyd}"
    );
}
