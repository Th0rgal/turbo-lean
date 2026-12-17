//! Portable, Ed25519-signed kernel-replay / audit authority (`turbo-lean authority export|import`).
//!
//! A bundle carries `(module_name, artifact_digest, environment_digest[, policy_digest])` entries
//! taken from this store's HMAC-verified `kernel_replayed_oleans_auth` rows and, with a
//! `policy_digest`, its `kernel_audited_oleans_auth` rows. Import verifies the signature against the pack trust root
//! (`--trusted-pubkey` / `TURBO_LEAN_PACK_TRUSTED_PUBKEY`, fail closed when unset), the header
//! against the local toolchain, replay version and verifier build epoch, and then grants a local
//! HMAC row to an entry only when the `.olean` the module resolves to along the project's Lean
//! search path has exactly that replay digest and its locally recomputed transitive environment
//! digest (the function the replay lookup uses) is the entry's; an audit entry additionally needs
//! the locally computed `compute_module_audit_policy_digest` of the module to equal its policy
//! digest. Nothing else is inserted, so a bundle never vouches for bytes, closures or policies
//! that are not this host's.

use crate::db::TurboStore;
use crate::module_builder::{
    compute_replayed_olean_ilean_digest, project_disallowed_replay_store_roots,
    resolve_project_config, try_build_lean_search_path, ProjectConfig, ReplayLookupBatchCache,
};
use crate::pack::{decode_hex_fixed, encode_hex_bytes, AttestedOleanReplay};
use anyhow::{Context, Result};
use clap::Subcommand;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};

pub(crate) const AUTHORITY_BUNDLE_FORMAT: &str = "turbo-lean-replay-authority-v1";

#[derive(Subcommand, Debug, Clone)]
pub enum AuthorityCommands {
    /// Export this store's HMAC-verified kernel-replay and audit authority as an Ed25519-signed bundle
    Export {
        /// Output bundle path
        #[arg(long)]
        out: PathBuf,
        /// Lean project whose toolchain selects the rows (defaults to the current directory)
        #[arg(short = 'p', long, default_value = ".")]
        project_dir: PathBuf,
        /// `all`, or a comma-separated list of module names
        #[arg(long, default_value = "all")]
        modules: String,
        /// Ed25519 signing key (32-byte hex seed; falls back to TURBO_LEAN_PACK_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
    },
    /// Verify a signed bundle and grant local replay authority to entries matching local `.olean`s
    Import {
        /// Input bundle path
        input: PathBuf,
        /// Lean project whose search path resolves the modules (defaults to the current directory)
        #[arg(short = 'p', long, default_value = ".")]
        project_dir: PathBuf,
        /// Ed25519 trusted public key (32-byte hex; falls back to TURBO_LEAN_PACK_TRUSTED_PUBKEY)
        #[arg(long)]
        trusted_pubkey: Option<String>,
    },
}

impl AuthorityCommands {
    pub(crate) fn project_dir(&self) -> &Path {
        match self {
            Self::Export { project_dir, .. } | Self::Import { project_dir, .. } => project_dir,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AuthorityHeader {
    pub format: String,
    /// Lean githash; the `toolchain_hash` column of the authority rows.
    pub toolchain_hash: String,
    pub replay_version: u32,
    /// `TURBO_LEAN_BUILD_EPOCH` of the exporter: row MACs bind it, so import requires equality.
    pub exporter_build_epoch: String,
    /// BLAKE3 of the exporting executable (informational, signed).
    pub exporter_bin_digest: String,
    pub created: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AuthorityEntry {
    pub module_name: String,
    pub artifact_digest: String,
    pub environment_digest: String,
    /// `None`: a replay row. `Some(p)`: an audit row recorded under audit policy digest `p`
    /// (`""` when no policy was active).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub policy_digest: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AuthoritySignature {
    pub ed25519_pubkey: String,
    pub ed25519_signature: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AuthorityBundle {
    pub header: AuthorityHeader,
    pub entries: Vec<AuthorityEntry>,
    pub signature: AuthoritySignature,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub(crate) struct ImportReport {
    pub entries: usize,
    /// Replay rows inserted.
    pub verified_inserted: usize,
    /// Audit rows inserted.
    pub audit_verified_inserted: usize,
    pub digest_mismatch: usize,
    pub env_mismatch: usize,
    /// Audit entries whose policy digest is not this host's for the module.
    pub policy_mismatch: usize,
    pub unresolved: usize,
}

fn lp(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// Signed digest: a length-prefixed encoding of the header and the sorted, unique entries.
fn canonical_digest(header: &AuthorityHeader, entries: &[AuthorityEntry]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-replay-authority-sig-v1\n");
    lp(&mut h, &header.format);
    lp(&mut h, &header.toolchain_hash);
    h.update(&header.replay_version.to_le_bytes());
    lp(&mut h, &header.exporter_build_epoch);
    lp(&mut h, &header.exporter_bin_digest);
    h.update(&header.created.to_le_bytes());
    h.update(&(entries.len() as u64).to_le_bytes());
    for e in entries {
        lp(&mut h, &e.module_name);
        lp(&mut h, &e.artifact_digest);
        lp(&mut h, &e.environment_digest);
        match &e.policy_digest {
            None => h.update(&[0u8]),
            Some(p) => {
                h.update(&[1u8]);
                lp(&mut h, p);
                &mut h
            }
        };
    }
    *h.finalize().as_bytes()
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn resolve_key(explicit: Option<&str>, env: &str) -> Option<String> {
    explicit
        .map(str::to_string)
        .or_else(|| std::env::var(env).ok())
        .filter(|s| !s.trim().is_empty())
}

fn exe_digest() -> String {
    std::env::current_exe()
        .and_then(std::fs::read)
        .map(|b| blake3::hash(&b).to_hex().to_string())
        .unwrap_or_default()
}

pub(crate) fn sign_bundle(
    header: AuthorityHeader,
    mut entries: Vec<AuthorityEntry>,
    signing_key_hex: &str,
) -> Result<AuthorityBundle> {
    use ed25519_dalek::{Signer, SigningKey};
    entries.sort();
    entries.dedup();
    let sk = SigningKey::from_bytes(&decode_hex_fixed::<32>(signing_key_hex)?);
    let sig = sk.sign(&canonical_digest(&header, &entries));
    Ok(AuthorityBundle {
        header,
        entries,
        signature: AuthoritySignature {
            ed25519_pubkey: encode_hex_bytes(sk.verifying_key().as_bytes()),
            ed25519_signature: encode_hex_bytes(&sig.to_bytes()),
        },
    })
}

/// Fails unless `bundle` is canonical (sorted, unique, well-formed digests), carries the trusted
/// key and verifies under it.
pub(crate) fn verify_bundle(bundle: &AuthorityBundle, trusted_pubkey_hex: &str) -> Result<()> {
    use ed25519_dalek::{Signature, VerifyingKey};
    let pk = decode_hex_fixed::<32>(trusted_pubkey_hex)?;
    let vk = VerifyingKey::from_bytes(&pk)
        .map_err(|_| anyhow::anyhow!("Invalid Ed25519 trusted public key"))?;
    anyhow::ensure!(
        decode_hex_fixed::<32>(&bundle.signature.ed25519_pubkey)? == pk,
        "Authority bundle Ed25519 public key does not match the trusted public key"
    );
    anyhow::ensure!(
        bundle.entries.windows(2).all(|w| w[0] < w[1]),
        "Authority bundle entries are not sorted and unique (non-canonical): refusing"
    );
    anyhow::ensure!(
        bundle.entries.iter().all(|e| !e.module_name.is_empty()
            && is_hex64(&e.artifact_digest)
            && is_hex64(&e.environment_digest)
            && e.policy_digest.as_deref().is_none_or(|p| p.is_empty() || is_hex64(p))),
        "Authority bundle has a malformed entry: refusing"
    );
    let sig = Signature::from_bytes(&decode_hex_fixed::<64>(&bundle.signature.ed25519_signature)?);
    vk.verify_strict(&canonical_digest(&bundle.header, &bundle.entries), &sig)
        .map_err(|_| anyhow::anyhow!("Authority bundle Ed25519 signature verification failed"))
}

/// Header checks against this host: format, replay version, Lean toolchain, verifier epoch.
fn check_header(header: &AuthorityHeader, cfg: &ProjectConfig) -> Result<()> {
    anyhow::ensure!(
        header.format == AUTHORITY_BUNDLE_FORMAT,
        "Unsupported authority bundle format `{}`",
        header.format
    );
    anyhow::ensure!(
        header.replay_version == crate::zygote::ZYGOTE_REPLAY_VERSION,
        "Authority bundle replay version {} differs from local {}",
        header.replay_version,
        crate::zygote::ZYGOTE_REPLAY_VERSION
    );
    anyhow::ensure!(
        !cfg.lean_githash.is_empty() && header.toolchain_hash == cfg.lean_githash,
        "Authority bundle toolchain `{}` differs from the project's Lean githash `{}`",
        header.toolchain_hash,
        cfg.lean_githash
    );
    anyhow::ensure!(
        header.exporter_build_epoch == crate::TURBO_LEAN_BUILD_EPOCH,
        "Authority bundle was produced by verifier build epoch `{}`, this binary is `{}`: refusing",
        header.exporter_build_epoch,
        crate::TURBO_LEAN_BUILD_EPOCH
    );
    Ok(())
}

pub(crate) fn export_bundle(
    store: &TurboStore,
    cfg: &ProjectConfig,
    modules: &str,
    signing_key_hex: &str,
) -> Result<AuthorityBundle> {
    anyhow::ensure!(!cfg.lean_githash.is_empty(), "Project has no Lean githash: refusing to export");
    let filter: Option<HashSet<&str>> = (modules.trim() != "all").then(|| {
        modules.split(',').map(str::trim).filter(|s| !s.is_empty()).collect()
    });
    let rows = store.export_verified_kernel_replayed_oleans(&project_disallowed_replay_store_roots(cfg))?;
    let entries: Vec<AuthorityEntry> = rows
        .into_iter()
        .filter(|r| {
            r.replay_version == crate::zygote::ZYGOTE_REPLAY_VERSION
                && r.toolchain_hash == cfg.lean_githash
                && is_hex64(&r.artifact_digest)
                && is_hex64(&r.environment_digest)
                && !r.module_name.is_empty()
                && filter.as_ref().is_none_or(|f| f.contains(r.module_name.as_str()))
        })
        .map(|r| AuthorityEntry {
            module_name: r.module_name,
            artifact_digest: r.artifact_digest,
            environment_digest: r.environment_digest,
            policy_digest: None,
        })
        .chain(
            store
                .export_verified_kernel_audited_oleans(
                    &cfg.lean_githash,
                    crate::zygote::ZYGOTE_REPLAY_VERSION,
                    &project_disallowed_replay_store_roots(cfg),
                )?
                .into_iter()
                .filter(|(m, a, e, _)| {
                    is_hex64(a)
                        && is_hex64(e)
                        && !m.is_empty()
                        && filter.as_ref().is_none_or(|f| f.contains(m.as_str()))
                })
                .map(|(module_name, artifact_digest, environment_digest, p)| AuthorityEntry {
                    module_name,
                    artifact_digest,
                    environment_digest,
                    policy_digest: Some(p),
                }),
        )
        .collect();
    let header = AuthorityHeader {
        format: AUTHORITY_BUNDLE_FORMAT.to_string(),
        toolchain_hash: cfg.lean_githash.clone(),
        replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
        exporter_build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
        exporter_bin_digest: exe_digest(),
        created: std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs() as i64)
            .unwrap_or(0),
    };
    sign_bundle(header, entries, signing_key_hex)
}

pub(crate) fn import_bundle(
    store: &mut TurboStore,
    cfg: &ProjectConfig,
    bundle: &AuthorityBundle,
    trusted_pubkey_hex: &str,
) -> Result<ImportReport> {
    verify_bundle(bundle, trusted_pubkey_hex)?;
    check_header(&bundle.header, cfg)?;
    let disallowed = project_disallowed_replay_store_roots(cfg);
    anyhow::ensure!(
        store.is_store_outside_disallowed_roots(&disallowed),
        "Store `{}` lies inside the project or a dependency package and never holds replay authority",
        store.root.display()
    );
    let (lean_path, _) = try_build_lean_search_path(cfg, false)?;
    let mut batch = ReplayLookupBatchCache::new(store, cfg, &lean_path);
    batch.set_batch_read_only(true);
    let mut report = ImportReport { entries: bundle.entries.len(), ..Default::default() };
    let mut accepted = Vec::new();
    let mut audit_accepted = Vec::new();
    let mut digests: std::collections::HashMap<PathBuf, Option<String>> = Default::default();
    for e in &bundle.entries {
        let Some(olean) = batch.resolve_module_olean(&e.module_name) else {
            report.unresolved += 1;
            continue;
        };
        let dig = digests
            .entry(olean.clone())
            .or_insert_with(|| compute_replayed_olean_ilean_digest(&olean).ok());
        if dig.as_deref() != Some(e.artifact_digest.as_str()) {
            report.digest_mismatch += 1;
            continue;
        }
        if let Some(p) = &e.policy_digest {
            if crate::zygote::compute_module_audit_policy_digest(cfg, &e.module_name) != *p {
                report.policy_mismatch += 1;
                continue;
            }
        }
        let binds_policy = batch.is_root_module_olean(&olean);
        match batch.compute_env_digest_with_binds_policy(cfg, &olean, binds_policy) {
            // An import of the module does not resolve (or its header is unreadable) locally.
            Err(_) => report.unresolved += 1,
            Ok(env) if env != e.environment_digest => report.env_mismatch += 1,
            Ok(_) if e.policy_digest.is_some() => audit_accepted.push(e),
            Ok(_) => accepted.push(AttestedOleanReplay {
                artifact_digest: e.artifact_digest.clone(),
                environment_digest: e.environment_digest.clone(),
                replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
                toolchain_hash: cfg.lean_githash.clone(),
                module_name: e.module_name.clone(),
            }),
        }
    }
    let allowed: HashSet<String> = [cfg.lean_githash.clone()].into();
    report.verified_inserted =
        store.import_attested_replayed_oleans(&accepted, "trusted", &allowed, &disallowed)?;
    for e in audit_accepted {
        store.record_kernel_audited_olean(
            &e.artifact_digest,
            &e.environment_digest,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
            e.policy_digest.as_deref().unwrap_or_default(),
            &e.module_name,
            &disallowed,
        )?;
        report.audit_verified_inserted += 1;
    }
    Ok(report)
}

fn write_atomic(out: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = out.with_extension(format!("tmp.{}", std::process::id()));
    std::fs::write(&tmp, bytes).with_context(|| format!("Failed to write `{}`", tmp.display()))?;
    std::fs::rename(&tmp, out).with_context(|| format!("Failed to install `{}`", out.display()))
}

pub(crate) fn run_authority_command(
    store: &mut TurboStore,
    json: bool,
    command: &AuthorityCommands,
) -> Result<()> {
    let cfg = resolve_project_config(command.project_dir())
        .context("Cannot resolve the Lean project configuration for `authority`")?;
    match command {
        AuthorityCommands::Export { out, modules, signing_key, .. } => {
            let sk = resolve_key(signing_key.as_deref(), "TURBO_LEAN_PACK_SIGNING_KEY").context(
                "Refusing to export unsigned replay authority: pass --signing-key or set TURBO_LEAN_PACK_SIGNING_KEY",
            )?;
            let bundle = export_bundle(store, &cfg, modules, &sk)?;
            write_atomic(out, &serde_json::to_vec(&bundle)?)?;
            let n: BTreeSet<&str> = bundle.entries.iter().map(|e| e.module_name.as_str()).collect();
            if json {
                println!(
                    "{}",
                    serde_json::json!({"status": "ok", "out": out, "entries": bundle.entries.len(),
                        "modules": n.len(), "pubkey": bundle.signature.ed25519_pubkey})
                );
            } else {
                println!(
                    "Exported {} replay-authority entries ({} modules) to {} (signed by {})",
                    bundle.entries.len(),
                    n.len(),
                    out.display(),
                    bundle.signature.ed25519_pubkey
                );
            }
        }
        AuthorityCommands::Import { input, trusted_pubkey, .. } => {
            let pk = resolve_key(trusted_pubkey.as_deref(), "TURBO_LEAN_PACK_TRUSTED_PUBKEY").context(
                "Refusing to import replay authority without a trust root: pass --trusted-pubkey or set TURBO_LEAN_PACK_TRUSTED_PUBKEY",
            )?;
            let bytes = std::fs::read(input)
                .with_context(|| format!("Failed to read `{}`", input.display()))?;
            let bundle: AuthorityBundle =
                serde_json::from_slice(&bytes).context("Malformed authority bundle")?;
            let report = import_bundle(store, &cfg, &bundle, &pk)?;
            if json {
                println!("{}", serde_json::json!({"status": "ok", "report": report}));
            } else {
                println!(
                    "Imported authority: {} replay + {} audit verified_inserted, {} digest_mismatch, {} env_mismatch, {} policy_mismatch, {} unresolved (of {})",
                    report.verified_inserted,
                    report.audit_verified_inserted,
                    report.digest_mismatch,
                    report.env_mismatch,
                    report.policy_mismatch,
                    report.unresolved,
                    report.entries
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::process::Command;

    const SK_A: &str = "0101010101010101010101010101010101010101010101010101010101010101";
    const SK_B: &str = "0202020202020202020202020202020202020202020202020202020202020202";

    fn pubkey(sk: &str) -> String {
        let sk = ed25519_dalek::SigningKey::from_bytes(&decode_hex_fixed::<32>(sk).unwrap());
        encode_hex_bytes(sk.verifying_key().as_bytes())
    }

    /// `Au.Leaf` and `Au.Top` (importing `Au.Leaf`) built with the v4.36.0 toolchain, or `None`
    /// when `lake` is unavailable. A failing build of the fixture is a test failure.
    fn build_project(dir: &Path, leaf_body: &str) -> Option<(PathBuf, ProjectConfig)> {
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Au")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"au\"\ndefaultTargets = [\"Au\"]\n[[lean_lib]]\nname = \"Au\"\nroots = [\"Au.Leaf\", \"Au.Top\"]\n",
        )
        .unwrap();
        fs::write(proj.join("Au/Leaf.lean"), leaf_body).unwrap();
        fs::write(proj.join("Au/Top.lean"), "import Au.Leaf\ndef topVal : Nat := leafVal + 1\n").unwrap();
        let lake = |args: &[&str]| {
            Command::new("lake").args(args).env("LEAN_NUM_THREADS", "2").current_dir(&proj).output()
        };
        if !lake(&["--version"]).is_ok_and(|o| o.status.success()) {
            return None;
        }
        let out = lake(&["build", "Au"]).unwrap();
        assert!(out.status.success(), "lake build Au failed: {}", String::from_utf8_lossy(&out.stdout));
        Some((proj.clone(), resolve_project_config(&proj).unwrap()))
    }

    fn olean(proj: &Path, m: &str) -> PathBuf {
        proj.join(format!(".lake/build/lib/lean/Au/{m}.olean"))
    }

    /// Records replay and audit rows exactly like `snapshot_authority_recorder` (digest + env
    /// digest of the on-disk `.olean`), standing in for an actual kernel replay of the fixture.
    fn seed_rows(store: &TurboStore, cfg: &ProjectConfig, proj: &Path) -> Result<()> {
        let (lp, _) = try_build_lean_search_path(cfg, false)?;
        let mut batch = ReplayLookupBatchCache::new(store, cfg, &lp);
        let roots = project_disallowed_replay_store_roots(cfg);
        for m in ["Leaf", "Top"] {
            let (p, name) = (olean(proj, m), format!("Au.{m}"));
            let dig = compute_replayed_olean_ilean_digest(&p)?;
            let env = batch.compute_env_digest_with_binds_policy(cfg, &p, batch.is_root_module_olean(&p))?;
            let (v, tc) = (crate::zygote::ZYGOTE_REPLAY_VERSION, &cfg.lean_githash);
            store.record_kernel_replayed_olean(&dig, &env, v, tc, &name, &roots)?;
            let policy = crate::zygote::compute_module_audit_policy_digest(cfg, &name);
            store.record_kernel_audited_olean(&dig, &env, v, tc, &policy, &name, &roots)?;
        }
        Ok(())
    }

    /// (replay hit, audit hit) of `Au.<m>` in `store`.
    fn hits(store: &TurboStore, cfg: &ProjectConfig, proj: &Path, m: &str) -> (bool, bool) {
        let (lp, _) = try_build_lean_search_path(cfg, false).unwrap();
        let p = olean(proj, m);
        let mut batch = ReplayLookupBatchCache::new(store, cfg, &lp);
        let replayed = batch.is_replayed_in_store(store, cfg, &lp, &p);
        let audited = batch.is_audited_in_store(store, cfg, &lp, &format!("Au.{m}"), &p);
        (replayed, audited)
    }

    struct Fixture {
        dir: PathBuf,
        proj: PathBuf,
        cfg: ProjectConfig,
        bundle: AuthorityBundle,
        _env: std::sync::MutexGuard<'static, ()>,
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    /// Serialized with other env-mutating tests: the audit policy digest reads the environment.
    fn fixture(tag: &str) -> Option<Fixture> {
        let env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_authority_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let Some((proj, cfg)) = build_project(&dir, "def leafVal : Nat := 1\n") else {
            eprintln!("skipped: `lake` (Lean v4.36.0 toolchain) unavailable for the authority fixture");
            let _ = fs::remove_dir_all(&dir);
            return None;
        };
        let src = TurboStore::open(Some(&dir.join("store_src"))).unwrap();
        seed_rows(&src, &cfg, &proj).unwrap();
        let bundle = export_bundle(&src, &cfg, "all", SK_A).unwrap();
        Some(Fixture { dir, proj, cfg, bundle, _env: env })
    }

    #[test]
    fn authority_round_trip_grants_lookup_hits_in_fresh_store() -> Result<()> {
        let Some(fx) = fixture("roundtrip") else { return Ok(()) };
        assert_eq!(fx.bundle.entries.len(), 4, "replay + audit rows of Au.Leaf, Au.Top");
        // Through the file format, as the CLI does.
        let bytes = serde_json::to_vec(&fx.bundle)?;
        let bundle: AuthorityBundle = serde_json::from_slice(&bytes)?;
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        let report = import_bundle(&mut dst, &fx.cfg, &bundle, &pubkey(SK_A))?;
        assert_eq!(
            report,
            ImportReport { entries: 4, verified_inserted: 2, audit_verified_inserted: 2, ..Default::default() }
        );
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (true, true));
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Top"), (true, true));
        // A module subset exports only that module's rows.
        let src = TurboStore::open(Some(&fx.dir.join("store_src")))?;
        let one = export_bundle(&src, &fx.cfg, "Au.Top", SK_A)?;
        assert_eq!(one.entries.len(), 2);
        assert!(one.entries.iter().all(|e| e.module_name == "Au.Top"));
        Ok(())
    }

    #[test]
    fn authority_tampered_or_untrusted_bundles_are_rejected() -> Result<()> {
        let Some(fx) = fixture("tamper") else { return Ok(()) };
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let pk = pubkey(SK_A);
        let rejects = |dst: &mut TurboStore, b: &AuthorityBundle| import_bundle(dst, &fx.cfg, b, &pk).is_err();
        // Changed digest.
        let mut b = fx.bundle.clone();
        b.entries[0].artifact_digest = "0".repeat(64);
        assert!(rejects(&mut dst, &b));
        // Changed audit policy digest.
        let mut b = fx.bundle.clone();
        let audit = b.entries.iter_mut().find(|e| e.policy_digest.is_some()).unwrap();
        audit.policy_digest = Some("1".repeat(64));
        assert!(rejects(&mut dst, &b));
        // Audit entry turned into a replay entry.
        let mut b = fx.bundle.clone();
        b.entries.iter_mut().find(|e| e.policy_digest.is_some()).unwrap().policy_digest = None;
        b.entries.sort();
        b.entries.dedup();
        assert!(rejects(&mut dst, &b));
        // Changed header field.
        let mut b = fx.bundle.clone();
        b.header.created += 1;
        assert!(rejects(&mut dst, &b));
        // Flipped signature byte.
        let mut b = fx.bundle.clone();
        let flipped = if b.signature.ed25519_signature.starts_with('0') { "1" } else { "0" };
        b.signature.ed25519_signature.replace_range(0..1, flipped);
        assert!(rejects(&mut dst, &b));
        // Flipped bit anywhere in the serialized file: unparsable or rejected.
        let bytes = serde_json::to_vec(&fx.bundle)?;
        for pos in (0..bytes.len()).step_by(37) {
            let mut t = bytes.clone();
            t[pos] ^= 0x01;
            if let Ok(b) = serde_json::from_slice::<AuthorityBundle>(&t) {
                assert!(rejects(&mut dst, &b), "flip at {pos} accepted");
            }
        }
        // Re-signed with an untrusted key (both with and without a swapped embedded pubkey).
        let resigned = sign_bundle(fx.bundle.header.clone(), fx.bundle.entries.clone(), SK_B)?;
        assert!(rejects(&mut dst, &resigned));
        let mut forged = resigned.clone();
        forged.signature.ed25519_pubkey = pk.clone();
        assert!(rejects(&mut dst, &forged));
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Top"), (false, false));
        Ok(())
    }

    #[test]
    fn authority_import_without_trust_root_is_refused() -> Result<()> {
        let Some(fx) = fixture("notrust") else { return Ok(()) };
        let file = fx.dir.join("bundle.json");
        fs::write(&file, serde_json::to_vec(&fx.bundle)?)?;
        let saved = std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY").ok();
        std::env::remove_var("TURBO_LEAN_PACK_TRUSTED_PUBKEY");
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let cmd = AuthorityCommands::Import {
            input: file,
            project_dir: fx.proj.clone(),
            trusted_pubkey: None,
        };
        let err = run_authority_command(&mut dst, true, &cmd).expect_err("no trust root must refuse");
        if let Some(v) = saved {
            std::env::set_var("TURBO_LEAN_PACK_TRUSTED_PUBKEY", v);
        }
        assert!(format!("{err:#}").contains("without a trust root"), "{err:#}");
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        Ok(())
    }

    #[test]
    fn authority_modified_olean_gets_no_row() -> Result<()> {
        let Some(fx) = fixture("modolean") else { return Ok(()) };
        // Different `Au.Leaf` bytes: Leaf's digest no longer matches, and Top's environment
        // digest (which folds Leaf's replay digest) no longer matches either.
        let mut bytes = fs::read(olean(&fx.proj, "Leaf"))?;
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        fs::write(olean(&fx.proj, "Leaf"), &bytes)?;
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let report = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pubkey(SK_A))?;
        assert_eq!(
            report,
            ImportReport { entries: 4, digest_mismatch: 2, env_mismatch: 2, ..Default::default() }
        );
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Top"), (false, false));
        Ok(())
    }

    #[test]
    fn authority_changed_dependency_gets_no_row_for_dependent() -> Result<()> {
        let Some(fx) = fixture("changeddep") else { return Ok(()) };
        // Rebuild `Au.Leaf` with a different body in a second project, then put its `.olean`
        // under the original project while keeping `Au.Top`'s bytes: Top's own digest still
        // matches the bundle but its closure does not.
        let (other_proj, _) = build_project(&fx.dir.join("other"), "def leafVal : Nat := 2\n").unwrap();
        let top_before = fs::read(olean(&fx.proj, "Top"))?;
        for ext in ["olean", "ilean"] {
            fs::copy(
                other_proj.join(format!(".lake/build/lib/lean/Au/Leaf.{ext}")),
                fx.proj.join(format!(".lake/build/lib/lean/Au/Leaf.{ext}")),
            )?;
        }
        assert_eq!(fs::read(olean(&fx.proj, "Top"))?, top_before);
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let report = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pubkey(SK_A))?;
        assert_eq!(
            report,
            ImportReport { entries: 4, digest_mismatch: 2, env_mismatch: 2, ..Default::default() }
        );
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Top"), (false, false));
        Ok(())
    }

    #[test]
    fn authority_audit_rows_need_the_local_audit_policy() -> Result<()> {
        let Some(fx) = fixture("policy") else { return Ok(()) };
        // Same bytes and closure, different local policy (an extra allowed axiom).
        let saved = std::env::var(crate::splitter::ALLOWED_AXIOMS_ENV).ok();
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "Au.extraAxiom");
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let res = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pubkey(SK_A));
        let after = (hits(&dst, &fx.cfg, &fx.proj, "Leaf"), hits(&dst, &fx.cfg, &fx.proj, "Top"));
        match saved {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        let report = res?;
        assert_eq!(report.policy_mismatch, 2, "{report:?}");
        assert_eq!(report.audit_verified_inserted, 0, "{report:?}");
        // These are project-root modules, whose environment digest also binds the kernel policy.
        assert_eq!(report.env_mismatch, 2, "{report:?}");
        assert_eq!(after, ((false, false), (false, false)));
        // Under the exporter's policy the same bundle imports in full.
        let report = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pubkey(SK_A))?;
        assert_eq!((report.verified_inserted, report.audit_verified_inserted), (2, 2), "{report:?}");
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Top"), (true, true));
        Ok(())
    }
}
