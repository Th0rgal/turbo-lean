//! Portable, Ed25519-signed kernel-replay / audit authority (`turbo-lean authority export|import`).
//!
//! A bundle carries `(module_name, artifact_digest, environment_digest[, policy_digest])` entries
//! taken from this store's HMAC-verified `kernel_replayed_oleans_auth` rows and, with a
//! `policy_digest`, its `kernel_audited_oleans_auth` rows; both MACs bind the module name, so a
//! name never carries another name's authority. Import reads the bundle as a bounded regular
//! file, verifies the signature against the pack trust root (`--trusted-pubkey` /
//! `TURBO_LEAN_PACK_TRUSTED_PUBKEY`, fail closed when unset), the header against the local
//! toolchain, replay version and verifier digest (`zygote_verifier_digest`), and then grants a local HMAC row to an
//! entry only when one bound, immutable snapshot of the local closure (`ClosureSnapshot`) gives
//! the module exactly that replay digest and transitive environment digest (the function the
//! replay lookup uses); an audit entry additionally needs the locally computed
//! `compute_module_audit_policy_digest` of the module to equal its policy digest. The snapshot,
//! and the live closure it was taken from, are re-checked before the accepted rows are published
//! in one transaction. Nothing else is inserted, so a bundle never vouches for bytes, closures or
//! policies that are not this host's.

use crate::db::{AuthorityRow, TurboStore};
use crate::module_builder::{
    project_disallowed_replay_store_roots,
    resolve_project_config, try_build_lean_search_path, ProjectConfig, ReplayLookupBatchCache,
};
use crate::pack::{decode_hex_fixed, encode_hex_bytes};
use anyhow::{Context, Result};
use clap::Subcommand;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// v2 binds the verifier digest instead of the exporter's build epoch (H-C4a); v1 is refused.
pub(crate) const AUTHORITY_BUNDLE_FORMAT: &str = "turbo-lean-replay-authority-v2";
/// Largest bundle file read (and written): parsing is bounded before the signature is checked.
pub(crate) const MAX_BUNDLE_BYTES: u64 = 64 * 1024 * 1024;
/// Most entries a bundle may carry (two per module: replay and audit).
pub(crate) const MAX_BUNDLE_ENTRIES: usize = 1 << 17;
/// Longest module name or header string.
pub(crate) const MAX_BUNDLE_FIELD_BYTES: usize = 4096;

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
    /// `zygote_verifier_digest(toolchain_hash)` of the exporter: row MACs bind it, so import
    /// requires equality. Builds that differ only outside the verifier share it.
    pub verifier_digest: String,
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
/// Outcome of `import_bundle`. Every accepted entry is published in one store transaction, so an
/// `Err` installs nothing and an `Ok` installs all accepted rows or (when the store declines
/// replay authority) none: `verified_inserted + audit_verified_inserted + declined` is the
/// number of accepted entries. Re-importing a bundle rewrites (refreshes) the same rows and
/// reports the same counts.
pub(crate) struct ImportReport {
    pub entries: usize,
    /// Replay rows written.
    pub verified_inserted: usize,
    /// Audit rows written.
    pub audit_verified_inserted: usize,
    /// Accepted entries the store declined to record (no replay authority in this store).
    pub declined: usize,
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
    h.update(b"turbo-lean-replay-authority-sig-v2\n");
    lp(&mut h, &header.format);
    lp(&mut h, &header.toolchain_hash);
    h.update(&header.replay_version.to_le_bytes());
    lp(&mut h, &header.verifier_digest);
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
    check_bundle_bounds(bundle)?;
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

/// Format-level size limits, checked before any signature or digest work.
fn check_bundle_bounds(bundle: &AuthorityBundle) -> Result<()> {
    let h = &bundle.header;
    let mut fields = [&h.format, &h.toolchain_hash, &h.verifier_digest, &h.exporter_bin_digest]
        .into_iter()
        .chain(bundle.entries.iter().map(|e| &e.module_name));
    anyhow::ensure!(
        bundle.entries.len() <= MAX_BUNDLE_ENTRIES,
        "Authority bundle has {} entries, above the limit of {MAX_BUNDLE_ENTRIES}: refusing",
        bundle.entries.len()
    );
    anyhow::ensure!(
        fields.all(|f| f.len() <= MAX_BUNDLE_FIELD_BYTES),
        "Authority bundle has a module name or header field above {MAX_BUNDLE_FIELD_BYTES} bytes: refusing"
    );
    Ok(())
}

/// Reads and parses a bundle through one `O_NOFOLLOW` handle: a regular file of at most
/// `MAX_BUNDLE_BYTES` that keeps its size, inode and timestamps while it is read.
pub(crate) fn read_bundle_file(input: &Path) -> Result<AuthorityBundle> {
    use std::io::Read;
    use std::os::unix::fs::MetadataExt;
    let ident = |m: &std::fs::Metadata| {
        (m.dev(), m.ino(), m.len(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec())
    };
    let (file, meta) = crate::db::open_regular_nofollow(input).with_context(|| {
        format!("Authority bundle `{}` is not a readable regular file", input.display())
    })?;
    anyhow::ensure!(
        meta.len() <= MAX_BUNDLE_BYTES,
        "Authority bundle `{}` is {} bytes, above the limit of {MAX_BUNDLE_BYTES}: refusing",
        input.display(),
        meta.len()
    );
    crate::zygote::run_digest_test_hook("authority_bundle_read");
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    (&file).take(MAX_BUNDLE_BYTES + 1).read_to_end(&mut bytes)?;
    let after = file.metadata()?;
    anyhow::ensure!(
        bytes.len() as u64 == meta.len() && ident(&after) == ident(&meta),
        "Authority bundle `{}` changed while it was read: refusing",
        input.display()
    );
    let bundle: AuthorityBundle =
        serde_json::from_slice(&bytes).context("Malformed authority bundle")?;
    check_bundle_bounds(&bundle)?;
    Ok(bundle)
}

/// Header checks against this host: format, replay version, Lean toolchain, verifier digest.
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
    let local = crate::zygote::zygote_verifier_digest(&cfg.lean_githash);
    anyhow::ensure!(
        header.verifier_digest == local,
        "Authority bundle was produced by verifier `{}`, this binary's verifier is `{local}`: refusing",
        header.verifier_digest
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
        verifier_digest: crate::zygote::zygote_verifier_digest(&cfg.lean_githash),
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
    // H-C4b: digest checks go through the process memo and the persistent stat-keyed index.
    let _digest_index = crate::zygote::DigestIndexSession::begin(&std::env::split_paths(&lean_path).collect::<Vec<_>>());
    let mut report = ImportReport { entries: bundle.entries.len(), ..Default::default() };
    // Pass 1 (live, only a filter): entries that cannot match are classified without binding a
    // snapshot of their closure. Nothing observed here is published.
    let mut live = ReplayLookupBatchCache::new(store, cfg, &lean_path);
    let mut live_digests: HashMap<PathBuf, Option<String>> = HashMap::new();
    let mut candidates = Vec::new();
    for e in &bundle.entries {
        let Some(olean) = live.resolve_module_olean(&e.module_name) else {
            report.unresolved += 1;
            continue;
        };
        let dig = live_digests
            .entry(olean.clone())
            .or_insert_with(|| crate::zygote::compute_replayed_olean_ilean_digest_indexed(&olean).ok());
        if dig.as_deref() != Some(e.artifact_digest.as_str()) {
            report.digest_mismatch += 1;
            continue;
        }
        if e.policy_digest.as_ref().is_some_and(|p| {
            crate::zygote::compute_module_audit_policy_digest(cfg, &e.module_name) != *p
        }) {
            report.policy_mismatch += 1;
            continue;
        }
        let binds_policy = live.is_root_module_olean(&olean);
        match live.compute_env_digest_with_binds_policy(cfg, &olean, binds_policy) {
            // An import does not resolve, its header is unreadable, or the graph is cyclic.
            Err(_) => report.unresolved += 1,
            Ok(env) if env != e.environment_digest => report.env_mismatch += 1,
            Ok(_) => candidates.push(e),
        }
    }
    if candidates.is_empty() {
        return Ok(report);
    }
    // Pass 2 (authoritative, H-C3a-02): digests and environments of the candidates come from one
    // bound immutable snapshot of their whole closure, as `snapshot_authority_recorder` does.
    crate::zygote::run_digest_test_hook("authority_import_bind");
    let mods: Vec<String> = candidates.iter().map(|e| e.module_name.clone()).collect::<BTreeSet<_>>().into_iter().collect();
    let snap = crate::zygote::materialize_bound_audit_closure(cfg, &mods, &lean_path)?;
    let (snap_lp, _) = crate::zygote::ensure_bound_audit_closure(&snap, "authority_import_snapshot")?;
    let parent_lp = crate::zygote::snapshot_parent_search_path(&snap).unwrap_or(snap_lp);
    let mut snap_batch = ReplayLookupBatchCache::new(store, cfg, &parent_lp);
    let mut observed: HashMap<&str, (String, String)> = HashMap::new();
    let mut rows = Vec::with_capacity(candidates.len());
    for e in candidates {
        let m = e.module_name.as_str();
        if !observed.contains_key(m) {
            let snap_olean = snap_batch.resolve_module_olean(m).with_context(|| {
                format!("Module `{m}` has no `.olean` in the bound closure snapshot: fail-closed")
            })?;
            let (orig, _) = snap.entries.get(m).and_then(Option::as_ref).with_context(|| {
                format!("Module `{m}` has no origin entry in the bound closure snapshot: fail-closed")
            })?;
            // Root/dependency policy binding follows the module's live identity.
            let binds_policy = live.is_root_module_olean(orig);
            let dig = crate::zygote::compute_replayed_olean_ilean_digest_indexed(&snap_olean)?;
            let env = snap_batch.compute_env_digest_with_binds_policy(cfg, &snap_olean, binds_policy)?;
            observed.insert(m, (dig, env));
        }
        let (dig, env) = &observed[m];
        if *dig != e.artifact_digest {
            report.digest_mismatch += 1;
        } else if *env != e.environment_digest {
            report.env_mismatch += 1;
        } else {
            rows.push(AuthorityRow {
                module_name: m,
                artifact_digest: &e.artifact_digest,
                environment_digest: &e.environment_digest,
                replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
                toolchain_hash: &cfg.lean_githash,
                policy_digest: e.policy_digest.as_deref(),
            });
        }
    }
    // Publish only while the snapshot is still sealed and the live closure still matches it, so
    // no row stands for a closure that changed during the import.
    crate::zygote::ensure_bound_audit_closure(&snap, "authority_import_publish")?;
    crate::zygote::ensure_live_closure_unchanged(&snap, "authority_import_publish")?;
    match store.install_authority_rows(&rows, &disallowed)? {
        Some((replay, audit)) => {
            report.verified_inserted = replay;
            report.audit_verified_inserted = audit;
        }
        None => report.declined = rows.len(),
    }
    Ok(report)
}

/// Publishes `bytes` at `out` through an exclusively created (`O_CREAT | O_EXCL | O_NOFOLLOW`,
/// `0600`) staging file in the destination directory, renamed into place relative to the same
/// directory handle. A pre-existing or symlinked staging name is skipped, never written through,
/// and a failure leaves any previous `out` untouched.
fn write_atomic(out: &Path, bytes: &[u8]) -> Result<()> {
    use std::io::Write;
    use std::os::unix::{ffi::OsStrExt, io::AsRawFd};
    let name = out
        .file_name()
        .with_context(|| format!("Export path `{}` has no file name", out.display()))?;
    let leaf = std::ffi::CString::new(name.as_bytes()).context("NUL in export path")?;
    let parent = out.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let dir = crate::db::open_dir_fd(parent, false)
        .with_context(|| format!("Cannot open export directory `{}`", parent.display()))?;
    let stem = format!(".{}", name.to_string_lossy());
    let (mut f, tmp) = crate::db::open_unique_staging_file_at(dir.as_raw_fd(), &stem, 0o600)
        .with_context(|| format!("Cannot create a staging file in `{}`", parent.display()))?;
    let res = (|| -> std::io::Result<()> {
        f.write_all(bytes)?;
        f.sync_all()?;
        if unsafe { libc::renameat(dir.as_raw_fd(), tmp.as_ptr(), dir.as_raw_fd(), leaf.as_ptr()) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        crate::db::durability_barrier(&dir)
    })();
    if res.is_err() {
        let _ = crate::db::unlinkat_in_dir(&dir, &tmp);
    }
    res.with_context(|| format!("Failed to install `{}`", out.display()))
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
            let bytes = serde_json::to_vec(&bundle)?;
            anyhow::ensure!(
                bytes.len() as u64 <= MAX_BUNDLE_BYTES,
                "Authority bundle of {} bytes exceeds the import limit of {MAX_BUNDLE_BYTES}: export a module subset",
                bytes.len()
            );
            write_atomic(out, &bytes)?;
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
            let bundle = read_bundle_file(input)?;
            let report = import_bundle(store, &cfg, &bundle, &pk)?;
            if json {
                println!("{}", serde_json::json!({"status": "ok", "report": report}));
            } else {
                println!(
                    "Imported authority: {} replay + {} audit verified_inserted, {} declined, {} digest_mismatch, {} env_mismatch, {} policy_mismatch, {} unresolved (of {})",
                    report.verified_inserted,
                    report.audit_verified_inserted,
                    report.declined,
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
    use crate::module_builder::compute_replayed_olean_ilean_digest;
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
        let top = "import Au.Leaf\ndef topVal : Nat := leafVal + 1\n";
        build_lib(dir, "Au", &[("Leaf", leaf_body), ("Top", top)])
    }

    /// Library `lib` with modules `lib.<name>` of the given sources, built like `build_project`.
    fn build_lib(dir: &Path, lib: &str, mods: &[(&str, &str)]) -> Option<(PathBuf, ProjectConfig)> {
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join(lib)).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        let roots: Vec<String> = mods.iter().map(|(m, _)| format!("\"{lib}.{m}\"")).collect();
        fs::write(
            proj.join("lakefile.toml"),
            format!(
                "name = \"{}\"\ndefaultTargets = [\"{lib}\"]\n[[lean_lib]]\nname = \"{lib}\"\nroots = [{}]\n",
                lib.to_lowercase(),
                roots.join(", ")
            ),
        )
        .unwrap();
        for (m, body) in mods {
            fs::write(proj.join(format!("{lib}/{m}.lean")), body).unwrap();
        }
        let lake = |args: &[&str]| {
            Command::new("lake").args(args).env("LEAN_NUM_THREADS", "2").current_dir(&proj).output()
        };
        if !lake(&["--version"]).is_ok_and(|o| o.status.success()) {
            return None;
        }
        let out = lake(&["build", lib]).unwrap();
        assert!(out.status.success(), "lake build {lib} failed: {}", String::from_utf8_lossy(&out.stdout));
        Some((proj.clone(), resolve_project_config(&proj).unwrap()))
    }

    fn olean(proj: &Path, m: &str) -> PathBuf {
        olean_in(proj, "Au", m)
    }

    fn olean_in(proj: &Path, lib: &str, m: &str) -> PathBuf {
        proj.join(format!(".lake/build/lib/lean/{lib}/{m}.olean"))
    }

    /// Records replay and audit rows exactly like `snapshot_authority_recorder` (digest + env
    /// digest of the on-disk `.olean`), standing in for an actual kernel replay of the fixture.
    fn seed_rows(store: &TurboStore, cfg: &ProjectConfig, proj: &Path) -> Result<()> {
        seed_lib_rows(store, cfg, proj, "Au", &["Leaf", "Top"])
    }

    fn seed_lib_rows(store: &TurboStore, cfg: &ProjectConfig, proj: &Path, lib: &str, mods: &[&str]) -> Result<()> {
        let (lp, _) = try_build_lean_search_path(cfg, false)?;
        let mut batch = ReplayLookupBatchCache::new(store, cfg, &lp);
        let roots = project_disallowed_replay_store_roots(cfg);
        for m in mods {
            let (p, name) = (olean_in(proj, lib, m), format!("{lib}.{m}"));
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
        hits_as(store, cfg, &olean(proj, m), &format!("Au.{m}"))
    }

    /// (replay hit, audit hit) of the `.olean` at `p` looked up as module `name`.
    fn hits_as(store: &TurboStore, cfg: &ProjectConfig, p: &Path, name: &str) -> (bool, bool) {
        let (lp, _) = try_build_lean_search_path(cfg, false).unwrap();
        let mut batch = ReplayLookupBatchCache::new(store, cfg, &lp);
        let replayed = batch.is_replayed_in_store(store, cfg, &lp, name, p);
        let audited = batch.is_audited_in_store(store, cfg, &lp, name, p);
        (replayed, audited)
    }

    /// (replay rows, audit rows) stored, whatever their MACs.
    fn row_counts(store: &TurboStore) -> (i64, i64) {
        let count = |t: &str| {
            store.conn.query_row(&format!("SELECT COUNT(*) FROM {t}"), [], |r| r.get(0)).unwrap()
        };
        (count("kernel_replayed_oleans_auth"), count("kernel_audited_oleans_auth"))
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

    /// A signed bundle over `entries` with this host's header (no store rows needed).
    fn bundle_of(cfg: &ProjectConfig, entries: Vec<AuthorityEntry>) -> AuthorityBundle {
        let header = AuthorityHeader {
            format: AUTHORITY_BUNDLE_FORMAT.to_string(),
            toolchain_hash: cfg.lean_githash.clone(),
            replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
            verifier_digest: crate::zygote::zygote_verifier_digest(&cfg.lean_githash),
            exporter_bin_digest: String::new(),
            created: 1,
        };
        sign_bundle(header, entries, SK_A).unwrap()
    }

    fn tmp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_authority_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// H-C3a-01: imported authority is bound to the entry's module name.
    #[test]
    fn authority_import_for_one_name_never_grants_another() -> Result<()> {
        let Some(fx) = fixture("names") else { return Ok(()) };
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pubkey(SK_A))?;
        let leaf = olean(&fx.proj, "Leaf");
        assert_eq!(hits_as(&dst, &fx.cfg, &leaf, "Au.Leaf"), (true, true));
        // The same bytes and closure looked up under any other name have no authority.
        assert_eq!(hits_as(&dst, &fx.cfg, &leaf, "Au.Top"), (false, false));
        assert_eq!(hits_as(&dst, &fx.cfg, &leaf, "Au.Other"), (false, false));
        let key = dst.load_verified_replay_hmac_key(&[]).unwrap();
        let e = fx.bundle.entries.iter().find(|e| e.module_name == "Au.Leaf").unwrap();
        let (v, tc) = (crate::zygote::ZYGOTE_REPLAY_VERSION, &fx.cfg.lean_githash);
        assert!(dst.has_kernel_replayed_olean_with_key(&key, "Au.Leaf", &e.artifact_digest, &e.environment_digest, v, tc));
        assert!(!dst.has_kernel_replayed_olean_with_key(&key, "Au.Other", &e.artifact_digest, &e.environment_digest, v, tc));
        // A bundle entry renamed to another module is a signature failure, and re-signed it
        // does not match that module's local bytes.
        let mut renamed = fx.bundle.clone();
        renamed.entries.iter_mut().filter(|e| e.module_name == "Au.Leaf").for_each(|e| e.module_name = "Au.Top".into());
        renamed.entries.sort();
        renamed.entries.dedup();
        let mut dst2 = TurboStore::open(Some(&fx.dir.join("store_dst2")))?;
        assert!(import_bundle(&mut dst2, &fx.cfg, &renamed, &pubkey(SK_A)).is_err());
        let resigned = bundle_of(&fx.cfg, renamed.entries.clone());
        let report = import_bundle(&mut dst2, &fx.cfg, &resigned, &pubkey(SK_A))?;
        assert_eq!(report.digest_mismatch, 2, "{report:?}");
        assert_eq!(hits(&dst2, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        // Store rows renamed in place no longer export or grant anything.
        let src = TurboStore::open(Some(&fx.dir.join("store_src")))?;
        for t in ["kernel_replayed_oleans_auth", "kernel_audited_oleans_auth"] {
            src.conn.execute(&format!("UPDATE {t} SET module_name = 'Au.Renamed' WHERE module_name = 'Au.Leaf'"), [])?;
        }
        let exported = export_bundle(&src, &fx.cfg, "all", SK_A)?;
        assert!(exported.entries.iter().all(|e| e.module_name == "Au.Top"), "{:?}", exported.entries);
        Ok(())
    }

    /// `Ch.Top -> Ch.Mid -> Ch.Leaf`, with rows for all three exported as a bundle, and the
    /// `Ch.Leaf` `.olean` of a different body.
    fn chain_fixture(tag: &str) -> Option<(Fixture, Vec<u8>)> {
        let env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = tmp_dir(tag);
        let mods = |leaf: &'static str| {
            [("Leaf", leaf), ("Mid", "import Ch.Leaf\ndef midVal : Nat := leafVal + 1\n"), ("Top", "import Ch.Mid\ndef topVal : Nat := midVal + 1\n")]
        };
        let Some((proj, cfg)) = build_lib(&dir, "Ch", &mods("def leafVal : Nat := 1\n")) else {
            eprintln!("skipped: `lake` (Lean v4.36.0 toolchain) unavailable for the authority fixture");
            let _ = fs::remove_dir_all(&dir);
            return None;
        };
        let (other, _) = build_lib(&dir.join("other"), "Ch", &mods("def leafVal : Nat := 2\n")).unwrap();
        let other_leaf = fs::read(olean_in(&other, "Ch", "Leaf")).unwrap();
        let src = TurboStore::open(Some(&dir.join("store_src"))).unwrap();
        seed_lib_rows(&src, &cfg, &proj, "Ch", &["Leaf", "Mid", "Top"]).unwrap();
        let bundle = export_bundle(&src, &cfg, "all", SK_A).unwrap();
        assert_eq!(bundle.entries.len(), 6);
        Some((Fixture { dir, proj, cfg, bundle, _env: env }, other_leaf))
    }

    /// H-C3a-02: one bound closure per import. A three-level dependency that changes or
    /// disappears during the import never yields a row for the changed closure.
    #[test]
    fn authority_import_binds_one_closure_across_three_level_mutation() -> Result<()> {
        use crate::zygote::digest_test_hooks;
        let Some((fx, other_leaf)) = chain_fixture("chain") else { return Ok(()) };
        let leaf = olean_in(&fx.proj, "Ch", "Leaf");
        let (orig_leaf, orig_ilean) = (fs::read(&leaf)?, fs::read(leaf.with_extension("ilean"))?);
        let restore = || {
            fs::write(&leaf, &orig_leaf).unwrap();
            fs::write(leaf.with_extension("ilean"), &orig_ilean).unwrap();
        };
        let pk = pubkey(SK_A);
        // Changed after the live pre-check, before the snapshot: the snapshot sees the new Leaf,
        // so Leaf's digest and Mid's and Top's environments no longer match.
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_bind")))?;
        let (l, bytes) = (leaf.clone(), other_leaf.clone());
        digest_test_hooks::set("authority_import_bind", move || fs::write(&l, &bytes).unwrap());
        let res = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk);
        digest_test_hooks::clear();
        let report = res?;
        assert_eq!(
            report,
            ImportReport { entries: 6, digest_mismatch: 2, env_mismatch: 4, ..Default::default() }
        );
        assert_eq!(row_counts(&dst), (0, 0));
        restore();
        // Changed after the rows were computed, before publication: in-place rewrite, removal,
        // and a companion-only change all fail the import with nothing installed.
        type Mutation = Box<dyn Fn(&Path)>;
        let mutations: Vec<(&str, Mutation)> = vec![
            ("rewrite", Box::new(move |p: &Path| fs::write(p, &other_leaf).unwrap())),
            ("remove", Box::new(|p: &Path| fs::remove_file(p).unwrap())),
            ("companion", Box::new(|p: &Path| {
                let ilean = p.with_extension("ilean");
                let mut b = fs::read(&ilean).unwrap();
                b.push(b'\n');
                fs::write(ilean, b).unwrap();
            })),
        ];
        for (tag, mutate) in mutations {
            let mut dst = TurboStore::open(Some(&fx.dir.join(format!("store_{tag}"))))?;
            let l = leaf.clone();
            let mutate = std::rc::Rc::new(mutate);
            let m = mutate.clone();
            digest_test_hooks::set("authority_import_publish", move || m(&l));
            let res = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk);
            digest_test_hooks::clear();
            let err = res.expect_err(tag);
            assert!(format!("{err:#}").contains("changed"), "{tag}: {err:#}");
            assert_eq!(row_counts(&dst), (0, 0), "{tag}");
            restore();
        }
        // The unchanged closure imports in full.
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_ok")))?;
        let report = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk)?;
        assert_eq!((report.verified_inserted, report.audit_verified_inserted), (3, 3), "{report:?}");
        assert_eq!(hits_as(&dst, &fx.cfg, &olean_in(&fx.proj, "Ch", "Top"), "Ch.Top"), (true, true));
        Ok(())
    }

    /// H-C3a-03: cyclic import graphs (made by swapping built `.olean`s) have no closure, from
    /// any entry and in any order, and get no rows; a valid diamond does.
    #[test]
    fn authority_cyclic_closures_get_no_rows_and_diamond_does() -> Result<()> {
        let env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = tmp_dir("cycles");
        let mods = [
            ("P", "def p : Nat := 1\n"),
            ("Q", "def q : Nat := 2\n"),
            ("R", "def r : Nat := 3\n"),
            ("S", "def s : Nat := 4\n"),
            ("ImpP", "import Cy.P\ndef ip : Nat := p\n"),
            ("ImpQ", "import Cy.Q\ndef iq : Nat := q\n"),
            ("ImpR", "import Cy.R\ndef ir : Nat := r\n"),
            ("ImpQS", "import Cy.Q\nimport Cy.S\ndef iqs : Nat := q + s\n"),
            ("Left", "import Cy.S\ndef left : Nat := s\n"),
            ("Right", "import Cy.S\ndef right : Nat := s + 1\n"),
            ("Top", "import Cy.Left\nimport Cy.Right\ndef top : Nat := left + right\n"),
        ];
        let Some((proj, cfg)) = build_lib(&dir, "Cy", &mods) else {
            eprintln!("skipped: `lake` (Lean v4.36.0 toolchain) unavailable for the authority fixture");
            return Ok(());
        };
        let _fx = Fixture { dir: dir.clone(), proj: proj.clone(), cfg: cfg.clone(), bundle: bundle_of(&cfg, vec![]), _env: env };
        let path = |m: &str| olean_in(&proj, "Cy", m);
        let (lp, _) = try_build_lean_search_path(&cfg, false)?;
        let scenarios: [(&str, &[(&str, &str)], &[&str]); 4] = [
            ("self", &[("Q", "ImpQ")], &["Q", "ImpQ"]),
            ("two", &[("P", "ImpQ"), ("Q", "ImpP")], &["P", "Q", "ImpP", "ImpQ"]),
            ("three", &[("P", "ImpQ"), ("Q", "ImpR"), ("R", "ImpP")], &["P", "Q", "R"]),
            ("extra", &[("P", "ImpQS"), ("Q", "ImpP")], &["P", "Q"]),
        ];
        for (tag, swaps, members) in scenarios {
            let saved: Vec<(PathBuf, Vec<u8>)> =
                swaps.iter().map(|(t, _)| (path(t), fs::read(path(t)).unwrap())).collect();
            let sources: Vec<Vec<u8>> = swaps.iter().map(|(_, src)| fs::read(path(src)).unwrap()).collect();
            for ((t, _), bytes) in swaps.iter().zip(&sources) {
                fs::write(path(t), bytes)?;
            }
            let store = TurboStore::open(Some(&dir.join(format!("store_{tag}"))))?;
            let forward: Vec<&str> = members.to_vec();
            let backward: Vec<&str> = members.iter().rev().copied().collect();
            for order in [forward, backward] {
                let mut shared = ReplayLookupBatchCache::new(&store, &cfg, &lp);
                for m in &order {
                    let err = shared.compute_env_digest_with_binds_policy(&cfg, &path(m), false);
                    assert!(err.is_err(), "{tag}: Cy.{m} (shared batch, order {order:?})");
                    let mut fresh = ReplayLookupBatchCache::new(&store, &cfg, &lp);
                    assert!(fresh.compute_env_digest_with_binds_policy(&cfg, &path(m), true).is_err(), "{tag}: Cy.{m}");
                }
            }
            let entries = members
                .iter()
                .map(|m| AuthorityEntry {
                    module_name: format!("Cy.{m}"),
                    artifact_digest: compute_replayed_olean_ilean_digest(&path(m)).unwrap(),
                    environment_digest: "ab".repeat(32),
                    policy_digest: None,
                })
                .collect();
            let mut dst = TurboStore::open(Some(&dir.join(format!("dst_{tag}"))))?;
            let report = import_bundle(&mut dst, &cfg, &bundle_of(&cfg, entries), &pubkey(SK_A))?;
            assert_eq!(report.unresolved, members.len(), "{tag}: {report:?}");
            assert_eq!(row_counts(&dst), (0, 0), "{tag}");
            for (p, bytes) in saved {
                fs::write(p, bytes)?;
            }
        }
        // The diamond `Top -> {Left, Right} -> S` shares `S` without being a cycle.
        let src = TurboStore::open(Some(&dir.join("store_diamond")))?;
        seed_lib_rows(&src, &cfg, &proj, "Cy", &["S", "Left", "Right", "Top"])?;
        let bundle = export_bundle(&src, &cfg, "Cy.S,Cy.Left,Cy.Right,Cy.Top", SK_A)?;
        let mut dst = TurboStore::open(Some(&dir.join("dst_diamond")))?;
        let report = import_bundle(&mut dst, &cfg, &bundle, &pubkey(SK_A))?;
        assert_eq!((report.verified_inserted, report.audit_verified_inserted), (4, 4), "{report:?}");
        assert_eq!(hits_as(&dst, &cfg, &path("Top"), "Cy.Top"), (true, true));
        Ok(())
    }

    /// H-C3a-04: the bundle is a bounded, regular, stable file, and format limits hold before
    /// the signature is checked.
    #[test]
    fn authority_bundle_input_is_bounded_regular_and_stable() -> Result<()> {
        use crate::zygote::digest_test_hooks;
        let dir = tmp_dir("input");
        let header = AuthorityHeader {
            format: AUTHORITY_BUNDLE_FORMAT.into(),
            toolchain_hash: "ab".repeat(20),
            replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
            verifier_digest: crate::zygote::zygote_verifier_digest(&"ab".repeat(20)),
            exporter_bin_digest: String::new(),
            created: 1,
        };
        let entry = |m: String| AuthorityEntry {
            module_name: m,
            artifact_digest: "11".repeat(32),
            environment_digest: "22".repeat(32),
            policy_digest: None,
        };
        let good = sign_bundle(header.clone(), vec![entry("A.B".into())], SK_A)?;
        let file = dir.join("good.json");
        fs::write(&file, serde_json::to_vec(&good)?)?;
        assert_eq!(read_bundle_file(&file)?.entries, good.entries);
        let err = |p: &Path| format!("{:#}", read_bundle_file(p).expect_err("must refuse"));
        // Size: one byte over the limit is refused before reading; exactly the limit is read
        // (and then fails to parse).
        let big = dir.join("big.json");
        let f = fs::File::create(&big)?;
        f.set_len(MAX_BUNDLE_BYTES + 1)?;
        assert!(err(&big).contains("above the limit"), "{}", err(&big));
        f.set_len(MAX_BUNDLE_BYTES)?;
        assert!(err(&big).contains("Malformed"), "{}", err(&big));
        fs::remove_file(&big)?;
        // Non-regular inputs: directory, FIFO, symlink to a valid bundle.
        let fifo = dir.join("fifo");
        let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes())?;
        assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
        let link = dir.join("link.json");
        std::os::unix::fs::symlink(&file, &link)?;
        for p in [dir.clone(), fifo, link] {
            assert!(err(&p).contains("not a readable regular file"), "{}: {}", p.display(), err(&p));
        }
        // Input that grows while it is read.
        let f2 = file.clone();
        digest_test_hooks::set("authority_bundle_read", move || {
            use std::io::Write;
            fs::OpenOptions::new().append(true).open(&f2).unwrap().write_all(b" ").unwrap();
        });
        let changed = err(&file);
        digest_test_hooks::clear();
        assert!(changed.contains("changed while it was read"), "{changed}");
        // Format limits: entry count, module name and header field length.
        let many = AuthorityBundle {
            entries: (0..=MAX_BUNDLE_ENTRIES).map(|i| entry(format!("M{i}"))).collect(),
            ..good.clone()
        };
        let long_name = sign_bundle(header.clone(), vec![entry("M".repeat(MAX_BUNDLE_FIELD_BYTES + 1))], SK_A)?;
        let mut long_header = good.clone();
        long_header.header.exporter_bin_digest = "0".repeat(MAX_BUNDLE_FIELD_BYTES + 1);
        for (tag, b) in [("entries", &many), ("name", &long_name), ("header", &long_header)] {
            let e = format!("{:#}", verify_bundle(b, &pubkey(SK_A)).expect_err(tag));
            assert!(e.contains("above"), "{tag}: {e}");
        }
        let long_file = dir.join("long.json");
        fs::write(&long_file, serde_json::to_vec(&long_name)?)?;
        assert!(err(&long_file).contains("above"), "{}", err(&long_file));
        fs::remove_dir_all(&dir)?;
        Ok(())
    }

    /// H-C3a-05: export stages through an exclusively created temp file in the target directory.
    #[test]
    fn authority_export_staging_is_exclusive_and_atomic() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let dir = tmp_dir("export");
        let out = dir.join("bundle.json");
        // Deterministic staging names: `.bundle.json.<pid>.<attempt>.0.tmp`.
        crate::db::STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = Some(0));
        let staged = |attempt: u32| dir.join(format!(".bundle.json.{}.{attempt}.0.tmp", std::process::id()));
        fs::write(staged(0), b"keep")?;
        let victim = dir.join("victim");
        fs::write(&victim, b"victim")?;
        std::os::unix::fs::symlink(&victim, staged(1))?;
        let res = write_atomic(&out, b"one");
        crate::db::STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = None);
        res?;
        assert_eq!(fs::read(&out)?, b"one");
        assert_eq!(fs::metadata(&out)?.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(staged(0))?, b"keep", "pre-existing staging file untouched");
        assert!(fs::symlink_metadata(staged(1))?.file_type().is_symlink());
        assert_eq!(fs::read(&victim)?, b"victim", "symlinked staging name never written through");
        assert!(!staged(2).exists());
        // Concurrent exports never share a staging file: the result is one complete payload.
        let payloads: Vec<Vec<u8>> = (0..8u8).map(|i| vec![b'a' + i; 256 * 1024]).collect();
        std::thread::scope(|s| {
            for p in &payloads {
                let out = &out;
                s.spawn(move || write_atomic(out, p).unwrap());
            }
        });
        assert!(payloads.contains(&fs::read(&out)?));
        let leftovers = |prefix: &str| {
            fs::read_dir(&dir)
                .unwrap()
                .filter_map(|e| e.ok())
                .filter(|e| e.file_name().to_string_lossy().starts_with(prefix))
                .count()
        };
        assert_eq!(leftovers(".bundle.json."), 2, "only the two pre-existing staging entries remain");
        // A failed publication (destination is a directory) cleans up and changes nothing.
        let sub = dir.join("sub");
        fs::create_dir(&sub)?;
        fs::write(sub.join("inner"), b"inner")?;
        assert!(write_atomic(&sub, b"two").is_err());
        assert_eq!(fs::read(sub.join("inner"))?, b"inner");
        assert_eq!(leftovers(".sub."), 0);
        // An unwritable directory preserves the existing bundle.
        if unsafe { libc::geteuid() } != 0 {
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o500))?;
            let res = write_atomic(&out, b"three");
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))?;
            assert!(res.is_err());
            assert!(payloads.contains(&fs::read(&out)?));
        }
        fs::remove_dir_all(&dir)?;
        Ok(())
    }

    /// H-C3a-06: an import publishes every accepted row or none, and reports what it wrote.
    #[test]
    fn authority_import_publishes_all_rows_or_none() -> Result<()> {
        use crate::db::{AuthorityInstallFault, AUTHORITY_INSTALL_FAULT};
        let Some(fx) = fixture("txn") else { return Ok(()) };
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_dst")))?;
        let pk = pubkey(SK_A);
        let mut with_fault = |f: AuthorityInstallFault| {
            AUTHORITY_INSTALL_FAULT.with(|c| c.set(Some(f)));
            let res = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk);
            AUTHORITY_INSTALL_FAULT.with(|c| c.set(None));
            res
        };
        // Interrupted mixed replay/audit publication (rows: Leaf replay, Leaf audit, Top replay,
        // Top audit): nothing stays installed.
        for after in [1, 3] {
            assert!(with_fault(AuthorityInstallFault::FailAfter(after)).is_err());
        }
        // A declined write is reported as such, not as inserted.
        let declined = with_fault(AuthorityInstallFault::Decline)?;
        assert_eq!(declined, ImportReport { entries: 4, declined: 4, ..Default::default() });
        assert_eq!(row_counts(&dst), (0, 0));
        assert_eq!(hits(&dst, &fx.cfg, &fx.proj, "Leaf"), (false, false));
        // Success, and an identical re-import, report the rows actually written.
        let full = ImportReport { entries: 4, verified_inserted: 2, audit_verified_inserted: 2, ..Default::default() };
        assert_eq!(import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk)?, full);
        assert_eq!(import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk)?, full);
        assert_eq!(row_counts(&dst), (2, 2));
        Ok(())
    }

    /// H-C4a: a bundle carries the exporter's verifier digest. A build with the same verifier
    /// (any other Rust code) imports it in full; a build whose verifier sources or protocol
    /// versions differ refuses it, in either direction.
    #[test]
    fn authority_bundle_imports_across_builds_with_equal_verifier_digest_only() -> Result<()> {
        use crate::zygote::{
            verifier_modules_with_edit, with_simulated_verifier, VERIFIER_VERSIONS as V,
            ZYGOTE_EMBEDDED_MODULES as MODS,
        };
        let Some(fx) = fixture("verifier") else { return Ok(()) };
        let pk = pubkey(SK_A);
        assert_eq!(fx.bundle.header.verifier_digest, crate::zygote::zygote_verifier_digest(&fx.cfg.lean_githash));
        let edited = verifier_modules_with_edit(MODS.len() - 1, "\n-- edited\n");
        let bumped = (V.0, V.1, V.2 + 1);
        // Refused by builds with another verifier: nothing installed.
        for (tag, versions, mods) in [("source", V, edited.as_slice()), ("version", bumped, MODS)] {
            let mut dst = TurboStore::open(Some(&fx.dir.join(format!("store_{tag}"))))?;
            let err = with_simulated_verifier(versions, mods, || import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk))
                .expect_err(tag);
            assert!(format!("{err:#}").contains("verifier"), "{tag}: {err:#}");
            assert_eq!(row_counts(&dst), (0, 0), "{tag}");
        }
        // Accepted by another build with the same verifier, whose lookups then hit.
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_same")))?;
        let (report, after) = with_simulated_verifier(V, &MODS.to_vec(), || {
            let r = import_bundle(&mut dst, &fx.cfg, &fx.bundle, &pk);
            (r, (hits(&dst, &fx.cfg, &fx.proj, "Leaf"), hits(&dst, &fx.cfg, &fx.proj, "Top")))
        });
        assert_eq!((report?.verified_inserted, after), (2, ((true, true), (true, true))));
        // A bundle exported by a build with an edited verifier is refused here.
        let src = TurboStore::open(Some(&fx.dir.join("store_src_edited")))?;
        let foreign = with_simulated_verifier(V, &edited, || -> Result<AuthorityBundle> {
            seed_rows(&src, &fx.cfg, &fx.proj)?;
            export_bundle(&src, &fx.cfg, "all", SK_A)
        })?;
        assert_eq!(foreign.entries.len(), 4);
        assert_ne!(foreign.header.verifier_digest, fx.bundle.header.verifier_digest);
        let mut dst = TurboStore::open(Some(&fx.dir.join("store_foreign")))?;
        assert!(import_bundle(&mut dst, &fx.cfg, &foreign, &pk).is_err());
        assert_eq!(row_counts(&dst), (0, 0));
        // That store's rows are not authority for this build either.
        assert_eq!(hits(&src, &fx.cfg, &fx.proj, "Top"), (false, false));
        assert!(export_bundle(&src, &fx.cfg, "all", SK_A)?.entries.is_empty());
        Ok(())
    }

    /// The EXP-C03 "729 gap": a same-binary resume of an interrupted CoW pool gate. The gate
    /// records replay rows slice by slice (heaviest, i.e. top-most, modules first) and audit rows
    /// only after every module replayed. Interrupted in between, policy-audited modules hold a
    /// replay row and no audit row. Their replay rows verify (an environment digest folds
    /// dependency bytes, never dependency rows), so the resumed gate only audits them; changed
    /// bytes still reuse nothing.
    #[test]
    fn pool_gate_resume_reuses_replay_rows_of_interrupted_run() -> Result<()> {
        use crate::zygote::{
            materialize_bound_audit_closure, plan_pool_gate_authority, record_snapshot_modules_in_store,
            PoolGatePlan,
        };
        let Some((fx, other_leaf)) = chain_fixture("resume") else { return Ok(()) };
        let (cfg, proj) = (&fx.cfg, &fx.proj);
        let (lp, _) = try_build_lean_search_path(cfg, false)?;
        let names: Vec<String> = ["Leaf", "Mid", "Top"].iter().map(|m| format!("Ch.{m}")).collect();
        // `Ch.Leaf` stands for a pinned dependency (replay only); `Mid` and `Top` need audits.
        let needs_audit: std::collections::BTreeSet<String> = names[1..].iter().cloned().collect();
        let store = TurboStore::open(Some(&fx.dir.join("store_resume")))?;
        // Each gate run binds its own snapshot of the live closure and plans against it.
        let plan = |usable: bool| -> Result<PoolGatePlan> {
            let snap = materialize_bound_audit_closure(cfg, &names, &lp)?;
            plan_pool_gate_authority(&store, cfg, &snap, &lp, &needs_audit, usable, |_, _| false)
        };
        let s = |v: &[&str]| v.iter().map(|m| format!("Ch.{m}")).collect::<Vec<_>>();
        let cold = PoolGatePlan { pending: names.clone(), pending_audit: s(&["Mid", "Top"]), ..Default::default() };
        assert_eq!(plan(true)?, cold);
        // Interrupted run: slices `[Top]` then `[Mid]` replayed and recorded through the
        // snapshot recorder, then the process died (no `Leaf` row, no audit rows).
        let snap = materialize_bound_audit_closure(cfg, &names, &lp)?;
        for slice in [s(&["Top"]), s(&["Mid"])] {
            record_snapshot_modules_in_store(&store, cfg, &snap, &slice, &[], &lp, None)?;
        }
        drop(snap);
        assert_eq!(row_counts(&store), (2, 0));
        // Before the fix the gate asked audited modules for audit rows only: both rows unused.
        for m in ["Mid", "Top"] {
            assert_eq!(hits_as(&store, cfg, &olean_in(proj, "Ch", m), &format!("Ch.{m}")), (true, false), "{m}");
        }
        let resumed = PoolGatePlan {
            replay_rows_for_audit: 2,
            pending: s(&["Leaf"]),
            pending_audit: s(&["Mid", "Top"]),
            ..Default::default()
        };
        assert_eq!(plan(true)?, resumed);
        // Without usable audit rows (request policy differs from the store's), the same.
        assert_eq!(plan(false)?, resumed);
        // The resumed run completes: `Leaf` replayed, `Mid` and `Top` audited.
        let snap = materialize_bound_audit_closure(cfg, &names, &lp)?;
        record_snapshot_modules_in_store(&store, cfg, &snap, &s(&["Leaf"]), &s(&["Mid", "Top"]), &lp, None)?;
        drop(snap);
        assert_eq!(plan(true)?, PoolGatePlan { store_hits: 3, ..Default::default() });
        assert_eq!(plan(false)?, PoolGatePlan { store_hits: 1, replay_rows_for_audit: 2, pending_audit: s(&["Mid", "Top"]), ..Default::default() });
        // Other `Ch.Leaf` bytes: no row verifies for it or for its dependents.
        let leaf = olean_in(proj, "Ch", "Leaf");
        fs::write(&leaf, &other_leaf)?;
        assert_eq!(plan(true)?, cold);
        Ok(())
    }

    /// C04-01: pool-gate authority is established against the bound snapshot, never the live
    /// files. After the bind, live `Ch.Leaf` (a transitive dependency of `Mid` and `Top`) is
    /// replaced by bytes whose whole closure holds replay and audit authority: none of it reaches
    /// the snapshot, whose own bytes all still replay (and audit), and planning publishes nothing.
    #[test]
    fn pool_gate_authority_is_bound_to_the_snapshot_not_the_live_closure() -> Result<()> {
        use crate::zygote::{
            materialize_bound_audit_closure, plan_pool_gate_authority, record_snapshot_modules_in_store,
            PoolGatePlan,
        };
        let Some((fx, other_leaf)) = chain_fixture("snapbind") else { return Ok(()) };
        let (cfg, proj) = (&fx.cfg, &fx.proj);
        let (lp, _) = try_build_lean_search_path(cfg, false)?;
        let names: Vec<String> = ["Leaf", "Mid", "Top"].iter().map(|m| format!("Ch.{m}")).collect();
        let needs_audit: BTreeSet<String> = names[1..].iter().cloned().collect();
        let store = TurboStore::open(Some(&fx.dir.join("store_snapbind")))?;
        let plan = |snap: &crate::zygote::ClosureSnapshot| {
            plan_pool_gate_authority(&store, cfg, snap, &lp, &needs_audit, true, |_, _| false)
        };
        let leaf = olean_in(proj, "Ch", "Leaf");
        let orig_leaf = fs::read(&leaf)?;
        // Full authority for the closure with the other leaf.
        fs::write(&leaf, &other_leaf)?;
        let authorized = materialize_bound_audit_closure(cfg, &names, &lp)?;
        record_snapshot_modules_in_store(&store, cfg, &authorized, &names, &names[1..], &lp, None)?;
        let settled = PoolGatePlan { store_hits: 3, ..Default::default() };
        assert_eq!(plan(&authorized)?, settled);
        drop(authorized);
        // The snapshot binds the original bytes; then the live leaf becomes the authorized one.
        fs::write(&leaf, &orig_leaf)?;
        let snap = materialize_bound_audit_closure(cfg, &names, &lp)?;
        fs::write(&leaf, &other_leaf)?;
        for m in ["Leaf", "Mid", "Top"] {
            let live = hits_as(&store, cfg, &olean_in(proj, "Ch", m), &format!("Ch.{m}"));
            assert_eq!(live, (true, m != "Leaf"), "the live `Ch.{m}` holds authority");
        }
        let cold = PoolGatePlan { pending: names.clone(), pending_audit: names[1..].to_vec(), ..Default::default() };
        assert_eq!(plan(&snap)?, cold, "live authority must not settle other snapshot bytes");
        assert_eq!(row_counts(&store), (3, 2), "planning publishes no row");
        // Once the snapshot's own bytes passed and were recorded, they settle it.
        record_snapshot_modules_in_store(&store, cfg, &snap, &names, &names[1..], &lp, None)?;
        assert_eq!(plan(&snap)?, settled);
        Ok(())
    }

    /// C04-13: the end-to-end authority invariant, through a real pool gate: plan against the
    /// bound snapshot, then the kernel replay and `--audit-modules` workers record rows through
    /// the snapshot recorder (as `audit_cow_pool_closure_oleans`). After one dependency's bytes
    /// change (`In.Mid`, imported by `In.Top`), no row is reused for it or its dependent, locally
    /// or through a bundle: a bundle exported before the change grants a fresh store exactly the
    /// unchanged `In.Leaf` and `In.Side`, and the gate then verifies exactly `Mid` and `Top`.
    #[test]
    fn authority_invariant_end_to_end_through_a_real_pool_gate() -> Result<()> {
        use crate::zygote::{
            materialize_bound_audit_closure, plan_pool_gate_authority, replay_and_audit_on_bound_snapshot,
            snapshot_authority_recorder, PoolGatePlan,
        };
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = tmp_dir("invariant");
        let mods = |mid: &'static str| {
            [
                ("Leaf", "def leafVal : Nat := 1\ntheorem leafOk : leafVal = 1 := rfl\n"),
                ("Mid", mid),
                ("Side", "import In.Leaf\ntheorem sideOk : leafVal = 1 := leafOk\n"),
                ("Top", "import In.Mid\ntheorem topOk : midVal = midVal := rfl\n"),
            ]
        };
        let Some((proj, cfg)) = build_lib(&dir, "In", &mods("import In.Leaf\ndef midVal : Nat := leafVal + 1\n")) else {
            eprintln!("skipped: `lake` (Lean v4.36.0 toolchain) unavailable for the invariant fixture");
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        let (other, _) = build_lib(&dir.join("other"), "In", &mods("import In.Leaf\ndef midVal : Nat := leafVal + 2\n")).unwrap();
        let (lp, _) = try_build_lean_search_path(&cfg, false)?;
        let s = |v: &[&str]| v.iter().map(|m| format!("In.{m}")).collect::<Vec<_>>();
        let names = s(&["Leaf", "Mid", "Side", "Top"]);
        // Every module is a root-package module: all are policy-audited.
        let needs_audit: BTreeSet<String> = names.iter().cloned().collect();
        let sorted = |mut p: PoolGatePlan| {
            p.pending.sort();
            p.pending_audit.sort();
            p
        };
        let plan = |store: &TurboStore| -> Result<PoolGatePlan> {
            let snap = materialize_bound_audit_closure(&cfg, &names, &lp)?;
            Ok(sorted(plan_pool_gate_authority(store, &cfg, &snap, &lp, &needs_audit, true, |_, _| false)?))
        };
        // One gate run: plan on a fresh snapshot, then replay and audit what it left, recording.
        let gate = |store: &TurboStore| -> Result<PoolGatePlan> {
            let snap = materialize_bound_audit_closure(&cfg, &names, &lp)?;
            let p = plan_pool_gate_authority(store, &cfg, &snap, &lp, &needs_audit, true, |_, _| false)?;
            let mut record = snapshot_authority_recorder(store, &cfg, &snap, &lp, None)?;
            replay_and_audit_on_bound_snapshot(&store.root, &cfg, &snap, &p.pending, &p.pending_audit, 32, None, &mut record)?;
            Ok(sorted(p))
        };
        let settled = PoolGatePlan { store_hits: 4, ..Default::default() };
        let src = TurboStore::open(Some(&dir.join("store_src")))?;
        assert_eq!(gate(&src)?, PoolGatePlan { pending: names.clone(), pending_audit: names.clone(), ..Default::default() });
        assert_eq!(row_counts(&src), (4, 4));
        assert_eq!(plan(&src)?, settled);
        let bundle = export_bundle(&src, &cfg, "all", SK_A)?;
        assert_eq!(bundle.entries.len(), 8);

        // `In.Mid` changes bytes; `In.Top` keeps its own bytes but not its closure.
        let top_before = fs::read(olean_in(&proj, "In", "Top"))?;
        for ext in ["olean", "ilean"] {
            fs::copy(
                other.join(format!(".lake/build/lib/lean/In/Mid.{ext}")),
                proj.join(format!(".lake/build/lib/lean/In/Mid.{ext}")),
            )?;
        }
        assert_eq!(fs::read(olean_in(&proj, "In", "Top"))?, top_before);
        let changed = PoolGatePlan {
            store_hits: 2,
            pending: s(&["Mid", "Top"]),
            pending_audit: s(&["Mid", "Top"]),
            ..Default::default()
        };
        let granted = |store: &TurboStore| -> Vec<(&str, (bool, bool))> {
            ["Leaf", "Mid", "Side", "Top"]
                .into_iter()
                .map(|m| (m, hits_as(store, &cfg, &olean_in(&proj, "In", m), &format!("In.{m}"))))
                .collect()
        };
        let exactly_unchanged =
            vec![("Leaf", (true, true)), ("Mid", (false, false)), ("Side", (true, true)), ("Top", (false, false))];
        assert_eq!(plan(&src)?, changed, "no local row is reused for the changed module or its dependent");
        assert_eq!(granted(&src), exactly_unchanged);

        // The pre-change bundle in a fresh store grants exactly the unchanged modules.
        let mut dst = TurboStore::open(Some(&dir.join("store_dst")))?;
        let report = import_bundle(&mut dst, &cfg, &bundle, &pubkey(SK_A))?;
        assert_eq!(
            report,
            ImportReport {
                entries: 8,
                verified_inserted: 2,
                audit_verified_inserted: 2,
                digest_mismatch: 2,
                env_mismatch: 2,
                ..Default::default()
            }
        );
        assert_eq!(row_counts(&dst), (2, 2));
        assert_eq!(granted(&dst), exactly_unchanged);
        assert_eq!(plan(&dst)?, changed);
        // The gate verifies exactly the changed module and its dependent, then settles.
        assert_eq!(gate(&dst)?, changed);
        assert_eq!(plan(&dst)?, settled);
        assert_eq!(row_counts(&dst), (4, 4));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// C04-01 / review 3.1: the resumed (replay-row-reused) policy-audited module still runs the
    /// real `--audit-modules --skip-child-replay` worker on the snapshot: a disallowed axiom fails
    /// the gate and gains no audit row, while a clean module in the same position passes.
    #[test]
    fn pool_gate_resumed_replay_row_still_fails_policy_audit() -> Result<()> {
        use crate::zygote::{
            materialize_bound_audit_closure, plan_pool_gate_authority, record_snapshot_modules_in_store,
            replay_and_audit_on_bound_snapshot, snapshot_authority_recorder, PoolGatePlan,
        };
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = tmp_dir("policy_resume");
        let mods = [
            ("Base", "theorem pvBase : True := trivial\n"),
            ("Bad", "import Pv.Base\naxiom pvAx : 1 = 2\ntheorem pvBad : 1 = 2 := pvAx\n"),
            ("Good", "import Pv.Base\ntheorem pvGood : True := pvBase\n"),
        ];
        let Some((_proj, cfg)) = build_lib(&dir, "Pv", &mods) else {
            eprintln!("skipped: `lake` (Lean v4.36.0 toolchain) unavailable for the policy fixture");
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        let (lp, _) = try_build_lean_search_path(&cfg, false)?;
        let names: Vec<String> = mods.iter().map(|(m, _)| format!("Pv.{m}")).collect();
        let needs_audit: BTreeSet<String> = ["Pv.Bad", "Pv.Good"].iter().map(|m| m.to_string()).collect();
        let store = TurboStore::open(Some(&dir.join("store")))?;
        let snap = materialize_bound_audit_closure(&cfg, &names, &lp)?;
        // Interrupted run: every module replayed and recorded, the audit phase never ran.
        record_snapshot_modules_in_store(&store, &cfg, &snap, &names, &[], &lp, None)?;
        let plan = || plan_pool_gate_authority(&store, &cfg, &snap, &lp, &needs_audit, true, |_, _| false);
        let resumed = PoolGatePlan {
            store_hits: 1,
            replay_rows_for_audit: 2,
            pending_audit: vec!["Pv.Bad".into(), "Pv.Good".into()],
            ..Default::default()
        };
        assert_eq!(plan()?, resumed);
        let audit = |m: &str| {
            let mut record = snapshot_authority_recorder(&store, &cfg, &snap, &lp, None)?;
            replay_and_audit_on_bound_snapshot(&store.root, &cfg, &snap, &[], &[m.to_string()], 32, None, &mut record)
        };
        audit("Pv.Good")?;
        assert_eq!(row_counts(&store), (3, 1));
        let err = audit("Pv.Bad").expect_err("a disallowed axiom must fail the resumed module's audit");
        assert_eq!(row_counts(&store), (3, 1), "a failed audit records nothing: {err:#}");
        let still = PoolGatePlan {
            store_hits: 2,
            replay_rows_for_audit: 1,
            pending_audit: vec!["Pv.Bad".into()],
            ..Default::default()
        };
        assert_eq!(plan()?, still);
        drop(snap);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
