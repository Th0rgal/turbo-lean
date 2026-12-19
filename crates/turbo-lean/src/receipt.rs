//! Cryptographic Verification Receipts (`schema_version = 2` provenance-bound + legacy `schema_version = 1` verification).
//!
//! Provides sub-millisecond offline verification of `ci-verify` and `pr-verify` receipts
//! without opening SQLite (`state.db`), including BLAKE3 content addressing, keyed HMAC-BLAKE3
//! / Ed25519-domain-separated attestation helpers, and per-file `InterfaceHash` drift pinpointing.
//!
//! Declarative Lake file inputs (`input_dir` / `input_file`) are deliberately **not** mixed into
//! `interface_hash` or `per_file_interfaces`. Those are projections of the Lean sources alone --
//! the proof-irrelevant signature of each file -- and their one job is to be compared between two
//! revisions to pinpoint interface drift. Both sides of that comparison are read with the same
//! inputs on disk, so folding the input bytes in would move both and report nothing new, while
//! making an unchanged Lean interface look changed whenever a `.sol` file was touched.
//!
//! The receipt is still bound to the input bytes, through `action_key`:
//! `lake_build::update_with_lake_input_digests` folds the whole workspace's input digests into the
//! `build` and `ci-verify` action keys, and `compute_receipt_blake3` covers `action_key`. So a
//! receipt issued against one set of inputs cannot be presented for another.

use anyhow::{Context, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const CURRENT_RECEIPT_SCHEMA_VERSION: u32 = 2;

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct VerificationReceipt {
    pub schema_version: u32,
    pub mode: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_engine: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_toolchain: Option<String>,
    #[serde(default)]
    pub con_leche_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_leche_bin_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_bin_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub export_format: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exporter_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolved_closure_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ndjson_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub partition_count: Option<usize>,
    pub interface_hash: String,
    pub action_key: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub active_csimp_digest: Option<String>,
    /// Canonical BLAKE3 digest of the transitive compiled-import `@[csimp]` / `local csimp`
    /// posture (`G1` Stage B), bound into `receipt_blake3` when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transitive_csimp_posture_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement_diff: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement_diff_base_tree: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement_diff_head_tree: Option<String>,
    /// Base-pinned `[host_effects] trust_pure_elab` operator attestation patterns active during
    /// `pr-verify` (omitted when empty or under `--mode untrusted`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trust_pure_elab: Option<Vec<String>>,
    /// Human-readable provenance note recording that `trust_pure_elab` is a base-pinned operator
    /// attestation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trust_pure_elab_attestation: Option<String>,
    /// PR verification trust tier (`"docs_only"`, `"mechanical_only"`, or `"spec_or_tcb_delta"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trust_tier: Option<String>,
    /// Protected paths touched relative to `--base` when `[verify] protected_paths` was evaluated.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub touched_protected_paths: Option<Vec<String>>,
    /// Anti-slop warning flags emitted during PR verification (bound into `receipt_blake3`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slop_flags: Option<Vec<String>>,
    /// Whether the PR diff qualifies for fast-track auto-merge (bound into `receipt_blake3`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub auto_merge_eligible: Option<bool>,
    /// Elapsed wall-clock verification duration in milliseconds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elapsed_ms: Option<u64>,
    pub files_audited: usize,
    pub theorem_shards: usize,
    pub forbidden_constructs_found: usize,
    pub per_file_interfaces: BTreeMap<String, String>,
    pub receipt_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature_alg: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ed25519_pubkey: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ed25519_signature: Option<String>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ReceiptVerificationReport {
    pub status: String,
    pub schema_version: u32,
    pub mode: String,
    pub kernel_engine: Option<String>,
    pub lean_toolchain: Option<String>,
    pub con_leche_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_leche_bin_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_bin_digest: Option<String>,
    pub interface_hash: String,
    pub action_key: String,
    pub receipt_blake3: String,
    pub files_audited: usize,
    pub theorem_shards: usize,
    pub forbidden_constructs_found: usize,
    pub altered_files: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature_verified: Option<bool>,
}

#[inline(always)]
fn classify_receipt_str_field(val: Option<&str>) -> u8 {
    match val {
        None => 0,
        Some(s) if s.trim().is_empty() => 1,
        Some(_) => 2,
    }
}

#[inline(always)]
fn classify_receipt_engine_kind(
    raw: Option<&str>,
) -> (Option<crate::kernel::ResolvedKernelEngine>, u8) {
    match raw.and_then(|s| crate::kernel::ResolvedKernelEngine::parse_resolved(s).ok()) {
        Some(resolved @ crate::kernel::ResolvedKernelEngine::Standard) => (Some(resolved), 1),
        Some(resolved @ crate::kernel::ResolvedKernelEngine::ConLeche) => (Some(resolved), 2),
        Some(resolved @ crate::kernel::ResolvedKernelEngine::Both) => (Some(resolved), 3),
        Some(resolved @ crate::kernel::ResolvedKernelEngine::Alien) => (Some(resolved), 4),
        Some(resolved @ crate::kernel::ResolvedKernelEngine::BothAlien) => (Some(resolved), 5),
        None => (None, 0),
    }
}

fn validate_receipt_kernel_provenance(
    kernel_engine: &str,
    lean_toolchain: &str,
    con_leche_rev: Option<&str>,
) -> Result<()> {
    let (resolved_opt, engine_kind) = classify_receipt_engine_kind(Some(kernel_engine));
    let toolchain_state = classify_receipt_str_field(Some(lean_toolchain));
    let rev_state = classify_receipt_str_field(con_leche_rev);
    if crate::c_abi::verify_receipt_provenance(
        CURRENT_RECEIPT_SCHEMA_VERSION,
        true,
        engine_kind,
        toolchain_state,
        rev_state,
        true,
    ) {
        return Ok(());
    }
    let Some(resolved) = resolved_opt else {
        anyhow::bail!(
            "Receipt kernel provenance check FAILED: invalid `kernel_engine` `{}` (expected `standard`, `con-leche`, or `both`)",
            kernel_engine
        );
    };
    if toolchain_state != 2 {
        anyhow::bail!("Receipt kernel provenance check FAILED: `lean_toolchain` must be non-empty");
    }
    if engine_kind == 1 {
        anyhow::bail!(
            "Receipt kernel provenance check FAILED: `kernel_engine` is `standard` but `con_leche_rev` is set (`{}`)",
            con_leche_rev.unwrap_or_default()
        );
    }
    anyhow::bail!(
        "Receipt kernel provenance check FAILED: `kernel_engine` `{}` requires a non-empty `con_leche_rev`",
        resolved.as_str()
    )
}

#[allow(clippy::too_many_arguments)]
pub fn compute_receipt_blake3_v1(
    schema_version: u32,
    mode: &str,
    interface_hash: &str,
    action_key: &str,
    files_audited: usize,
    theorem_shards: usize,
    forbidden_constructs_found: usize,
    per_file_interfaces: &BTreeMap<String, String>,
) -> String {
    use std::fmt::Write;
    let mut hasher = blake3::Hasher::new();
    let mut header = String::with_capacity(256);
    let _ = writeln!(
        header,
        "turbo-lean-verification-receipt-v1\nschema_version:{}\nmode:{}\ninterface_hash:{}\naction_key:{}\nfiles_audited:{}\ntheorem_shards:{}\nforbidden_constructs_found:{}",
        schema_version,
        mode,
        interface_hash,
        action_key,
        files_audited,
        theorem_shards,
        forbidden_constructs_found
    );
    hasher.update(header.as_bytes());
    for (rel_path, file_ih) in per_file_interfaces {
        hasher.update(b"file:");
        hasher.update(rel_path.as_bytes());
        hasher.update(b"=");
        hasher.update(file_ih.as_bytes());
        hasher.update(b"\n");
    }
    hasher.finalize().to_hex().to_string()
}

#[allow(clippy::too_many_arguments)]
pub fn compute_receipt_blake3(
    schema_version: u32,
    mode: &str,
    kernel_engine: &str,
    lean_toolchain: &str,
    con_leche_rev: Option<&str>,
    active_csimp_digest: Option<&str>,
    interface_hash: &str,
    action_key: &str,
    files_audited: usize,
    theorem_shards: usize,
    forbidden_constructs_found: usize,
    per_file_interfaces: &BTreeMap<String, String>,
) -> String {
    use std::fmt::Write;
    let mut hasher = blake3::Hasher::new();
    let mut header = String::with_capacity(384);
    let _ = writeln!(
        header,
        "turbo-lean-verification-receipt-v2\nschema_version:{}\nmode:{}\nkernel_engine:{}:{}\nlean_toolchain:{}:{}\ninterface_hash:{}\naction_key:{}\nfiles_audited:{}\ntheorem_shards:{}\nforbidden_constructs_found:{}",
        schema_version,
        mode,
        kernel_engine.len(),
        kernel_engine,
        lean_toolchain.len(),
        lean_toolchain,
        interface_hash,
        action_key,
        files_audited,
        theorem_shards,
        forbidden_constructs_found
    );
    match con_leche_rev {
        None => {
            let _ = writeln!(header, "con_leche_rev:none");
        }
        Some(rev) => {
            let _ = writeln!(header, "con_leche_rev:some:{}:{}", rev.len(), rev);
        }
    }
    hasher.update(header.as_bytes());
    for (rel_path, file_ih) in per_file_interfaces {
        hasher.update(b"file:");
        hasher.update(rel_path.as_bytes());
        hasher.update(b"=");
        hasher.update(file_ih.as_bytes());
        hasher.update(b"\n");
    }
    bind_active_csimp_digest(hasher.finalize().to_hex().as_str(), active_csimp_digest)
}

/// Canonical active compiler-simplification policy and entries. Entries include the
/// theorem, source, and replacement identities (prefer content-bound identities).
/// Ordering and duplicate policy/entry observations do not affect the digest.
pub fn compute_active_csimp_digest(
    policy: &[String],
    entries: &[(String, String, String)],
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-active-csimp-v1\n");
    let mut field = |s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    for pattern in policy
        .iter()
        .map(|p| p.trim())
        .filter(|p| !p.is_empty())
        .collect::<BTreeSet<_>>()
    {
        field("policy");
        field(pattern);
    }
    for (theorem, from, to) in entries.iter().collect::<BTreeSet<_>>() {
        field("entry");
        field(theorem);
        field(from);
        field(to);
    }
    h.finalize().to_hex().to_string()
}

fn bind_active_csimp_digest(legacy_hash: &str, digest: Option<&str>) -> String {
    let Some(digest) = digest else {
        return legacy_hash.to_owned();
    };
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-active-csimp-v1\n");
    for value in [legacy_hash, digest] {
        h.update(&(value.len() as u64).to_le_bytes());
        h.update(value.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn bind_transitive_csimp_posture_digest(base_hash: &str, posture_digest: Option<&str>) -> String {
    let Some(posture_digest) = posture_digest else {
        return base_hash.to_owned();
    };
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-transitive-csimp-posture-v1\n");
    for value in [base_hash, posture_digest] {
        h.update(&(value.len() as u64).to_le_bytes());
        h.update(value.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn bind_statement_diff_metadata(
    base_hash: &str,
    statement_diff: Option<&str>,
    base_tree: Option<&str>,
    head_tree: Option<&str>,
) -> String {
    if statement_diff.is_none() && base_tree.is_none() && head_tree.is_none() {
        return base_hash.to_owned();
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-statement-diff-v1\n");
    let mut field = |tag: &str, val: Option<&str>| {
        h.update(tag.as_bytes());
        match val {
            None => {
                h.update(b":none\n");
            }
            Some(s) => {
                h.update(b":some:");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
                h.update(b"\n");
            }
        }
    };
    field("base", Some(base_hash));
    field("statement_diff", statement_diff);
    field("statement_diff_base_tree", base_tree);
    field("statement_diff_head_tree", head_tree);
    h.finalize().to_hex().to_string()
}

pub const TRUST_PURE_ELAB_ATTESTATION_NOTE: &str =
    "base-pinned operator attestation ([host_effects] trust_pure_elab; disabled in --mode untrusted)";

fn bind_trust_pure_elab_metadata(
    base_hash: &str,
    patterns: Option<&[String]>,
    attestation: Option<&str>,
) -> String {
    let has_patterns = patterns.is_some_and(|p| !p.is_empty());
    if !has_patterns && attestation.is_none() {
        return base_hash.to_owned();
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-trust-pure-elab-v1\n");
    let field = |h: &mut blake3::Hasher, tag: &str, val: Option<&str>| {
        h.update(tag.as_bytes());
        match val {
            None => {
                h.update(b":none\n");
            }
            Some(s) => {
                h.update(b":some:");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
                h.update(b"\n");
            }
        }
    };
    field(&mut h, "base", Some(base_hash));
    if let Some(pats) = patterns {
        h.update(b"patterns:");
        h.update(&(pats.len() as u64).to_le_bytes());
        h.update(b"\n");
        for p in pats {
            field(&mut h, "pat", Some(p.as_str()));
        }
    } else {
        h.update(b"patterns:none\n");
    }
    field(&mut h, "attestation", attestation);
    h.finalize().to_hex().to_string()
}

fn bind_trust_tier_metadata(
    base_hash: &str,
    trust_tier: Option<&str>,
    touched_protected_paths: Option<&[String]>,
    elapsed_ms: Option<u64>,
    slop_flags: Option<&[String]>,
    auto_merge_eligible: Option<bool>,
) -> String {
    if trust_tier.is_none()
        && touched_protected_paths.is_none()
        && elapsed_ms.is_none()
        && slop_flags.is_none()
        && auto_merge_eligible.is_none()
    {
        return base_hash.to_owned();
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-trust-tier-v1\n");
    let field = |h: &mut blake3::Hasher, tag: &str, val: Option<&str>| {
        h.update(tag.as_bytes());
        match val {
            None => {
                h.update(b":none\n");
            }
            Some(s) => {
                h.update(b":some:");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
                h.update(b"\n");
            }
        }
    };
    field(&mut h, "base", Some(base_hash));
    field(&mut h, "trust_tier", trust_tier);
    if let Some(paths) = touched_protected_paths {
        h.update(b"touched_protected_paths:");
        h.update(&(paths.len() as u64).to_le_bytes());
        h.update(b"\n");
        for p in paths {
            field(&mut h, "path", Some(p.as_str()));
        }
    } else {
        h.update(b"touched_protected_paths:none\n");
    }
    match elapsed_ms {
        None => {
            h.update(b"elapsed_ms:none\n");
        }
        Some(ms) => {
            h.update(b"elapsed_ms:some:");
            h.update(&ms.to_le_bytes());
            h.update(b"\n");
        }
    }
    let v1_hash = h.finalize().to_hex().to_string();
    if slop_flags.is_none() && auto_merge_eligible.is_none() {
        return v1_hash;
    }
    let mut h2 = blake3::Hasher::new();
    h2.update(b"turbo-lean-receipt-anti-slop-v1\n");
    field(&mut h2, "base", Some(&v1_hash));
    if let Some(flags) = slop_flags {
        h2.update(b"slop_flags:");
        h2.update(&(flags.len() as u64).to_le_bytes());
        h2.update(b"\n");
        for f in flags {
            field(&mut h2, "flag", Some(f.as_str()));
        }
    } else {
        h2.update(b"slop_flags:none\n");
    }
    match auto_merge_eligible {
        None => {
            h2.update(b"auto_merge_eligible:none\n");
        }
        Some(true) => {
            h2.update(b"auto_merge_eligible:some:true\n");
        }
        Some(false) => {
            h2.update(b"auto_merge_eligible:some:false\n");
        }
    }
    h2.finalize().to_hex().to_string()
}

fn validate_trust_tier_fields(
    trust_tier: Option<&str>,
    touched_protected_paths: Option<&[String]>,
    slop_flags: Option<&[String]>,
    auto_merge_eligible: Option<bool>,
    label: &str,
) -> Result<()> {
    if let Some(tier) = trust_tier {
        anyhow::ensure!(
            tier == crate::cache_sync::TRUST_TIER_DOCS_ONLY
                || tier == crate::cache_sync::TRUST_TIER_MECHANICAL_ONLY
                || tier == crate::cache_sync::TRUST_TIER_SPEC_OR_TCB_DELTA,
            "{label} receipt check FAILED: invalid `trust_tier` `{tier}` (expected `docs_only`, `mechanical_only`, or `spec_or_tcb_delta`)"
        );
        if matches!(
            tier,
            crate::cache_sync::TRUST_TIER_DOCS_ONLY | crate::cache_sync::TRUST_TIER_MECHANICAL_ONLY
        ) && touched_protected_paths.is_some_and(|p| !p.is_empty())
        {
            anyhow::bail!(
                "{label} receipt check FAILED: `trust_tier` is `{tier}` but `touched_protected_paths` is non-empty"
            );
        }
        if tier != crate::cache_sync::TRUST_TIER_MECHANICAL_ONLY
            && slop_flags.is_some_and(|f| !f.is_empty())
        {
            anyhow::bail!(
                "{label} receipt check FAILED: `trust_tier` is `{tier}` but `slop_flags` is non-empty"
            );
        }
        if auto_merge_eligible == Some(true) && tier == crate::cache_sync::TRUST_TIER_SPEC_OR_TCB_DELTA {
            anyhow::bail!(
                "{label} receipt check FAILED: `auto_merge_eligible` cannot be `true` when `trust_tier` is `spec_or_tcb_delta`"
            );
        }
    }
    if auto_merge_eligible == Some(true) && slop_flags.is_some_and(|f| !f.is_empty()) {
        anyhow::bail!(
            "{label} receipt check FAILED: `auto_merge_eligible` cannot be `true` when `slop_flags` is non-empty"
        );
    }
    Ok(())
}

fn bind_con_leche_bin_digest(base_hash: &str, bin_digest: Option<&str>) -> String {
    let Some(digest) = bin_digest else {
        return base_hash.to_owned();
    };
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-con-leche-bin-digest-v1\n");
    for value in [base_hash, digest] {
        h.update(&(value.len() as u64).to_le_bytes());
        h.update(value.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn bind_alien_provenance_hash(base_hash: &str, rev: Option<&str>, bin_digest: Option<&str>) -> String {
    if rev.is_none() && bin_digest.is_none() { return base_hash.to_owned(); }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-receipt-alien-provenance-v1\n");
    for v in [base_hash, rev.unwrap_or(""), bin_digest.unwrap_or("")] {
        h.update(&(v.len() as u64).to_le_bytes());
        h.update(v.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

impl VerificationReceipt {
    fn has_export(&self) -> bool {
        self.export_format.is_some() || self.exporter_digest.is_some() || self.resolved_closure_digest.is_some()
            || self.ndjson_digest.is_some() || self.partition_count.is_some()
    }

    fn bind_export_hash(&self, base: String) -> String {
        if !self.has_export() { return base; }
        let payload = ("alien-export-v1", base, &self.export_format, &self.exporter_digest,
            &self.resolved_closure_digest, &self.ndjson_digest, self.partition_count);
        blake3::hash(&serde_json::to_vec(&payload).unwrap()).to_hex().to_string()
    }

    fn base_receipt_hash_with_csimp(
        &self,
        active_csimp_digest: Option<&str>,
        transitive_csimp_posture_digest: Option<&str>,
    ) -> String {
        let with_active = match self.schema_version {
            1 => bind_active_csimp_digest(
                &compute_receipt_blake3_v1(
                    self.schema_version,
                    &self.mode,
                    &self.interface_hash,
                    &self.action_key,
                    self.files_audited,
                    self.theorem_shards,
                    self.forbidden_constructs_found,
                    &self.per_file_interfaces,
                ),
                active_csimp_digest,
            ),
            _ => {
                let base = compute_receipt_blake3(
                    self.schema_version,
                    &self.mode,
                    self.kernel_engine.as_deref().unwrap_or_default(),
                    self.lean_toolchain.as_deref().unwrap_or_default(),
                    self.con_leche_rev.as_deref(),
                    active_csimp_digest,
                    &self.interface_hash,
                    &self.action_key,
                    self.files_audited,
                    self.theorem_shards,
                    self.forbidden_constructs_found,
                    &self.per_file_interfaces,
                );
                let with_cl = bind_con_leche_bin_digest(&base, self.con_leche_bin_digest.as_deref());
                self.bind_export_hash(bind_alien_provenance_hash(&with_cl, self.alien_rev.as_deref(), self.alien_bin_digest.as_deref()))
            }
        };
        bind_transitive_csimp_posture_digest(&with_active, transitive_csimp_posture_digest)
    }

    pub fn bind_alien_provenance(&mut self, alien_rev: Option<&str>, alien_bin_digest: Option<&str>, export: Option<&crate::kernel::ExportProvenance>) {
        if alien_rev.is_none() && alien_bin_digest.is_none() { return; }
        self.alien_rev = alien_rev.map(String::from);
        self.alien_bin_digest = alien_bin_digest.map(String::from);
        self.export_format = export.map(|_| crate::kernel::ALIEN_EXPORT_FORMAT.to_owned());
        self.exporter_digest = export.map(|info| info.exporter_digest.clone());
        self.resolved_closure_digest = export.map(|info| info.resolved_closure_digest.clone());
        self.ndjson_digest = export.map(|info| info.ndjson_digest.clone());
        self.partition_count = export.map(|info| info.partition_count);
        self.receipt_blake3 = self.base_receipt_hash_with_csimp(
            self.active_csimp_digest.as_deref(),
            self.transitive_csimp_posture_digest.as_deref(),
        );
        if let Some(sk) = resolve_ed25519_signing_key() { attach_ed25519_signature(self, &sk); }
    }

    /// Bind observed entries before signing. A changed digest invalidates any old
    /// signature, so the caller must sign the updated receipt again.
    pub fn bind_active_csimp(
        &mut self,
        policy: &[String],
        entries: &[(String, String, String)],
    ) -> Result<()> {
        let posture = self.transitive_csimp_posture_digest.clone();
        self.bind_active_csimp_with_posture(policy, entries, posture.as_deref())
    }

    /// Bind both active allowlist/entries and a transitive compiled-import `csimp` posture digest
    /// (`G1` Stage B) into `receipt_blake3` before signing.
    pub fn bind_active_csimp_with_posture(
        &mut self,
        policy: &[String],
        entries: &[(String, String, String)],
        transitive_posture_digest: Option<&str>,
    ) -> Result<()> {
        verify_single_receipt_integrity_and_provenance(self, "Cryptographic")?;
        let norm_posture = match transitive_posture_digest {
            Some(raw) => Some(crate::kernel::validate_transitive_csimp_posture_digest(raw)?.to_string()),
            None => None,
        };
        let digest = compute_active_csimp_digest(policy, entries);
        let csimp_bound = self.base_receipt_hash_with_csimp(Some(&digest), norm_posture.as_deref());
        let stmt_bound = bind_statement_diff_metadata(
            &csimp_bound,
            self.statement_diff.as_deref(),
            self.statement_diff_base_tree.as_deref(),
            self.statement_diff_head_tree.as_deref(),
        );
        let pure_bound = bind_trust_pure_elab_metadata(
            &stmt_bound,
            self.trust_pure_elab.as_deref(),
            self.trust_pure_elab_attestation.as_deref(),
        );
        self.receipt_blake3 = bind_trust_tier_metadata(
            &pure_bound,
            self.trust_tier.as_deref(),
            self.touched_protected_paths.as_deref(),
            self.elapsed_ms,
            self.slop_flags.as_deref(),
            self.auto_merge_eligible,
        );
        self.active_csimp_digest = Some(digest);
        self.transitive_csimp_posture_digest = norm_posture;
        self.signature_alg = None;
        self.ed25519_pubkey = None;
        self.ed25519_signature = None;
        Ok(())
    }

    /// Bind a transitive compiled-import `csimp` posture digest (`G1` Stage B) into `receipt_blake3`
    /// before signing.
    pub fn bind_transitive_csimp_posture(&mut self, posture_digest: &str) -> Result<()> {
        verify_single_receipt_integrity_and_provenance(self, "Cryptographic")?;
        let norm_posture =
            crate::kernel::validate_transitive_csimp_posture_digest(posture_digest)?.to_string();
        let csimp_bound = self.base_receipt_hash_with_csimp(
            self.active_csimp_digest.as_deref(),
            Some(norm_posture.as_str()),
        );
        let stmt_bound = bind_statement_diff_metadata(
            &csimp_bound,
            self.statement_diff.as_deref(),
            self.statement_diff_base_tree.as_deref(),
            self.statement_diff_head_tree.as_deref(),
        );
        let pure_bound = bind_trust_pure_elab_metadata(
            &stmt_bound,
            self.trust_pure_elab.as_deref(),
            self.trust_pure_elab_attestation.as_deref(),
        );
        self.receipt_blake3 = bind_trust_tier_metadata(
            &pure_bound,
            self.trust_tier.as_deref(),
            self.touched_protected_paths.as_deref(),
            self.elapsed_ms,
            self.slop_flags.as_deref(),
            self.auto_merge_eligible,
        );
        self.transitive_csimp_posture_digest = Some(norm_posture);
        self.signature_alg = None;
        self.ed25519_pubkey = None;
        self.ed25519_signature = None;
        Ok(())
    }

    /// Bind identical-statement-inputs fast-path metadata into the receipt hash before signing.
    pub fn bind_statement_diff(
        &mut self,
        statement_diff: String,
        base_tree: Option<String>,
        head_tree: Option<String>,
    ) -> Result<()> {
        verify_single_receipt_integrity_and_provenance(self, "Cryptographic")?;
        let base_hash = self.base_receipt_hash_with_csimp(
            self.active_csimp_digest.as_deref(),
            self.transitive_csimp_posture_digest.as_deref(),
        );
        let stmt_bound = bind_statement_diff_metadata(
            &base_hash,
            Some(statement_diff.as_str()),
            base_tree.as_deref(),
            head_tree.as_deref(),
        );
        let pure_bound = bind_trust_pure_elab_metadata(
            &stmt_bound,
            self.trust_pure_elab.as_deref(),
            self.trust_pure_elab_attestation.as_deref(),
        );
        self.receipt_blake3 = bind_trust_tier_metadata(
            &pure_bound,
            self.trust_tier.as_deref(),
            self.touched_protected_paths.as_deref(),
            self.elapsed_ms,
            self.slop_flags.as_deref(),
            self.auto_merge_eligible,
        );
        self.statement_diff = Some(statement_diff);
        self.statement_diff_base_tree = base_tree;
        self.statement_diff_head_tree = head_tree;
        self.signature_alg = None;
        self.ed25519_pubkey = None;
        self.ed25519_signature = None;
        Ok(())
    }

    /// Bind active base-pinned `[host_effects] trust_pure_elab` operator attestation patterns into
    /// the receipt hash before signing.
    pub fn bind_trust_pure_elab(&mut self, patterns: &[String]) -> Result<()> {
        let mut norm: Vec<String> = patterns
            .iter()
            .map(|p| p.trim().to_string())
            .filter(|p| !p.is_empty())
            .collect();
        norm.sort();
        norm.dedup();
        if norm.is_empty() {
            return Ok(());
        }
        verify_single_receipt_integrity_and_provenance(self, "Cryptographic")?;
        let base_hash = self.base_receipt_hash_with_csimp(
            self.active_csimp_digest.as_deref(),
            self.transitive_csimp_posture_digest.as_deref(),
        );
        let stmt_bound = bind_statement_diff_metadata(
            &base_hash,
            self.statement_diff.as_deref(),
            self.statement_diff_base_tree.as_deref(),
            self.statement_diff_head_tree.as_deref(),
        );
        let note = TRUST_PURE_ELAB_ATTESTATION_NOTE.to_string();
        let pure_bound = bind_trust_pure_elab_metadata(&stmt_bound, Some(&norm), Some(&note));
        self.receipt_blake3 = bind_trust_tier_metadata(
            &pure_bound,
            self.trust_tier.as_deref(),
            self.touched_protected_paths.as_deref(),
            self.elapsed_ms,
            self.slop_flags.as_deref(),
            self.auto_merge_eligible,
        );
        self.trust_pure_elab = Some(norm);
        self.trust_pure_elab_attestation = Some(note);
        self.signature_alg = None;
        self.ed25519_pubkey = None;
        self.ed25519_signature = None;
        Ok(())
    }

    /// Bind PR verification trust tier (`"docs_only"`, `"mechanical_only"`, or `"spec_or_tcb_delta"`),
    /// `touched_protected_paths`, `slop_flags`, `auto_merge_eligible`, and `elapsed_ms` into
    /// `receipt_blake3` before signing.
    pub fn bind_trust_tier(
        &mut self,
        trust_tier: String,
        mut touched_protected_paths: Vec<String>,
        mut slop_flags: Vec<String>,
        auto_merge_eligible: bool,
        elapsed_ms: u64,
    ) -> Result<()> {
        touched_protected_paths.sort();
        touched_protected_paths.dedup();
        slop_flags.sort();
        slop_flags.dedup();
        validate_trust_tier_fields(
            Some(trust_tier.as_str()),
            Some(&touched_protected_paths),
            Some(&slop_flags),
            Some(auto_merge_eligible),
            "Cryptographic",
        )?;
        verify_single_receipt_integrity_and_provenance(self, "Cryptographic")?;
        let base_hash = self.base_receipt_hash_with_csimp(
            self.active_csimp_digest.as_deref(),
            self.transitive_csimp_posture_digest.as_deref(),
        );
        let stmt_bound = bind_statement_diff_metadata(
            &base_hash,
            self.statement_diff.as_deref(),
            self.statement_diff_base_tree.as_deref(),
            self.statement_diff_head_tree.as_deref(),
        );
        let pure_bound = bind_trust_pure_elab_metadata(
            &stmt_bound,
            self.trust_pure_elab.as_deref(),
            self.trust_pure_elab_attestation.as_deref(),
        );
        self.receipt_blake3 = bind_trust_tier_metadata(
            &pure_bound,
            Some(trust_tier.as_str()),
            Some(&touched_protected_paths),
            Some(elapsed_ms),
            Some(&slop_flags),
            Some(auto_merge_eligible),
        );
        self.trust_tier = Some(trust_tier);
        self.touched_protected_paths = Some(touched_protected_paths);
        self.slop_flags = Some(slop_flags);
        self.auto_merge_eligible = Some(auto_merge_eligible);
        self.elapsed_ms = Some(elapsed_ms);
        self.signature_alg = None;
        self.ed25519_pubkey = None;
        self.ed25519_signature = None;
        Ok(())
    }
}

/// Compute a keyed HMAC-BLAKE3 authentication tag over `receipt_blake3`.
pub fn compute_receipt_hmac_blake3(key: &[u8; 32], receipt_blake3: &str) -> String {
    blake3::keyed_hash(key, receipt_blake3.as_bytes())
        .to_hex()
        .to_string()
}

use crate::pack::{decode_hex_fixed, encode_hex_bytes};

fn receipt_ed25519_signing_message(receipt_blake3: &str) -> Vec<u8> {
    let mut msg = Vec::with_capacity(32 + receipt_blake3.len());
    msg.extend_from_slice(b"turbo-lean-receipt-ed25519-v1\n");
    msg.extend_from_slice(receipt_blake3.as_bytes());
    msg
}

/// Resolve an optional 32-byte Ed25519 signing key from CLI flag or `TURBO_LEAN_RECEIPT_SIGNING_KEY`.
pub fn resolve_ed25519_signing_key_with_override(
    explicit_hex: Option<&str>,
) -> Result<Option<[u8; 32]>> {
    let env_val = std::env::var("TURBO_LEAN_RECEIPT_SIGNING_KEY").ok();
    let raw = match explicit_hex.or(env_val.as_deref()) {
        Some(v) if !v.trim().is_empty() => v.trim(),
        _ => return Ok(None),
    };
    let key = decode_hex_fixed::<32>(raw)
        .context("Invalid Ed25519 signing key: expected 64-character hex seed")?;
    Ok(Some(key))
}

pub fn resolve_ed25519_signing_key() -> Option<[u8; 32]> {
    resolve_ed25519_signing_key_with_override(None)
        .ok()
        .flatten()
}

pub fn ed25519_verifying_key_hex(signing_key_seed: &[u8; 32]) -> String {
    use ed25519_dalek::SigningKey;
    let sk = SigningKey::from_bytes(signing_key_seed);
    encode_hex_bytes(sk.verifying_key().as_bytes())
}

/// Produce a real Ed25519 (`ed25519-dalek`) attestation signature over `receipt_blake3`.
pub fn sign_receipt_ed25519(signing_key_seed: &[u8; 32], receipt_blake3: &str) -> String {
    use ed25519_dalek::{Signer, SigningKey};
    let sk = SigningKey::from_bytes(signing_key_seed);
    let msg = receipt_ed25519_signing_message(receipt_blake3);
    let sig = sk.sign(&msg);
    encode_hex_bytes(&sig.to_bytes())
}

/// Verify a real Ed25519 (`ed25519-dalek`) attestation signature over `receipt_blake3` using a 32-byte public key.
pub fn verify_receipt_ed25519_pubkey(
    pubkey_bytes: &[u8; 32],
    receipt_blake3: &str,
    signature_hex: &str,
) -> bool {
    use ed25519_dalek::{Signature, Verifier, VerifyingKey};
    let Ok(vk) = VerifyingKey::from_bytes(pubkey_bytes) else {
        return false;
    };
    let Ok(sig_bytes) = decode_hex_fixed::<64>(signature_hex) else {
        return false;
    };
    let sig = Signature::from_bytes(&sig_bytes);
    let msg = receipt_ed25519_signing_message(receipt_blake3);
    vk.verify(&msg, &sig).is_ok()
}

/// Verify an Ed25519 signature given the 32-byte signing seed (derives the public key and verifies).
pub fn verify_receipt_ed25519(
    signing_key_seed: &[u8; 32],
    receipt_blake3: &str,
    signature_hex: &str,
) -> bool {
    use ed25519_dalek::SigningKey;
    let vk = SigningKey::from_bytes(signing_key_seed).verifying_key();
    verify_receipt_ed25519_pubkey(vk.as_bytes(), receipt_blake3, signature_hex)
}

pub fn attach_ed25519_signature(receipt: &mut VerificationReceipt, signing_key_seed: &[u8; 32]) {
    let pub_hex = ed25519_verifying_key_hex(signing_key_seed);
    let sig_hex = sign_receipt_ed25519(signing_key_seed, &receipt.receipt_blake3);
    receipt.signature_alg = Some("ed25519-v1".to_string());
    receipt.ed25519_pubkey = Some(pub_hex);
    receipt.ed25519_signature = Some(sig_hex);
}

#[allow(clippy::too_many_arguments)]
pub fn build_verification_receipt_with_provenance(
    mode: &str,
    kernel_engine: &str,
    lean_toolchain: &str,
    con_leche_rev: Option<&str>,
    interface_hash: &str,
    action_key: &str,
    files_audited: usize,
    theorem_shards: usize,
    forbidden_constructs_found: usize,
    per_file_interfaces: BTreeMap<String, String>,
) -> VerificationReceipt {
    build_verification_receipt_with_full_provenance(
        mode,
        kernel_engine,
        lean_toolchain,
        con_leche_rev,
        None,
        interface_hash,
        action_key,
        files_audited,
        theorem_shards,
        forbidden_constructs_found,
        per_file_interfaces,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn build_verification_receipt_with_full_provenance(
    mode: &str,
    kernel_engine: &str,
    lean_toolchain: &str,
    con_leche_rev: Option<&str>,
    con_leche_bin_digest: Option<&str>,
    interface_hash: &str,
    action_key: &str,
    files_audited: usize,
    theorem_shards: usize,
    forbidden_constructs_found: usize,
    per_file_interfaces: BTreeMap<String, String>,
) -> VerificationReceipt {
    let schema_version = CURRENT_RECEIPT_SCHEMA_VERSION;
    let normalized_tc = crate::kernel::normalize_lean_toolchain(lean_toolchain);
    let csimp_policy = crate::splitter::normalized_policy_env_vec("TURBO_LEAN_ALLOWED_CSIMP");
    let active_csimp_digest =
        (!csimp_policy.is_empty()).then(|| compute_active_csimp_digest(&csimp_policy, &[]));
    let transitive_csimp_posture_digest = crate::splitter::active_transitive_csimp_posture_digest()
        .and_then(|d| {
            crate::kernel::validate_transitive_csimp_posture_digest(&d)
                .ok()
                .map(str::to_string)
        });
    let base_blake3 = compute_receipt_blake3(
        schema_version,
        mode,
        kernel_engine,
        &normalized_tc,
        con_leche_rev,
        active_csimp_digest.as_deref(),
        interface_hash,
        action_key,
        files_audited,
        theorem_shards,
        forbidden_constructs_found,
        &per_file_interfaces,
    );
    let with_bin = bind_con_leche_bin_digest(&base_blake3, con_leche_bin_digest);
    let receipt_blake3 =
        bind_transitive_csimp_posture_digest(&with_bin, transitive_csimp_posture_digest.as_deref());
    let mut rec = VerificationReceipt {
        schema_version,
        mode: mode.to_string(),
        kernel_engine: Some(kernel_engine.to_string()),
        lean_toolchain: Some(normalized_tc),
        con_leche_rev: con_leche_rev.map(String::from),
        con_leche_bin_digest: con_leche_bin_digest.map(String::from),
        alien_rev: None,
        alien_bin_digest: None,
        export_format: None,
        exporter_digest: None,
        resolved_closure_digest: None,
        ndjson_digest: None,
        partition_count: None,
        interface_hash: interface_hash.to_string(),
        action_key: action_key.to_string(),
        active_csimp_digest,
        transitive_csimp_posture_digest,
        statement_diff: None,
        statement_diff_base_tree: None,
        statement_diff_head_tree: None,
        trust_pure_elab: None,
        trust_pure_elab_attestation: None,
        trust_tier: None,
        touched_protected_paths: None,
        slop_flags: None,
        auto_merge_eligible: None,
        elapsed_ms: None,
        files_audited,
        theorem_shards,
        forbidden_constructs_found,
        per_file_interfaces,
        receipt_blake3,
        signature_alg: None,
        ed25519_pubkey: None,
        ed25519_signature: None,
    };
    if let Some(sk) = resolve_ed25519_signing_key() {
        attach_ed25519_signature(&mut rec, &sk);
    }
    rec
}

pub fn build_verification_receipt(
    mode: &str,
    interface_hash: &str,
    action_key: &str,
    files_audited: usize,
    theorem_shards: usize,
    forbidden_constructs_found: usize,
    per_file_interfaces: BTreeMap<String, String>,
) -> VerificationReceipt {
    build_verification_receipt_with_provenance(
        mode,
        "standard",
        "unknown",
        None,
        interface_hash,
        action_key,
        files_audited,
        theorem_shards,
        forbidden_constructs_found,
        per_file_interfaces,
    )
}

/// Write a [`VerificationReceipt`] to `receipt_path` if requested, optionally signing with `signing_key_hex`.
pub fn emit_verification_receipt_with_signing_key(
    receipt_path: Option<&Path>,
    receipt: &mut VerificationReceipt,
    signing_key_hex: Option<&str>,
) -> Result<()> {
    if let Some(sk) = resolve_ed25519_signing_key_with_override(signing_key_hex)? {
        attach_ed25519_signature(receipt, &sk);
    }
    if let Some(path) = receipt_path {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }
        fs::write(path, serde_json::to_vec_pretty(receipt)?)?;
    }
    Ok(())
}

/// Write a [`VerificationReceipt`] to `receipt_path` if requested.
pub fn emit_verification_receipt_if_requested(
    receipt_path: Option<&Path>,
    receipt: &VerificationReceipt,
) -> Result<()> {
    let mut cloned = receipt.clone();
    emit_verification_receipt_with_signing_key(receipt_path, &mut cloned, None)
}

pub fn verify_receipt_signature_policy(
    receipt: &VerificationReceipt,
    verify_pubkey_hex: Option<&str>,
    require_signature: bool,
) -> Result<Option<bool>> {
    let env_pk = std::env::var("TURBO_LEAN_RECEIPT_VERIFY_PUBKEY")
        .ok()
        .filter(|s| !s.trim().is_empty());
    let env_req = std::env::var("TURBO_LEAN_RECEIPT_REQUIRE_SIGNATURE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let eff_pk_hex = verify_pubkey_hex
        .filter(|s| !s.trim().is_empty())
        .or(env_pk.as_deref());
    let eff_require = require_signature || env_req || eff_pk_hex.is_some();

    let has_any_sig_field = receipt.signature_alg.is_some()
        || receipt.ed25519_pubkey.is_some()
        || receipt.ed25519_signature.is_some();

    if !has_any_sig_field {
        if eff_require {
            anyhow::bail!("Receipt Ed25519 signature required, but receipt is unsigned");
        }
        return Ok(None);
    }

    let alg = receipt.signature_alg.as_deref().unwrap_or("");
    if alg != "ed25519-v1" {
        anyhow::bail!(
            "Unsupported or mislabeled receipt signature_alg `{}` (expected `ed25519-v1`)",
            alg
        );
    }
    let sig_hex = receipt
        .ed25519_signature
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("Receipt missing ed25519_signature field"))?;
    let embedded_pk_opt = match receipt.ed25519_pubkey.as_deref() {
        Some(pk) => Some(
            decode_hex_fixed::<32>(pk).context("Invalid embedded ed25519_pubkey hex in receipt")?,
        ),
        None => None,
    };
    let pubkey_bytes = if let Some(exp_hex) = eff_pk_hex {
        let exp_bytes = decode_hex_fixed::<32>(exp_hex)
            .context("Invalid expected Ed25519 verify public key hex")?;
        if let Some(emb) = embedded_pk_opt {
            if emb != exp_bytes {
                anyhow::bail!("Receipt ed25519_pubkey does not match expected verify pubkey");
            }
        }
        exp_bytes
    } else if let Some(emb) = embedded_pk_opt {
        emb
    } else {
        anyhow::bail!("Receipt has signature but no ed25519_pubkey or --verify-pubkey");
    };

    if !verify_receipt_ed25519_pubkey(&pubkey_bytes, &receipt.receipt_blake3, sig_hex) {
        anyhow::bail!("Receipt Ed25519 signature verification FAILED");
    }
    Ok(Some(true))
}

pub fn verify_receipt_data(
    receipt: &VerificationReceipt,
    expected_interface_hash: Option<&str>,
    baseline: Option<&VerificationReceipt>,
) -> Result<Vec<String>> {
    verify_receipt_data_with_policy(receipt, expected_interface_hash, baseline, None, false)
        .map(|(altered, _)| altered)
}

fn verify_single_receipt_integrity_and_provenance(
    receipt: &VerificationReceipt,
    label: &str,
) -> Result<()> {
    let has_kernel_engine = receipt.kernel_engine.is_some();
    let (_, engine_kind) = classify_receipt_engine_kind(receipt.kernel_engine.as_deref());
    let toolchain_state = classify_receipt_str_field(receipt.lean_toolchain.as_deref());
    let rev_state = classify_receipt_str_field(receipt.con_leche_rev.as_deref());
    let bin_digest_state = classify_receipt_str_field(receipt.con_leche_bin_digest.as_deref());
    if receipt.schema_version == 1 && bin_digest_state != 0 {
        anyhow::bail!(
            "{label} receipt schema_version 1 cannot carry unauthenticated `con_leche_bin_digest`; use schema_version 2"
        );
    }
    if bin_digest_state == 1 {
        anyhow::bail!(
            "{label} receipt kernel provenance check FAILED: `con_leche_bin_digest` cannot be blank"
        );
    }
    if matches!(engine_kind, 1 | 4 | 5) && bin_digest_state != 0 {
        anyhow::bail!(
            "{label} receipt kernel provenance check FAILED: non-con-leche `kernel_engine` cannot carry `con_leche_bin_digest`"
        );
    }
    let (ar, ad) = (classify_receipt_str_field(receipt.alien_rev.as_deref()), classify_receipt_str_field(receipt.alien_bin_digest.as_deref()));
    anyhow::ensure!(receipt.schema_version != 1 || (ar == 0 && ad == 0), "{label} receipt v1 cannot carry alien provenance");
    if receipt.has_export() {
        anyhow::ensure!(matches!(engine_kind, 4 | 5) && receipt.schema_version == 2
            && receipt.export_format.as_deref() == Some(crate::kernel::ALIEN_EXPORT_FORMAT)
            && receipt.partition_count.is_some_and(|count| count > 0)
            && [&receipt.exporter_digest, &receipt.resolved_closure_digest, &receipt.ndjson_digest].iter()
                .all(|digest| digest.as_deref().is_some_and(|hex| blake3::Hash::from_hex(hex).is_ok())),
            "{label} receipt invalid alien export provenance");
    }
    anyhow::ensure!(ar != 1 && ad != 1, "{label} receipt `alien_rev`/`alien_bin_digest` cannot be blank");
    anyhow::ensure!(
        if matches!(engine_kind, 4 | 5) { ar == 2 && ad == 2 } else { ar == 0 && ad == 0 },
        "{label} receipt alien provenance mismatch for engine_kind={engine_kind}"
    );
    if let Some(ref posture) = receipt.transitive_csimp_posture_digest {
        crate::kernel::validate_transitive_csimp_posture_digest(posture).with_context(|| {
            format!("{label} receipt kernel provenance check FAILED: invalid `transitive_csimp_posture_digest`")
        })?;
    }
    let expected_blake3_opt = match receipt.schema_version {
        1 => Some(bind_active_csimp_digest(
            &compute_receipt_blake3_v1(
                receipt.schema_version,
                &receipt.mode,
                &receipt.interface_hash,
                &receipt.action_key,
                receipt.files_audited,
                receipt.theorem_shards,
                receipt.forbidden_constructs_found,
                &receipt.per_file_interfaces,
            ),
            receipt.active_csimp_digest.as_deref(),
        )),
        CURRENT_RECEIPT_SCHEMA_VERSION => receipt
            .kernel_engine
            .as_deref()
            .zip(receipt.lean_toolchain.as_deref())
            .map(|(ke, tc)| {
                let base = compute_receipt_blake3(
                    receipt.schema_version,
                    &receipt.mode,
                    ke,
                    tc,
                    receipt.con_leche_rev.as_deref(),
                    receipt.active_csimp_digest.as_deref(),
                    &receipt.interface_hash,
                    &receipt.action_key,
                    receipt.files_audited,
                    receipt.theorem_shards,
                    receipt.forbidden_constructs_found,
                    &receipt.per_file_interfaces,
                );
                let with_cl = bind_con_leche_bin_digest(&base, receipt.con_leche_bin_digest.as_deref());
                receipt.bind_export_hash(bind_alien_provenance_hash(&with_cl, receipt.alien_rev.as_deref(), receipt.alien_bin_digest.as_deref()))
            }),
        _ => None,
    }
    .map(|base_hash| {
        let posture_bound = bind_transitive_csimp_posture_digest(
            &base_hash,
            receipt.transitive_csimp_posture_digest.as_deref(),
        );
        let stmt_bound = bind_statement_diff_metadata(
            &posture_bound,
            receipt.statement_diff.as_deref(),
            receipt.statement_diff_base_tree.as_deref(),
            receipt.statement_diff_head_tree.as_deref(),
        );
        let pure_bound = bind_trust_pure_elab_metadata(
            &stmt_bound,
            receipt.trust_pure_elab.as_deref(),
            receipt.trust_pure_elab_attestation.as_deref(),
        );
        bind_trust_tier_metadata(
            &pure_bound,
            receipt.trust_tier.as_deref(),
            receipt.touched_protected_paths.as_deref(),
            receipt.elapsed_ms,
            receipt.slop_flags.as_deref(),
            receipt.auto_merge_eligible,
        )
    });
    let blake3_matches = expected_blake3_opt
        .as_deref()
        .is_some_and(|exp| receipt.receipt_blake3 == exp);

    if crate::c_abi::verify_receipt_provenance(
        receipt.schema_version,
        has_kernel_engine,
        engine_kind,
        toolchain_state,
        rev_state,
        blake3_matches,
    ) {
        validate_trust_tier_fields(
            receipt.trust_tier.as_deref(),
            receipt.touched_protected_paths.as_deref(),
            receipt.slop_flags.as_deref(),
            receipt.auto_merge_eligible,
            label,
        )?;
        return Ok(());
    }

    match receipt.schema_version {
        1 => {
            if has_kernel_engine || toolchain_state != 0 || rev_state != 0 {
                anyhow::bail!(
                    "{label} receipt schema_version 1 cannot carry unauthenticated kernel provenance fields (`kernel_engine`, `lean_toolchain`, or `con_leche_rev`); use schema_version 2"
                );
            }
            let expected_blake3 = expected_blake3_opt.unwrap_or_default();
            anyhow::bail!(
                "{label} receipt BLAKE3 integrity check FAILED: expected {}, got {}",
                expected_blake3,
                receipt.receipt_blake3
            )
        }
        CURRENT_RECEIPT_SCHEMA_VERSION => {
            let kernel_engine = receipt.kernel_engine.as_deref().ok_or_else(|| {
                anyhow::anyhow!(
                    "{label} receipt schema_version 2 missing required `kernel_engine` field"
                )
            })?;
            let lean_toolchain = receipt.lean_toolchain.as_deref().ok_or_else(|| {
                anyhow::anyhow!(
                    "{label} receipt schema_version 2 missing required `lean_toolchain` field"
                )
            })?;
            if !blake3_matches {
                let expected_blake3 = expected_blake3_opt.unwrap_or_default();
                anyhow::bail!(
                    "{label} receipt BLAKE3 integrity check FAILED: expected {}, got {}",
                    expected_blake3,
                    receipt.receipt_blake3
                );
            }
            validate_receipt_kernel_provenance(
                kernel_engine,
                lean_toolchain,
                receipt.con_leche_rev.as_deref(),
            )?;
            anyhow::bail!("{label} receipt kernel provenance admission rejected by Lean C-ABI gate")
        }
        other => {
            anyhow::bail!(
                "Unsupported {} receipt schema_version {} (expected 1 or 2)",
                label.to_ascii_lowercase(),
                other
            )
        }
    }
}

pub fn verify_receipt_data_with_policy(
    receipt: &VerificationReceipt,
    expected_interface_hash: Option<&str>,
    baseline: Option<&VerificationReceipt>,
    verify_pubkey_hex: Option<&str>,
    require_signature: bool,
) -> Result<(Vec<String>, Option<bool>)> {
    verify_single_receipt_integrity_and_provenance(receipt, "Cryptographic")?;
    let sig_verified =
        verify_receipt_signature_policy(receipt, verify_pubkey_hex, require_signature)?;
    if receipt.forbidden_constructs_found != 0 {
        anyhow::bail!(
            "Receipt certification gate FAILED: forbidden_constructs_found = {} (must be 0)",
            receipt.forbidden_constructs_found
        );
    }
    if let Some(exp_ih) = expected_interface_hash {
        if receipt.interface_hash != exp_ih {
            anyhow::bail!(
                "Project InterfaceHash mismatch: expected {}, got {}",
                exp_ih,
                receipt.interface_hash
            );
        }
    }
    let mut altered_files = Vec::new();
    if let Some(base) = baseline {
        verify_single_receipt_integrity_and_provenance(base, "Baseline")?;
        if base.forbidden_constructs_found != 0 {
            anyhow::bail!(
                "Baseline receipt certification gate FAILED: forbidden_constructs_found = {} (must be 0)",
                base.forbidden_constructs_found
            );
        }
        let mut all_paths: BTreeSet<&String> = receipt.per_file_interfaces.keys().collect();
        all_paths.extend(base.per_file_interfaces.keys());
        for path in all_paths {
            match (
                base.per_file_interfaces.get(path),
                receipt.per_file_interfaces.get(path),
            ) {
                (Some(b_ih), Some(r_ih)) if b_ih == r_ih => {}
                _ => altered_files.push(path.clone()),
            }
        }
        if !altered_files.is_empty() || receipt.interface_hash != base.interface_hash {
            anyhow::bail!(
                "Theorem interface drift detected against baseline receipt (altered files: {:?}, baseline interface_hash={}, current interface_hash={})",
                altered_files,
                base.interface_hash,
                receipt.interface_hash
            );
        }
    }
    Ok((altered_files, sig_verified))
}

/// Verify a receipt JSON file on disk and return a structured [`ReceiptVerificationReport`].
pub fn verify_receipt_file(
    receipt_path: &Path,
    expected_interface_hash: Option<&str>,
    baseline_receipt_path: Option<&Path>,
) -> Result<ReceiptVerificationReport> {
    verify_receipt_file_with_policy(
        receipt_path,
        expected_interface_hash,
        baseline_receipt_path,
        None,
        false,
    )
}

pub fn verify_receipt_file_with_policy(
    receipt_path: &Path,
    expected_interface_hash: Option<&str>,
    baseline_receipt_path: Option<&Path>,
    verify_pubkey_hex: Option<&str>,
    require_signature: bool,
) -> Result<ReceiptVerificationReport> {
    let raw = fs::read_to_string(receipt_path)
        .with_context(|| format!("Failed to read receipt {}", receipt_path.display()))?;
    let parsed: VerificationReceipt = serde_json::from_str(&raw)
        .with_context(|| format!("Invalid receipt JSON in {}", receipt_path.display()))?;

    let baseline_parsed: Option<VerificationReceipt> =
        if let Some(bp) = baseline_receipt_path {
            if bp == receipt_path {
                Some(parsed.clone())
            } else {
                let braw = fs::read_to_string(bp)
                    .with_context(|| format!("Failed to read baseline receipt {}", bp.display()))?;
                Some(serde_json::from_str(&braw).with_context(|| {
                    format!("Invalid baseline receipt JSON in {}", bp.display())
                })?)
            }
        } else {
            None
        };

    let (altered_files, signature_verified) = verify_receipt_data_with_policy(
        &parsed,
        expected_interface_hash,
        baseline_parsed.as_ref(),
        verify_pubkey_hex,
        require_signature,
    )?;

    Ok(ReceiptVerificationReport {
        status: "receipt_verified".to_string(),
        schema_version: parsed.schema_version,
        mode: parsed.mode,
        kernel_engine: parsed.kernel_engine,
        lean_toolchain: parsed.lean_toolchain,
        con_leche_rev: parsed.con_leche_rev,
        con_leche_bin_digest: parsed.con_leche_bin_digest,
        alien_rev: parsed.alien_rev,
        alien_bin_digest: parsed.alien_bin_digest,
        interface_hash: parsed.interface_hash,
        action_key: parsed.action_key,
        receipt_blake3: parsed.receipt_blake3,
        files_audited: parsed.files_audited,
        theorem_shards: parsed.theorem_shards,
        forbidden_constructs_found: parsed.forbidden_constructs_found,
        altered_files,
        signature_verified,
    })
}

// Check only caller-supplied expectations. Older receipts can have opaque keys.
fn check_expected_action_key(actual: &str, expected: &str) -> Result<()> {
    use crate::kernel::ResolvedKernelEngine;
    let hex = |s: &str, n| {
        s.len() == n && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    };
    // build_pr_verification_receipt includes the leading colon of ci_action_kernel_tag.
    let valid_pr = || {
        let (base, tag) = expected.strip_prefix("pr-verify:")?.split_once("::kernel:")?;
        let mut fields = tag.split(':');
        let raw = fields.next()?;
        let engine = ResolvedKernelEngine::parse_resolved(raw).ok()?;
        let (rev, digest) = (fields.next()?, fields.next()?);
        // Historical ConLeche keys predate the policy tag. Recognize them
        // without normalizing either key: the exact comparison below still
        // rejects any mismatch, including across old and new policies.
        let prefix = match fields.next()? {
            crate::kernel::CON_LECHE_ROOT_POLICY
                if matches!(engine, ResolvedKernelEngine::ConLeche | ResolvedKernelEngine::Both) =>
            {
                fields.next()?
            }
            field => field,
        };
        Some(
            !base.is_empty()
                && !base.starts_with('-')
                && !base.contains(':')
                && !base.contains(char::is_whitespace)
                && !base.contains(char::is_control)
                && raw == engine.as_str()
                && match engine {
                    ResolvedKernelEngine::Standard => rev == "none" && digest == "none",
                    _ => hex(rev, 40) && hex(digest, 64),
                }
                && hex(prefix, 16)
                && fields.next().is_none(),
        )
    };
    anyhow::ensure!(
        hex(expected, 64) || valid_pr() == Some(true),
        "Invalid --expected-action-key: expected a CI digest or pr-verify action key"
    );
    anyhow::ensure!(actual == expected, "Receipt action key mismatch");
    Ok(())
}

/// Execute `turbo-lean verify-receipt` without opening SQLite.
#[allow(clippy::too_many_arguments)]
pub fn run_verify_receipt_command(
    json: bool,
    receipt: Option<PathBuf>,
    receipt_flag: Option<PathBuf>,
    expected_interface_hash: Option<String>,
    expected_action_key: Option<String>,
    baseline_receipt: Option<PathBuf>,
    verify_pubkey: Option<String>,
    require_signature: bool,
) -> Result<()> {
    let receipt = receipt
        .or(receipt_flag)
        .context("Missing receipt file path (pass `<RECEIPT>` or `--receipt <RECEIPT>`)")?;
    let t0 = Instant::now();
    let report = verify_receipt_file_with_policy(
        &receipt,
        expected_interface_hash.as_deref(),
        baseline_receipt.as_deref(),
        verify_pubkey.as_deref(),
        require_signature,
    )?;

    if let Some(expected) = expected_action_key {
        check_expected_action_key(&report.action_key, &expected)?;
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    if json {
        let mut report_json = serde_json::json!({
            "status": report.status,
            "schema_version": report.schema_version,
            "mode": report.mode,
            "kernel_engine": report.kernel_engine,
            "lean_toolchain": report.lean_toolchain,
            "con_leche_rev": report.con_leche_rev,
            "interface_hash": report.interface_hash,
            "action_key": report.action_key,
            "receipt_blake3": report.receipt_blake3,
            "files_audited": report.files_audited,
            "theorem_shards": report.theorem_shards,
            "forbidden_constructs_found": report.forbidden_constructs_found,
            "altered_files": report.altered_files,
            "signature_verified": report.signature_verified,
            "elapsed_ms": (elapsed_ms * 1000.0).round() / 1000.0
        });
        if let Some(ref digest) = report.con_leche_bin_digest {
            if let Some(obj) = report_json.as_object_mut() {
                obj.insert(
                    "con_leche_bin_digest".to_string(),
                    serde_json::json!(digest),
                );
            }
        }
        println!("{}", serde_json::to_string_pretty(&report_json)?);
    } else {
        println!(
            "[turbo-lean] RECEIPT VERIFIED (schema=v{}, kernel={}, toolchain={}, receipt_blake3={}.., interface_hash={}.., {} files, {:.3} ms)",
            report.schema_version,
            report.kernel_engine.as_deref().unwrap_or("legacy-v1"),
            report.lean_toolchain.as_deref().unwrap_or("legacy-v1"),
            &report.receipt_blake3[..12.min(report.receipt_blake3.len())],
            &report.interface_hash[..12.min(report.interface_hash.len())],
            report.files_audited,
            elapsed_ms
        );
    }
    Ok(())
}

// --------------------------------------------------------------------------- Stage-4 Signed Receipt CAS (`/v1/cas/receipts/{key}`)

pub const STAGE4_RECEIPT_CAS_SCHEMA: u32 = 1;

/// Canonical JSON input hashed with BLAKE3 to produce `{key}` for `GET|PUT /v1/cas/receipts/{key}`.
/// Field declaration order matches `WIRE_CONTRACT.md` Section 2D:
/// `{"schema":1,"tool":...,"tool_version":...,"target_blake3":...,"policy_blake3":...}`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Stage4ReceiptKeyInput {
    pub schema: u32,
    pub tool: String,
    pub tool_version: String,
    pub target_blake3: String,
    pub policy_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Stage4SignedCasReceipt {
    pub schema: u32,
    pub receipt_key: String,
    pub status: String,
    pub created_at: i64,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verification_receipt_blake3: Option<String>,
    pub signer_pubkey_hex: String,
    pub signature_hex: String,
}

fn is_lower_hex_n(s: &str, len: usize) -> bool {
    s.len() == len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn compute_stage4_receipt_cas_key(input: &Stage4ReceiptKeyInput) -> Result<String> {
    anyhow::ensure!(
        input.schema == STAGE4_RECEIPT_CAS_SCHEMA,
        "Unsupported Stage-4 receipt key schema {}",
        input.schema
    );
    anyhow::ensure!(!input.tool.trim().is_empty(), "Stage-4 receipt `tool` must be non-empty");
    anyhow::ensure!(
        !input.tool_version.trim().is_empty(),
        "Stage-4 receipt `tool_version` must be non-empty"
    );
    let target = input.target_blake3.trim().to_ascii_lowercase();
    let policy = input.policy_blake3.trim().to_ascii_lowercase();
    anyhow::ensure!(
        is_lower_hex_n(&target, 64) && is_lower_hex_n(&policy, 64),
        "Stage-4 receipt `target_blake3` and `policy_blake3` must be 64-char hex BLAKE3 digests"
    );
    let canonical = Stage4ReceiptKeyInput {
        schema: STAGE4_RECEIPT_CAS_SCHEMA,
        tool: input.tool.trim().to_string(),
        tool_version: input.tool_version.trim().to_string(),
        target_blake3: target,
        policy_blake3: policy,
    };
    let json_bytes = serde_json::to_vec(&canonical)?;
    Ok(blake3::hash(&json_bytes).to_hex().to_string())
}

fn stage4_receipt_signing_digest(
    schema: u32,
    receipt_key: &str,
    status: &str,
    created_at: i64,
    summary: &str,
    verification_receipt_blake3: Option<&str>,
) -> [u8; 32] {
    fn hash_lp(h: &mut blake3::Hasher, s: &str) {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-stage4-cas-receipt-sig-v1\n");
    h.update(&schema.to_le_bytes());
    hash_lp(&mut h, receipt_key);
    hash_lp(&mut h, status);
    h.update(&created_at.to_le_bytes());
    hash_lp(&mut h, summary);
    match verification_receipt_blake3 {
        None => {
            h.update(&[0u8]);
        }
        Some(vr) => {
            h.update(&[1u8]);
            hash_lp(&mut h, vr);
        }
    }
    *h.finalize().as_bytes()
}

pub fn resolve_stage4_trusted_pubkey(explicit: Option<&str>) -> Result<String> {
    let raw = explicit
        .map(str::to_string)
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
                .ok()
                .filter(|s| !s.trim().is_empty())
        })
        .or_else(|| {
            std::env::var("LEAN_NATIVE_TRUSTED_PUBKEY")
                .ok()
                .filter(|s| !s.trim().is_empty())
        })
        .ok_or_else(|| {
            anyhow::anyhow!(
                "Stage-4 receipt CAS verification requires `TURBO_LEAN_PACK_TRUSTED_PUBKEY` (fail-closed)"
            )
        })?;
    let pk = raw.trim().to_ascii_lowercase();
    anyhow::ensure!(
        is_lower_hex_n(&pk, 64),
        "Invalid Stage-4 trusted Ed25519 public key (expected 64 hex chars)"
    );
    Ok(pk)
}

pub fn sign_stage4_cas_receipt(
    receipt_key: &str,
    status: &str,
    created_at: i64,
    summary: &str,
    verification_receipt_blake3: Option<&str>,
    signing_key_hex: &str,
) -> Result<Stage4SignedCasReceipt> {
    use ed25519_dalek::{Signer, SigningKey};
    let key_norm = receipt_key.trim().to_ascii_lowercase();
    anyhow::ensure!(
        is_lower_hex_n(&key_norm, 64),
        "Stage-4 `receipt_key` must be a 64-char hex BLAKE3 digest"
    );
    anyhow::ensure!(
        status == "pass",
        "Stage-4 signed receipt `status` must be `\"pass\"` (got `{status}`)"
    );
    let vr_norm = match verification_receipt_blake3 {
        Some(v) => {
            let n = v.trim().to_ascii_lowercase();
            anyhow::ensure!(
                is_lower_hex_n(&n, 64),
                "Stage-4 `verification_receipt_blake3` must be 64-char hex"
            );
            Some(n)
        }
        None => None,
    };
    let seed = crate::pack::decode_hex_fixed::<32>(signing_key_hex.trim())?;
    let sk = SigningKey::from_bytes(&seed);
    let digest = stage4_receipt_signing_digest(
        STAGE4_RECEIPT_CAS_SCHEMA,
        &key_norm,
        status,
        created_at,
        summary,
        vr_norm.as_deref(),
    );
    let sig = sk.sign(&digest);
    Ok(Stage4SignedCasReceipt {
        schema: STAGE4_RECEIPT_CAS_SCHEMA,
        receipt_key: key_norm,
        status: status.to_string(),
        created_at,
        summary: summary.to_string(),
        verification_receipt_blake3: vr_norm,
        signer_pubkey_hex: crate::pack::encode_hex_bytes(sk.verifying_key().as_bytes()),
        signature_hex: crate::pack::encode_hex_bytes(&sig.to_bytes()),
    })
}

/// Fail-closed verification of a Stage-4 signed CAS receipt against `expected_key` and
/// `TURBO_LEAN_PACK_TRUSTED_PUBKEY` (or explicit `trusted_pubkey_opt`).
pub fn verify_stage4_cas_receipt(
    receipt: &Stage4SignedCasReceipt,
    expected_key: &str,
    trusted_pubkey_opt: Option<&str>,
) -> Result<()> {
    use ed25519_dalek::{Signature, VerifyingKey};
    let trusted_pk_hex = resolve_stage4_trusted_pubkey(trusted_pubkey_opt)?;
    let exp_key = expected_key.trim().to_ascii_lowercase();
    anyhow::ensure!(
        is_lower_hex_n(&exp_key, 64),
        "Expected Stage-4 receipt key `{expected_key}` is not 64-char hex"
    );
    anyhow::ensure!(
        receipt.schema == STAGE4_RECEIPT_CAS_SCHEMA,
        "Unsupported Stage-4 receipt schema {} (expected {})",
        receipt.schema,
        STAGE4_RECEIPT_CAS_SCHEMA
    );
    anyhow::ensure!(
        receipt.receipt_key == exp_key,
        "Stage-4 receipt key mismatch: expected `{exp_key}`, payload bound `{}`",
        receipt.receipt_key
    );
    anyhow::ensure!(
        receipt.status == "pass",
        "Stage-4 receipt status is `{}` (expected `pass`)",
        receipt.status
    );
    if let Some(ref vr) = receipt.verification_receipt_blake3 {
        anyhow::ensure!(
            is_lower_hex_n(vr, 64),
            "Malformed `verification_receipt_blake3` in Stage-4 receipt"
        );
    }
    let pk_bytes = crate::pack::decode_hex_fixed::<32>(&trusted_pk_hex)?;
    let signer_bytes = crate::pack::decode_hex_fixed::<32>(receipt.signer_pubkey_hex.trim())?;
    anyhow::ensure!(
        signer_bytes == pk_bytes,
        "Stage-4 receipt signer pubkey `{}` does not match trusted pubkey `{trusted_pk_hex}`",
        receipt.signer_pubkey_hex
    );
    let vk = VerifyingKey::from_bytes(&pk_bytes)
        .map_err(|_| anyhow::anyhow!("Invalid trusted Ed25519 public key"))?;
    let sig_bytes = crate::pack::decode_hex_fixed::<64>(receipt.signature_hex.trim())?;
    let sig = Signature::from_bytes(&sig_bytes);
    let digest = stage4_receipt_signing_digest(
        receipt.schema,
        &receipt.receipt_key,
        &receipt.status,
        receipt.created_at,
        &receipt.summary,
        receipt.verification_receipt_blake3.as_deref(),
    );
    vk.verify_strict(&digest, &sig)
        .map_err(|_| anyhow::anyhow!("Stage-4 receipt Ed25519 signature verification failed"))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires the project toolchain and lake build TurboLean turbo-zygote"]
    fn imported_local_csimp_compiler_audit_regressions() {
        use std::process::Command;

        let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        let worker = project
            .join(".lake/build/bin/turbo-zygote")
            .canonicalize()
            .unwrap();
        let dir = std::env::temp_dir().join(format!("turbo_csimp_audit_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("lean-toolchain"), include_str!("../../../lean/lean-toolchain")).unwrap();
        let defs = "@[noinline, expose] def slow (n : Nat) : Nat := n + 1\n@[inline, expose] def fast (n : Nat) : Nat := n + 1\ntheorem replacement : slow = fast := rfl\n";
        let before = "@[noinline] def before (n : Nat) : Nat := slow n\n";
        let after = "attribute [local csimp] replacement\n@[noinline] def after (n : Nat) : Nat := slow n\n";
        let benign = "def TypeAlias := Nat\nnoncomputable def chosen : Nat := Classical.choice (inferInstance : Nonempty Nat)\nstructure Box where\n  value : Nat\n  proof : value = value\nmutual\n  def even : Nat → Bool\n    | 0 => true\n    | n + 1 => odd n\n  def odd : Nat → Bool\n    | 0 => false\n    | n + 1 => even n\nend\n";
        let recursive = "structure Box where\n  value : Nat\n  proof : value = value\n@[noinline] def boxed (b : Box) : Nat := slow b.value\nmutual\n  @[noinline] def left : Nat → Nat\n    | 0 => slow 0\n    | n + 1 => right n\n  @[noinline] def right : Nat → Nat\n    | 0 => slow 1\n    | n + 1 => left n\nend\n";
        let cases = [
            ("AuditPlain", format!("import Lean\n{defs}{before}{after}"), true),
            ("AuditModule", format!("module\nimport Lean\npublic section\n{defs}{before}{after}"), true),
            ("AuditPostponed", format!("module\nimport Lean\npublic section\nset_option compiler.postponeCompile true\n{defs}{before}{after}"), false),
            ("AuditBefore", format!("module\nimport Lean\npublic section\n{defs}{before}attribute [local csimp] replacement\n{benign}"), false),
            ("AuditMutual", format!("module\nimport Lean\npublic section\n{defs}{recursive}attribute [local csimp] replacement\n"), false),
            ("AuditScopedUse", "module\nimport AuditScope\npublic section\n@[noinline] def before (n : Nat) := Scope.slow n\nopen scoped Scope\n@[noinline] def after (n : Nat) := Scope.slow n\n".into(), true),
            ("AuditReverse", format!("module\nimport Lean\npublic section\n{defs}attribute [local csimp] replacement\n@[noinline] def direct (n : Nat) : Nat := fast n\n{benign}"), false),
            ("AuditUnrelated", format!("module\nimport Lean\npublic section\n{defs}attribute [local csimp] replacement\n{benign}"), false),
        ];
        let hooks = [
            (
                "AuditFolder",
                r#"import Lean
open Lean.Compiler.LCNF.Simp.ConstantFold
unsafe def auditFolder : Folder := (unsafeIO do
  if let some path ← IO.getEnv "TURBO_CSIMP_AUDIT_MARKER" then
    IO.FS.writeFile path "folder executed"
  return fun _ => pure none).toOption.getD (fun _ => pure none)
run_meta do registerFolder ``Nat.add ``auditFolder
"#,
            ),
            (
                "AuditPass",
                r#"import Lean
open Lean.Compiler.LCNF
@[cpass] unsafe def auditPass : PassInstaller where
  phase := .base
  install passes := do
    if let some path ← IO.getEnv "TURBO_CSIMP_AUDIT_MARKER" then
      IO.FS.writeFile path "pass executed"
    return passes
"#,
            ),
            (
                "AuditInitializer",
                r#"import Lean
initialize auditMarker : Unit ← do
  if let some path ← IO.getEnv "TURBO_CSIMP_AUDIT_MARKER" then
    IO.FS.writeFile path "initializer executed"
"#,
            ),
        ];
        fs::write(dir.join("AuditScope.lean"), format!("module\nimport Lean\npublic section\nnamespace Scope\n{defs}attribute [scoped csimp] replacement\nend Scope\n")).unwrap();
        let mut lakefile =
            String::from("name = \"audit-fixtures\"\n[[lean_lib]]\nname = \"AuditScope\"\n");
        for (name, source, _) in &cases {
            fs::write(dir.join(format!("{name}.lean")), source).unwrap();
            lakefile.push_str(&format!("\n[[lean_lib]]\nname = \"{name}\"\n"));
        }
        for (name, source) in &hooks {
            fs::write(dir.join(format!("{name}.lean")), source).unwrap();
            lakefile.push_str(&format!("\n[[lean_lib]]\nname = \"{name}\"\n"));
        }
        fs::write(dir.join("lakefile.toml"), lakefile).unwrap();
        let output = Command::new("lake")
            .arg("build")
            .args(
                cases
                    .iter()
                    .filter(|(name, _, _)| *name != "AuditPostponed")
                    .map(|(name, _, _)| *name),
            )
            .args(hooks.iter().map(|(name, _)| *name))
            .env_remove("TURBO_CSIMP_AUDIT_MARKER")
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        fs::write(
            dir.join("Postponed.setup.json"),
            serde_json::json!({
                "name": "AuditPostponed", "isModule": true, "package": "audit-fixtures",
                "options": {}, "plugins": [], "dynlibs": [], "importArts": {}
            })
            .to_string(),
        )
        .unwrap();
        for args in [
            vec![
                "env",
                "lean",
                "AuditPostponed.lean",
                "-o",
                ".lake/build/lib/lean/AuditPostponed.olean",
                "--setup",
                "Postponed.setup.json",
            ],
            vec![
                "env",
                "leanir",
                "Postponed.setup.json",
                ".lake/build/lib/lean/AuditPostponed.ir",
                "Postponed.c",
            ],
        ] {
            let output = Command::new("lake")
                .args(args)
                .current_dir(&dir)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        for (name, _, rejected) in &cases {
            let output = Command::new("lake")
                .arg("env")
                .arg(&worker)
                .args(["--audit-modules", "--skip-child-replay", name])
                .env_remove("TURBO_LEAN_ALLOWED_CSIMP")
                .env_remove("TURBO_LEAN_ALLOWED_AXIOMS")
                .current_dir(&dir)
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let result: serde_json::Value = serde_json::from_str(stdout.trim())
                .unwrap_or_else(|err| panic!("{name}: {err}: {stdout}{stderr}"));
            assert_eq!(result["ok"], !rejected, "{name}: {stdout}{stderr}");
            assert!(!stdout.contains("code of `before`"), "{name}: {stdout}");
            assert!(!stdout.contains("code of `TypeAlias`"), "{name}: {stdout}");
            assert!(!stdout.contains("code of `chosen`"), "{name}: {stdout}");
            if *rejected {
                assert!(
                    stdout.contains("local csimp replacement"),
                    "{name}: {stdout}"
                );
                assert!(stdout.contains("code of `after`"), "{name}: {stdout}");
            }
        }
        let check_base = r#"import TurboLean.ZygoteWorker
open Lean TurboLean.ZygoteWorker
#eval do
  let raw ← Lean.importModules #[{ module := `AuditMutual, importAll := true }] {} 0 #[] true false .private
  let env ← hydrateCompilerAuditEnv raw
  let idx := (env.getModuleIdx? `AuditMutual).get!
  let stored := collectModuleStoredBaseDecls env idx
  for name in #[`boxed, `left, `right] do
    let some actual := stored[name]? | throw <| IO.userError s!"missing stored base: {name}"
    let some rebuilt ← compileSingleBaseLcnfDecl env name | throw <| IO.userError s!"failed base reconstruction: {name}"
    unless lcnfDeclAlphaEqvModuloSpec actual rebuilt do
      throw <| IO.userError s!"base reconstruction differs: {name}"
"#;
        fs::write(dir.join("CheckBase.lean"), check_base).unwrap();
        let output = Command::new("lake")
            .args(["env", "lean", "CheckBase.lean"])
            .env("LEAN_PATH", project.join(".lake/build/lib/lean"))
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let marker = dir.join("executed");
        for (name, _) in &hooks {
            let output = Command::new("lake")
                .arg("env")
                .arg(&worker)
                .args(["--audit-modules", "--skip-child-replay", name])
                .env("TURBO_CSIMP_AUDIT_MARKER", &marker)
                .current_dir(&dir)
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let result: serde_json::Value = serde_json::from_str(stdout.trim())
                .unwrap_or_else(|err| panic!("{name}: {err}: {stdout}{stderr}"));
            if *name != "AuditInitializer" {
                assert_eq!(result["ok"], false, "{name}: {stdout}{stderr}");
                assert!(
                    stdout.contains("cannot be executed during compiler audit"),
                    "{name}: {stdout}{stderr}"
                );
            }
            assert!(!marker.exists(), "{name} executed imported code");
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn active_csimp_digest_is_canonical_and_content_sensitive() {
        let policy = vec![" B.* ".into(), "A.eq".into(), "B.*".into()];
        let entries = vec![("A.eq".into(), "A.slow".into(), "A.fast".into())];
        let digest = compute_active_csimp_digest(&policy, &entries);
        assert_eq!(
            digest,
            compute_active_csimp_digest(
                &["A.eq".into(), "B.*".into()],
                &[entries[0].clone(), entries[0].clone()]
            )
        );
        assert_ne!(digest, compute_active_csimp_digest(&[], &entries));
        for column in 0..3 {
            let mut changed = entries.clone();
            match column {
                0 => changed[0].0.push('x'),
                1 => changed[0].1.push('x'),
                _ => changed[0].2.push('x'),
            }
            assert_ne!(digest, compute_active_csimp_digest(&policy, &changed));
        }
        assert_ne!(
            compute_active_csimp_digest(&["a".into(), "bc".into()], &[]),
            compute_active_csimp_digest(&["ab".into(), "c".into()], &[])
        );
    }

    #[test]
    fn active_csimp_receipt_binding_preserves_legacy_and_rejects_tampering() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let receipt = build_verification_receipt("trusted", "ih", "act", 1, 1, 0, BTreeMap::new());
        for schema in [1, 2] {
            let mut rec = receipt.clone();
            if schema == 1 {
                rec.schema_version = 1;
                rec.kernel_engine = None;
                rec.lean_toolchain = None;
                rec.receipt_blake3 = compute_receipt_blake3_v1(
                    1,
                    "trusted",
                    "ih",
                    "act",
                    1,
                    1,
                    0,
                    &rec.per_file_interfaces,
                );
            }
            let legacy_hash = rec.receipt_blake3.clone();
            let json = serde_json::to_value(&rec).unwrap();
            assert!(json.get("active_csimp_digest").is_none());
            let decoded: VerificationReceipt = serde_json::from_value(json).unwrap();
            assert!(verify_receipt_data(&decoded, None, None).is_ok());
            rec.active_csimp_digest = Some(compute_active_csimp_digest(&[], &[]));
            assert!(verify_receipt_data(&rec, None, None).is_err());
            rec.receipt_blake3 =
                bind_active_csimp_digest(&legacy_hash, rec.active_csimp_digest.as_deref());
            assert!(verify_receipt_data(&rec, None, None).is_ok());
            let key = [0x42; 32];
            rec.bind_active_csimp(&[], &[]).unwrap();
            assert!(verify_receipt_data(&rec, None, None).is_ok());
            attach_ed25519_signature(&mut rec, &key);
            let decoded: VerificationReceipt =
                serde_json::from_value(serde_json::to_value(&rec).unwrap()).unwrap();
            assert!(verify_receipt_data_with_policy(&decoded, None, None, None, true).is_ok());
            for digest in [None, Some(String::new()), Some("forged".into())] {
                let mut tampered = rec.clone();
                tampered.active_csimp_digest = digest;
                assert!(verify_receipt_data(&tampered, None, None).is_err());
            }
            rec.bind_active_csimp(&["A.*".into()], &[]).unwrap();
            assert!(rec.ed25519_signature.is_none());
            assert!(verify_receipt_data(&rec, None, None).is_ok());
        }
    }

    #[test]
    fn build_verification_receipt_auto_binds_allowed_csimp_env() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct RestoreEnv(Option<String>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", v),
                    None => std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP"),
                }
            }
        }
        let _restore = RestoreEnv(std::env::var("TURBO_LEAN_ALLOWED_CSIMP").ok());

        for empty_val in [None, Some(""), Some(" ,  , ")] {
            match empty_val {
                Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", v),
                None => std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP"),
            }
            let rec = build_verification_receipt_with_provenance(
                "trusted",
                "standard",
                "leanprover/lean4:v4.36.0",
                None,
                "ih",
                "act",
                1,
                1,
                0,
                BTreeMap::new(),
            );
            assert!(rec.active_csimp_digest.is_none());
            assert!(verify_receipt_data(&rec, None, None).is_ok());
        }

        let baseline = build_verification_receipt_with_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "ih",
            "act",
            1,
            1,
            0,
            BTreeMap::new(),
        );

        std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", " B.* , A.eq , B.* ");
        let mut bound = build_verification_receipt_with_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "ih",
            "act",
            1,
            1,
            0,
            BTreeMap::new(),
        );
        let expected_digest = compute_active_csimp_digest(&["A.eq".into(), "B.*".into()], &[]);
        assert_eq!(
            bound.active_csimp_digest.as_deref(),
            Some(expected_digest.as_str())
        );
        assert_ne!(bound.receipt_blake3, baseline.receipt_blake3);
        assert!(verify_receipt_data(&bound, None, None).is_ok());

        let mut manual = baseline.clone();
        manual
            .bind_active_csimp(&["A.eq".into(), "B.*".into()], &[])
            .unwrap();
        assert_eq!(bound.receipt_blake3, manual.receipt_blake3);
        assert_eq!(bound.active_csimp_digest, manual.active_csimp_digest);

        let entries = vec![("A.eq".into(), "A.slow".into(), "A.fast".into())];
        bound
            .bind_active_csimp(&["A.eq".into(), "B.*".into()], &entries)
            .unwrap();
        let mut manual_entries = baseline;
        manual_entries
            .bind_active_csimp(&["A.eq".into(), "B.*".into()], &entries)
            .unwrap();
        assert_eq!(bound.receipt_blake3, manual_entries.receipt_blake3);
        assert_eq!(
            bound.active_csimp_digest,
            manual_entries.active_csimp_digest
        );
        assert!(verify_receipt_data(&bound, None, None).is_ok());
    }

    #[test]
    fn receipt_roundtrips_and_authenticates_alien_export() {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|err| err.into_inner());
        let mut receipt = build_verification_receipt_with_provenance("trusted", "both-alien", "v4.36.0",
            None, "interface", "action", 1, 0, 0, BTreeMap::new());
        let info = crate::kernel::ExportProvenance {
            exporter_digest: "ab".repeat(32), resolved_closure_digest: "cd".repeat(32),
            ndjson_digest: "ef".repeat(32), partition_count: 2,
        };
        receipt.bind_alien_provenance(Some("rev"), Some(&"12".repeat(32)), Some(&info));
        let mut parsed: VerificationReceipt = serde_json::from_slice(&serde_json::to_vec(&receipt).unwrap()).unwrap();
        assert_eq!(parsed.export_format.as_deref(), Some(crate::kernel::ALIEN_EXPORT_FORMAT));
        assert_eq!(parsed.exporter_digest, Some(info.exporter_digest));
        assert_eq!(parsed.resolved_closure_digest, Some(info.resolved_closure_digest));
        assert_eq!(parsed.ndjson_digest, Some(info.ndjson_digest));
        assert_eq!(parsed.partition_count, Some(2));
        verify_receipt_data(&parsed, None, None).unwrap();
        parsed.partition_count = Some(1);
        assert!(verify_receipt_data(&parsed, None, None).is_err());
    }

    #[test]
    fn expected_action_key_is_exact_and_requires_a_producer_format() {
        let ci = "ab".repeat(32);
        let pr = "pr-verify:origin/main::kernel:standard:none:none:0123456789abcdef";
        assert!(check_expected_action_key(&ci, &ci).is_ok());
        assert!(check_expected_action_key(pr, pr).is_ok());
        assert!(check_expected_action_key(pr, &pr.replace("origin/main", "HEAD")).is_err());
        assert!(check_expected_action_key(&ci, &"cd".repeat(32)).is_err());
        for engine in ["con-leche", "both", "alien", "both-alien"] {
            let tag = format!("{engine}:{}:{ci}", "a".repeat(40));
            let key = pr.replace("standard:none:none", &tag);
            assert!(check_expected_action_key(&key, &key).is_ok());
            let policy = crate::kernel::CON_LECHE_ROOT_POLICY;
            let with_policy = |k: &str, p: &str| k.replace(":0123456789abcdef", &format!(":{p}:0123456789abcdef"));
            let tagged = with_policy(&key, policy);
            if matches!(engine, "con-leche" | "both") {
                assert!(check_expected_action_key(&tagged, &tagged).is_ok());
                assert!(check_expected_action_key(&tagged, &key).is_err());
                assert!(check_expected_action_key(&key, &tagged).is_err());
            } else {
                assert!(check_expected_action_key(&tagged, &tagged).is_err());
            }
            for bad in [
                with_policy(pr, policy),
                with_policy(&key, "independent-main-closures-v2"),
                with_policy(&tagged, policy),
                tagged.replace(":0123456789abcdef", ""),
                format!("{tagged}:extra"),
            ] {
                assert!(check_expected_action_key(&bad, &bad).is_err(), "{bad:?}");
            }
        }
        // Even a receipt carrying the same malformed string cannot satisfy a pin.
        for bad in [
            String::new(), " ".into(), ci.to_uppercase(), format!("{ci} "),
            "x".repeat(64), "0".repeat(63), pr.replace("origin/main", ""),
            pr.replace("::", ":"), pr.replace("standard", "auto"),
            pr.replace("standard", "both"), pr.replace("none:none", "none:bad"),
            pr.replace("0123", "123"), format!("{pr}:trailing"),
        ] {
            assert!(check_expected_action_key(&bad, &bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn test_verification_receipt_integrity_and_altered_file_pinpointing() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut files_v1 = BTreeMap::new();
        files_v1.insert(
            "TurboLean/Reflection.lean".to_string(),
            "hash_refl_v1".to_string(),
        );
        files_v1.insert(
            "TurboLean/Inspector.lean".to_string(),
            "hash_insp_v1".to_string(),
        );

        let rec_v1 = build_verification_receipt(
            "untrusted",
            "proj_ih_v1",
            "act_key_1",
            2,
            15,
            0,
            files_v1.clone(),
        );

        let res_ok = verify_receipt_data(&rec_v1, Some("proj_ih_v1"), Some(&rec_v1));
        assert!(res_ok.is_ok());

        let key = [0x42u8; 32];
        let hmac = compute_receipt_hmac_blake3(&key, &rec_v1.receipt_blake3);
        assert_eq!(hmac.len(), 64);
        let sig = sign_receipt_ed25519(&key, &rec_v1.receipt_blake3);
        assert_eq!(sig.len(), 128);
        assert!(verify_receipt_ed25519(&key, &rec_v1.receipt_blake3, &sig));
        assert!(!verify_receipt_ed25519(
            &key,
            "0000000000000000000000000000000000000000000000000000000000000000",
            &sig
        ));
        let wrong_key = [0x43u8; 32];
        assert!(!verify_receipt_ed25519(
            &wrong_key,
            &rec_v1.receipt_blake3,
            &sig
        ));

        let mut tampered = rec_v1.clone();
        tampered.interface_hash = "forged_hash".to_string();
        let res_tampered = verify_receipt_data(&tampered, None, None);
        assert!(res_tampered.is_err());
        assert!(res_tampered
            .unwrap_err()
            .to_string()
            .contains("BLAKE3 integrity check FAILED"));

        let mut files_v2 = files_v1.clone();
        files_v2.insert(
            "TurboLean/Reflection.lean".to_string(),
            "hash_refl_weakened_spec".to_string(),
        );
        let rec_v2 =
            build_verification_receipt("untrusted", "proj_ih_v2", "act_key_2", 2, 15, 0, files_v2);
        let err_drift = verify_receipt_data(&rec_v2, None, Some(&rec_v1)).unwrap_err();
        let msg = err_drift.to_string();
        assert!(msg.contains("Theorem interface drift detected"));
        assert!(msg.contains("TurboLean/Reflection.lean"));
        assert!(!msg.contains("TurboLean/Inspector.lean"));

        // Ed25519 receipt signing & policy enforcement (`require_signature` + `verify_pubkey`)
        let tmp_rec_path = std::env::temp_dir().join(format!(
            "turbo_lean_signed_receipt_{}.json",
            std::process::id()
        ));
        let mut rec_signed = rec_v1.clone();
        let sk_hex = "4242424242424242424242424242424242424242424242424242424242424242";
        let pk_hex = ed25519_verifying_key_hex(&key);
        let wrong_pk_hex = ed25519_verifying_key_hex(&wrong_key);
        emit_verification_receipt_with_signing_key(
            Some(&tmp_rec_path),
            &mut rec_signed,
            Some(sk_hex),
        )
        .unwrap();
        assert_eq!(rec_signed.signature_alg.as_deref(), Some("ed25519-v1"));
        assert_eq!(rec_signed.ed25519_pubkey.as_deref(), Some(pk_hex.as_str()));

        let rep = verify_receipt_file_with_policy(
            &tmp_rec_path,
            Some("proj_ih_v1"),
            None,
            Some(&pk_hex),
            true,
        )
        .unwrap();
        assert_eq!(rep.signature_verified, Some(true));

        // Wrong pubkey or unsigned receipt with `require_signature=true` must fail closed
        assert!(verify_receipt_file_with_policy(
            &tmp_rec_path,
            None,
            None,
            Some(&wrong_pk_hex),
            true,
        )
        .is_err());
        assert!(verify_receipt_data_with_policy(&rec_v1, None, None, None, true).is_err());
        let _ = fs::remove_file(&tmp_rec_path);
    }

    #[test]
    fn test_receipt_kernel_provenance_domain_separation_and_fail_closed_validation() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut files = BTreeMap::new();
        files.insert("A.lean".to_string(), "ih_a".to_string());

        let h_none = compute_receipt_blake3(
            CURRENT_RECEIPT_SCHEMA_VERSION,
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            None,
            "ih",
            "act",
            1,
            1,
            0,
            &files,
        );
        let h_some_none = compute_receipt_blake3(
            CURRENT_RECEIPT_SCHEMA_VERSION,
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            Some("none"),
            None,
            "ih",
            "act",
            1,
            1,
            0,
            &files,
        );
        let h_some_empty = compute_receipt_blake3(
            CURRENT_RECEIPT_SCHEMA_VERSION,
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            Some(""),
            None,
            "ih",
            "act",
            1,
            1,
            0,
            &files,
        );
        assert_ne!(h_none, h_some_none);
        assert_ne!(h_none, h_some_empty);
        assert_ne!(h_some_none, h_some_empty);

        let rec = build_verification_receipt_with_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "ih",
            "act",
            1,
            1,
            0,
            files.clone(),
        );
        assert_eq!(rec.schema_version, CURRENT_RECEIPT_SCHEMA_VERSION);
        assert!(verify_receipt_data(&rec, None, None).is_ok());

        for mut tampered in [
            {
                let mut r = rec.clone();
                r.kernel_engine = Some("con-leche".to_string());
                r
            },
            {
                let mut r = rec.clone();
                r.lean_toolchain = Some("leanprover/lean4:v4.35.0".to_string());
                r
            },
            {
                let mut r = rec.clone();
                r.con_leche_rev = Some("deadbeef".to_string());
                r
            },
        ] {
            let err = verify_receipt_data(&tampered, None, None).unwrap_err();
            assert!(
                err.to_string().contains("BLAKE3 integrity check FAILED"),
                "tampered provenance must fail BLAKE3 check: {err}"
            );
            let sk = [0x55u8; 32];
            attach_ed25519_signature(&mut tampered, &sk);
            let err_sig = verify_receipt_data(&tampered, None, None).unwrap_err();
            assert!(err_sig
                .to_string()
                .contains("BLAKE3 integrity check FAILED"));
        }

        let missing_engine = VerificationReceipt {
            kernel_engine: None,
            ..rec.clone()
        };
        assert!(verify_receipt_data(&missing_engine, None, None)
            .unwrap_err()
            .to_string()
            .contains("missing required `kernel_engine`"));

        let missing_tc = VerificationReceipt {
            lean_toolchain: None,
            ..rec.clone()
        };
        assert!(verify_receipt_data(&missing_tc, None, None)
            .unwrap_err()
            .to_string()
            .contains("missing required `lean_toolchain`"));

        let recompute = |mut r: VerificationReceipt| -> VerificationReceipt {
            r.receipt_blake3 = compute_receipt_blake3(
                r.schema_version,
                &r.mode,
                r.kernel_engine.as_deref().unwrap(),
                r.lean_toolchain.as_deref().unwrap(),
                r.con_leche_rev.as_deref(),
                r.active_csimp_digest.as_deref(),
                &r.interface_hash,
                &r.action_key,
                r.files_audited,
                r.theorem_shards,
                r.forbidden_constructs_found,
                &r.per_file_interfaces,
            );
            r
        };

        let invalid_engine = recompute(VerificationReceipt {
            kernel_engine: Some("auto".to_string()),
            ..rec.clone()
        });
        assert!(verify_receipt_data(&invalid_engine, None, None)
            .unwrap_err()
            .to_string()
            .contains("invalid `kernel_engine`"));

        let empty_tc = recompute(VerificationReceipt {
            lean_toolchain: Some("   ".to_string()),
            ..rec.clone()
        });
        assert!(verify_receipt_data(&empty_tc, None, None)
            .unwrap_err()
            .to_string()
            .contains("`lean_toolchain` must be non-empty"));

        let std_with_rev = recompute(VerificationReceipt {
            con_leche_rev: Some("rev123".to_string()),
            ..rec.clone()
        });
        assert!(verify_receipt_data(&std_with_rev, None, None)
            .unwrap_err()
            .to_string()
            .contains("`kernel_engine` is `standard` but `con_leche_rev` is set"));

        let std_with_blank_rev = recompute(VerificationReceipt {
            con_leche_rev: Some("   ".to_string()),
            ..rec.clone()
        });
        assert!(verify_receipt_data(&std_with_blank_rev, None, None)
            .unwrap_err()
            .to_string()
            .contains("`kernel_engine` is `standard` but `con_leche_rev` is set"));

        for eng in ["con-leche", "both"] {
            let missing_rev = recompute(VerificationReceipt {
                kernel_engine: Some(eng.to_string()),
                con_leche_rev: None,
                ..rec.clone()
            });
            assert!(verify_receipt_data(&missing_rev, None, None)
                .unwrap_err()
                .to_string()
                .contains("requires a non-empty `con_leche_rev`"));

            let blank_rev = recompute(VerificationReceipt {
                kernel_engine: Some(eng.to_string()),
                con_leche_rev: Some("   ".to_string()),
                ..rec.clone()
            });
            assert!(verify_receipt_data(&blank_rev, None, None)
                .unwrap_err()
                .to_string()
                .contains("requires a non-empty `con_leche_rev`"));

            let valid_cl = recompute(VerificationReceipt {
                kernel_engine: Some(eng.to_string()),
                con_leche_rev: Some("0123456789abcdef".to_string()),
                ..rec.clone()
            });
            assert!(verify_receipt_data(&valid_cl, None, None).is_ok());
        }
    }

    #[test]
    fn test_legacy_v1_receipt_backward_compatibility_and_cross_version_baseline() {
        let mut files = BTreeMap::new();
        files.insert("TurboLean/Spec.lean".to_string(), "ih_spec_v1".to_string());
        let v1_blake3 =
            compute_receipt_blake3_v1(1, "trusted", "proj_ih", "act_v1", 1, 8, 0, &files);
        let sk = [0x77u8; 32];
        let pk_hex = ed25519_verifying_key_hex(&sk);
        let sig_hex = sign_receipt_ed25519(&sk, &v1_blake3);

        // Exact JSON shape emitted by pre-G1 `schema_version = 1` releases (no provenance keys).
        let legacy_json = serde_json::json!({
            "schema_version": 1,
            "mode": "trusted",
            "interface_hash": "proj_ih",
            "action_key": "act_v1",
            "files_audited": 1,
            "theorem_shards": 8,
            "forbidden_constructs_found": 0,
            "per_file_interfaces": {
                "TurboLean/Spec.lean": "ih_spec_v1"
            },
            "receipt_blake3": v1_blake3,
            "signature_alg": "ed25519-v1",
            "ed25519_pubkey": pk_hex,
            "ed25519_signature": sig_hex
        });
        let legacy_rec: VerificationReceipt = serde_json::from_value(legacy_json).unwrap();
        assert_eq!(legacy_rec.schema_version, 1);
        assert!(legacy_rec.kernel_engine.is_none());
        assert!(legacy_rec.lean_toolchain.is_none());
        assert!(legacy_rec.con_leche_rev.is_none());

        let (altered, sig_ok) = verify_receipt_data_with_policy(
            &legacy_rec,
            Some("proj_ih"),
            Some(&legacy_rec),
            Some(&pk_hex),
            true,
        )
        .unwrap();
        assert!(altered.is_empty());
        assert_eq!(sig_ok, Some(true));

        // Cross-version baseline: new v2 receipt verified against a legacy v1 `--baseline-receipt`.
        let v2_rec = build_verification_receipt_with_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "proj_ih",
            "act_v2",
            1,
            8,
            0,
            files.clone(),
        );
        assert!(verify_receipt_data(&v2_rec, Some("proj_ih"), Some(&legacy_rec)).is_ok());
        assert!(verify_receipt_data(&legacy_rec, Some("proj_ih"), Some(&v2_rec)).is_ok());

        // Injecting unauthenticated provenance (even empty strings) into a v1 receipt fails closed.
        for forged_v1 in [
            VerificationReceipt {
                kernel_engine: Some("con-leche".to_string()),
                ..legacy_rec.clone()
            },
            VerificationReceipt {
                kernel_engine: Some(String::new()),
                ..legacy_rec.clone()
            },
            VerificationReceipt {
                lean_toolchain: Some(String::new()),
                ..legacy_rec.clone()
            },
            VerificationReceipt {
                con_leche_rev: Some(String::new()),
                ..legacy_rec.clone()
            },
        ] {
            assert!(verify_receipt_data(&forged_v1, None, None)
                .unwrap_err()
                .to_string()
                .contains("cannot carry unauthenticated kernel provenance"));
        }

        // Unsupported schema_version (e.g. 0 or 3) fails closed.
        let mut bad_ver = v2_rec.clone();
        bad_ver.schema_version = 3;
        assert!(verify_receipt_data(&bad_ver, None, None)
            .unwrap_err()
            .to_string()
            .contains("expected 1 or 2"));
    }

    #[test]
    fn test_receipt_trust_pure_elab_binding_signing_and_tamper_detection() {
        let mut files = BTreeMap::new();
        files.insert("Verity/Spec.lean".to_string(), "ih_spec_v2".to_string());
        let mut rec = build_verification_receipt_with_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "proj_ih",
            "act_v2",
            1,
            4,
            0,
            files,
        );
        let initial_hash = rec.receipt_blake3.clone();

        // Empty list is a no-op and preserves backward-compatible hash.
        rec.bind_trust_pure_elab(&[]).unwrap();
        assert_eq!(rec.receipt_blake3, initial_hash);
        assert!(rec.trust_pure_elab.is_none());
        assert!(rec.trust_pure_elab_attestation.is_none());

        // Binding non-empty patterns normalizes, updates receipt_blake3, and composes with Ed25519.
        rec.bind_trust_pure_elab(&[
            " Verity.Macro.* ".to_string(),
            "Verity.Extra.*".to_string(),
            "Verity.Macro.*".to_string(),
        ])
        .unwrap();
        assert_ne!(rec.receipt_blake3, initial_hash);
        assert_eq!(
            rec.trust_pure_elab.as_deref(),
            Some(&["Verity.Extra.*".to_string(), "Verity.Macro.*".to_string()][..])
        );
        assert_eq!(
            rec.trust_pure_elab_attestation.as_deref(),
            Some(TRUST_PURE_ELAB_ATTESTATION_NOTE)
        );

        let sk = [0x42u8; 32];
        let pk_hex = ed25519_verifying_key_hex(&sk);
        attach_ed25519_signature(&mut rec, &sk);
        let (_, sig_ok) =
            verify_receipt_data_with_policy(&rec, Some("proj_ih"), None, Some(&pk_hex), true)
                .unwrap();
        assert_eq!(sig_ok, Some(true));

        // Tampering with `trust_pure_elab` or its attestation note fails integrity verification.
        let mut tampered_pat = rec.clone();
        tampered_pat.trust_pure_elab = Some(vec!["Verity.Macro.*".to_string()]);
        assert!(verify_receipt_data_with_policy(
            &tampered_pat,
            Some("proj_ih"),
            None,
            Some(&pk_hex),
            true
        )
        .unwrap_err()
        .to_string()
        .contains("BLAKE3 integrity check FAILED"));

        let mut tampered_note = rec.clone();
        tampered_note.trust_pure_elab_attestation = None;
        assert!(verify_receipt_data_with_policy(
            &tampered_note,
            Some("proj_ih"),
            None,
            Some(&pk_hex),
            true
        )
        .unwrap_err()
        .to_string()
        .contains("BLAKE3 integrity check FAILED"));
    }

    #[test]
    fn test_receipt_binds_con_leche_bin_digest_backward_compatibly() {
        let mut files = BTreeMap::new();
        files.insert("Main.lean".to_string(), "ih_main".to_string());
        let dig_stock = "2e61dbeb29bb2ae412a8fd4432c39cb7b8ecbe10cb0758a1edaab9dfb721216c";
        let dig_native = "ffc5826cee57d4adbe59f5b19ef5a1108a1f35bf92fd2784122c81eaf204163d";

        let rec_stock = build_verification_receipt_with_full_provenance(
            "trusted",
            "con-leche",
            "leanprover/lean4:v4.36.0",
            Some(crate::kernel::PINNED_CON_LECHE_REV),
            Some(dig_stock),
            "proj_ih",
            "act_cl",
            1,
            4,
            0,
            files.clone(),
        );
        assert_eq!(rec_stock.schema_version, 2);
        assert_eq!(rec_stock.con_leche_bin_digest.as_deref(), Some(dig_stock));
        assert!(verify_receipt_data(&rec_stock, Some("proj_ih"), None).is_ok());

        // Tampering with con_leche_bin_digest fails BLAKE3 verification.
        let mut tampered = rec_stock.clone();
        tampered.con_leche_bin_digest = Some(dig_native.to_string());
        assert!(verify_receipt_data(&tampered, Some("proj_ih"), None).is_err());

        // Standard receipt with con_leche_bin_digest set fails closed.
        let bad_std = build_verification_receipt_with_full_provenance(
            "trusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            Some(dig_stock),
            "proj_ih",
            "act_std",
            1,
            4,
            0,
            files,
        );
        assert!(verify_receipt_data(&bad_std, Some("proj_ih"), None)
            .unwrap_err()
            .to_string()
            .contains("con_leche_bin_digest"));
    }

    #[test]
    fn test_receipt_binds_docs_only_slop_flags_and_auto_merge_eligible() {
        let mut files = BTreeMap::new();
        files.insert("Demo/Impl.lean".to_string(), "ih_impl".to_string());
        let mut rec = build_verification_receipt_with_provenance(
            "untrusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "proj_ih",
            "act_pr",
            1,
            2,
            0,
            files,
        );
        rec.bind_trust_tier("docs_only".to_string(), Vec::new(), Vec::new(), true, 17)
            .unwrap();
        assert!(verify_receipt_data(&rec, Some("proj_ih"), None).is_ok());

        // Flipping `auto_merge_eligible` or stripping `slop_flags` fails verification.
        let mut flipped = rec.clone();
        flipped.auto_merge_eligible = Some(false);
        assert!(verify_receipt_data(&flipped, Some("proj_ih"), None)
            .unwrap_err()
            .to_string()
            .contains("BLAKE3 integrity check FAILED"));

        let mut stripped = rec.clone();
        stripped.slop_flags = None;
        assert!(verify_receipt_data(&stripped, Some("proj_ih"), None)
            .unwrap_err()
            .to_string()
            .contains("BLAKE3 integrity check FAILED"));

        // Mechanical PR with slop_flags rejects `auto_merge_eligible = true` at bind time.
        let mut rec_slop = build_verification_receipt_with_provenance(
            "untrusted",
            "standard",
            "leanprover/lean4:v4.36.0",
            None,
            "proj_ih",
            "act_pr",
            1,
            2,
            0,
            BTreeMap::new(),
        );
        assert!(rec_slop
            .bind_trust_tier(
                "mechanical_only".to_string(),
                Vec::new(),
                vec!["lean_escalation:maxHeartbeats:Demo/Impl.lean".to_string()],
                true,
                25,
            )
            .is_err());
        rec_slop
            .bind_trust_tier(
                "mechanical_only".to_string(),
                Vec::new(),
                vec!["lean_escalation:maxHeartbeats:Demo/Impl.lean".to_string()],
                false,
                25,
            )
            .unwrap();
        assert!(verify_receipt_data(&rec_slop, Some("proj_ih"), None).is_ok());
        let mut cleared_slop = rec_slop.clone();
        cleared_slop.slop_flags = Some(Vec::new());
        assert!(verify_receipt_data(&cleared_slop, Some("proj_ih"), None).is_err());
    }

    #[test]
    fn stage4_receipt_cas_sign_verify_roundtrip_and_tamper_rejection() {
        use ed25519_dalek::SigningKey;
        let sk_a_bytes = [0x31u8; 32];
        let sk_b_bytes = [0x52u8; 32];
        let sk_a_hex = sk_a_bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let pk_a_hex = SigningKey::from_bytes(&sk_a_bytes)
            .verifying_key()
            .to_bytes()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        let pk_b_hex = SigningKey::from_bytes(&sk_b_bytes)
            .verifying_key()
            .to_bytes()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();

        let key = compute_stage4_receipt_cas_key(&Stage4ReceiptKeyInput {
            schema: STAGE4_RECEIPT_CAS_SCHEMA,
            tool: "turbo-lean".into(),
            tool_version: "0.1.0".into(),
            target_blake3: "a".repeat(64),
            policy_blake3: "b".repeat(64),
        })
        .unwrap();
        assert_eq!(key.len(), 64);

        let signed = sign_stage4_cas_receipt(
            &key,
            "pass",
            1_700_000_000,
            "all 4 modules verified",
            Some(&"c".repeat(64)),
            &sk_a_hex,
        )
        .unwrap();
        verify_stage4_cas_receipt(&signed, &key, Some(&pk_a_hex)).unwrap();

        // Untrusted pubkey must fail closed.
        assert!(verify_stage4_cas_receipt(&signed, &key, Some(&pk_b_hex)).is_err());
        // Wrong expected key must fail closed.
        assert!(verify_stage4_cas_receipt(&signed, &"d".repeat(64), Some(&pk_a_hex)).is_err());
        // Tampered summary must fail closed.
        let mut bad_summary = signed.clone();
        bad_summary.summary = "forged summary".into();
        assert!(verify_stage4_cas_receipt(&bad_summary, &key, Some(&pk_a_hex)).is_err());
        // Non-pass status must fail closed even before signature check.
        let mut bad_status = signed;
        bad_status.status = "fail".into();
        assert!(verify_stage4_cas_receipt(&bad_status, &key, Some(&pk_a_hex)).is_err());
    }
}
