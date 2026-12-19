//! Rolling GitHub Pre-Release portable CAS sync (`cache push` / `cache pull`), chunked per-module
//! `cas.lean.ci` (`/v1/cas`) sync with `--cone` slicing, `[cache] auto_pull` cold-checkout
//! hydration, and `[verify] protected_paths` PR trust-tiering.
//!
//! Security & fail-closed invariants:
//! - Canonical upstream `OWNER/REPO` resolution never trusts an untrusted fork override in
//!   `pr-verify` (reads `[cache]` config strictly from `--base`, then git `upstream`/`origin`).
//! - Anonymous public downloads follow HTTPS redirects only (no HTTPS -> HTTP downgrade) and
//!   never attach ambient credentials. Private-repo GitHub API fallback sends tokens strictly
//!   to `api.github.com` and drops auth before following signed blob redirects.
//! - Every downloaded `.tlpack` archive is streaming SHA-256 verified against its manifest
//!   `pack_sha256` before any byte is imported into CAS.
//! - `[verify] protected_paths` is always read strictly from `--base`'s `turbo-lean.toml`
//!   (never from the PR working tree) and evaluated against tracked + untracked deltas.
//! - `cas.lean.ci` pulls bind `latest.json` -> manifest by BLAKE3, verify every blob's BLAKE3
//!   after zstd decode, and import through the same `.tlpack` trust policy; credentials are only
//!   sent over HTTPS (or loopback). A missing/unsupported CAS falls back to GitHub Releases; a
//!   tampered one fails closed.

use crate::db::{BlobEntry, TurboStore};
use crate::pack;
use crate::splitter;
use anyhow::{Context, Result};
use clap::Subcommand;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

pub const CACHE_MANIFEST_SCHEMA: u32 = 1;
pub const DEFAULT_CACHE_TAG: &str = "turbo-lean-cache";
pub const DEFAULT_CACHE_KEEP: usize = 5;
pub const MAX_ANCESTOR_COMMITS: usize = 30;
const MAX_INDEX_BYTES: u64 = 4 * 1024 * 1024;
const MAX_PACK_BYTES: u64 = 2 * 1024 * 1024 * 1024;
const MAX_REDIRECTS: usize = 5;

pub const TRUST_TIER_DOCS_ONLY: &str = "docs_only";
pub const TRUST_TIER_MECHANICAL_ONLY: &str = "mechanical_only";
pub const TRUST_TIER_SPEC_OR_TCB_DELTA: &str = "spec_or_tcb_delta";

pub const DEFAULT_MAX_MECHANICAL_NET_LOC: usize = 400;
pub const DEFAULT_MAX_MECHANICAL_FILES: usize = 12;

/// Fail-closed implicit protected paths always unioned with `[verify] protected_paths`,
/// even when `turbo-lean.toml` is absent or `[verify] protected_paths` is empty.
pub const IMPLICIT_PROTECTED_PATHS: &[&str] = &[
    "turbo-lean.toml",
    "**/turbo-lean.toml",
    ".github/**",
    "CODEOWNERS",
    ".github/CODEOWNERS",
    "TRUSTED.md",
    "**/TRUSTED.md",
    "lean-toolchain",
    "**/lean-toolchain",
    "lakefile.lean",
    "**/lakefile.lean",
    "lakefile.toml",
    "**/lakefile.toml",
    "lake-manifest.json",
    "**/lake-manifest.json",
    "Cargo.toml",
    "**/Cargo.toml",
    "Cargo.lock",
    "**/Cargo.lock",
    "build.rs",
    "**/build.rs",
    "**/*.c",
    "**/*.h",
    "c/**",
    "CMakeLists.txt",
    "**/CMakeLists.txt",
    "Makefile",
    "**/Makefile",
    "Dockerfile*",
    "**/Dockerfile*",
    "flake.nix",
    "flake.lock",
    "*.sh",
    "**/*.sh",
    "**/Kernel.lean",
    "**/Spec.lean",
    "**/Spec/**",
    "Spec/**",
];

/// Non-protected documentation globs eligible for `trust_tier = "docs_only"` once all
/// implicit and configured `protected_paths` checks have passed with 0 matches.
pub const DOC_PATH_GLOBS: &[&str] = &[
    "*.md",
    "**/*.md",
    "docs/**",
    "SPEC_CARDS/**",
    "roadmap/**",
    "LICENSE*",
    "**/LICENSE*",
];

#[derive(Subcommand, Debug, Clone)]
pub enum CacheCommands {
    /// Record reachable cache keys after a trusted build for a separate publishing job.
    Scope {
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        #[arg(long)]
        repo: Option<String>,
        /// Write this file alongside the verified build artifact.
        #[arg(long)]
        out: PathBuf,
        /// Also export a portable pack restricted to the same build scope.
        #[arg(long)]
        pack_out: Option<PathBuf>,
    },
    /// Export portable CAS bundle and upload to a rolling GitHub Pre-Release tag
    Push {
        /// Target GitHub repository (`OWNER/REPO`; defaults to `[cache] repo` or git `upstream`/`origin`)
        #[arg(long)]
        repo: Option<String>,
        /// Rolling GitHub Pre-Release tag name (defaults to `[cache] tag` or `turbo-lean-cache`)
        #[arg(long)]
        tag: Option<String>,
        /// Number of recent main entries to keep in `latest.json` and release assets
        #[arg(long, default_value_t = DEFAULT_CACHE_KEEP)]
        keep: usize,
        /// Lean project or repository root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Per-module CAS endpoint (e.g. `https://cas.lean.ci`); defaults to
        /// `LEANCI_CACHE_PROXY_URL`, then `[cache] url`
        #[arg(long)]
        url: Option<String>,
        /// Use the exact checkout's scope file delivered by a trusted build job.
        #[arg(long)]
        scope: Option<PathBuf>,
        /// Branch to publish on the CAS (defaults to the checked-out GitHub Actions branch,
        /// then `[cache] branch`, then `main`)
        #[arg(long)]
        branch: Option<String>,
        /// Also publish the dependency cones of the pinned dependency packages this trusted
        /// build replayed (`[cache] dep_cones = true` does the same)
        #[arg(long)]
        dep_cones: bool,
        /// Publish only the import cones of these targets (the ones this build built), resolved
        /// as one DAG, instead of every root lib and exe (repeatable)
        #[arg(long = "target")]
        targets: Vec<String>,
    },
    /// Pull nearest ancestor portable CAS bundle, verify SHA-256, import into CAS, and hydrate `.lake/build`
    Pull {
        /// Target GitHub repository (`OWNER/REPO`; defaults to `[cache] repo` or git `upstream`/`origin`)
        #[arg(long)]
        repo: Option<String>,
        /// Rolling GitHub Pre-Release tag name (defaults to `[cache] tag` or `turbo-lean-cache`)
        #[arg(long)]
        tag: Option<String>,
        /// Git revision to walk first-parent ancestors from
        #[arg(long, default_value = "HEAD")]
        rev: String,
        /// Lean project or repository root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// CAS trust domain (`trusted` or `untrusted`; `untrusted` skips `.lake/build` hydration)
        #[arg(long, default_value = "trusted")]
        trust_domain: String,
        /// Per-module CAS endpoint (e.g. `https://cas.lean.ci`); defaults to
        /// `LEANCI_CACHE_PROXY_URL`, then `[cache] url`
        #[arg(long)]
        url: Option<String>,
        /// CAS branch to read (defaults to `[cache] branch`, then `main`)
        #[arg(long)]
        branch: Option<String>,
        /// Only fetch the transitive import cone of these `.lean` files (or module names)
        #[arg(long, num_args = 1..)]
        cone: Vec<PathBuf>,
        /// Read `[cache]` from `turbo-lean.toml` at this trusted revision instead of the working
        /// tree (what an untrusted pull of dependency cones needs)
        #[arg(long)]
        base: Option<String>,
        /// Also install the dependency cones the manifest publishes for this project's pinned
        /// dependency packages (`[cache] dep_cones = true` does the same)
        #[arg(long)]
        dep_cones: bool,
    },
    /// Sign and publish a content-addressed Stage-4 verification receipt (`PUT /v1/cas/receipts/{key}`)
    ReceiptPush {
        #[arg(long)]
        url: Option<String>,
        #[arg(long, default_value = "turbo-lean")]
        tool: String,
        #[arg(long, default_value = env!("CARGO_PKG_VERSION"))]
        tool_version: String,
        #[arg(long)]
        target_blake3: String,
        #[arg(long)]
        policy_blake3: String,
        #[arg(long, default_value = "pass")]
        status: String,
        #[arg(long, default_value = "")]
        summary: String,
        #[arg(long)]
        verification_receipt_blake3: Option<String>,
        #[arg(long)]
        signing_key: Option<String>,
    },
    /// Fetch and fail-closed Ed25519-verify a Stage-4 verification receipt (`GET /v1/cas/receipts/{key}`)
    ReceiptPull {
        #[arg(long)]
        url: Option<String>,
        #[arg(long, default_value = "turbo-lean")]
        tool: String,
        #[arg(long, default_value = env!("CARGO_PKG_VERSION"))]
        tool_version: String,
        #[arg(long)]
        target_blake3: String,
        #[arg(long)]
        policy_blake3: String,
        #[arg(long)]
        trusted_pubkey: Option<String>,
    },
    /// Store an untrusted proof subgoal witness in Proof CAS (`PUT /v1/cas/proofs/{goal_key}`)
    ProofStore {
        #[arg(long)]
        url: Option<String>,
        #[arg(long)]
        goal: String,
        #[arg(long)]
        witness: String,
        #[arg(long, default_value = "lean_proof_term")]
        kind: String,
        #[arg(long, default_value_t = 0)]
        axioms_mask: u32,
        #[arg(long)]
        lean_githash: Option<String>,
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Look up a Proof CAS subgoal witness and re-check it through the Lean kernel (`0` TCB expansion)
    ProofVerify {
        #[arg(long)]
        url: Option<String>,
        #[arg(long)]
        goal: String,
        #[arg(long, default_value_t = 0)]
        axioms_mask: u32,
        #[arg(long)]
        lean_githash: Option<String>,
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        #[arg(long, default_value = "")]
        prefix_source: String,
        #[arg(long)]
        decl_name: String,
        #[arg(long)]
        decl_signature: String,
    },
}

/// `cas.lean.ci` options shared by `cache push` / `cache pull`.
#[derive(Debug, Clone, Default)]
pub struct CasOptions {
    pub url: Option<String>,
    pub branch: Option<String>,
    pub cone: Vec<PathBuf>,
    /// `--dep-cones`: publish / install dependency cones.
    pub dep_cones: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CacheConfig {
    pub auto_pull: bool,
    pub repo: Option<String>,
    pub tag: Option<String>,
    /// `[cache] url`: per-module CAS endpoint such as `https://cas.lean.ci`.
    pub url: Option<String>,
    /// `[cache] branch`: CAS branch to read and publish (default `main`).
    pub branch: Option<String>,
    /// `[cache] dep_cones`: publish (trusted push) and install (pull) dependency cones.
    pub dep_cones: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyConfig {
    pub protected_paths: Vec<String>,
    pub max_mechanical_net_loc: usize,
    pub max_mechanical_files: usize,
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            protected_paths: Vec::new(),
            max_mechanical_net_loc: DEFAULT_MAX_MECHANICAL_NET_LOC,
            max_mechanical_files: DEFAULT_MAX_MECHANICAL_FILES,
        }
    }
}

impl VerifyConfig {
    /// Union of [`IMPLICIT_PROTECTED_PATHS`] and configured `[verify] protected_paths`.
    pub fn effective_protected_paths(&self) -> Vec<String> {
        let mut seen = HashSet::new();
        let mut out =
            Vec::with_capacity(IMPLICIT_PROTECTED_PATHS.len() + self.protected_paths.len());
        for pat in IMPLICIT_PROTECTED_PATHS {
            let norm = normalize_rel_path(pat);
            if !norm.is_empty() && seen.insert(norm.clone()) {
                out.push(norm);
            }
        }
        for pat in &self.protected_paths {
            let norm = normalize_rel_path(pat);
            if !norm.is_empty() && seen.insert(norm.clone()) {
                out.push(norm);
            }
        }
        out
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CacheManifestEntry {
    pub schema: u32,
    pub tree: String,
    #[serde(default)]
    pub tree12: String,
    pub commit: String,
    pub lean_toolchain: String,
    pub lake_manifest_sha256: String,
    pub pack_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pack_asset: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub manifest_asset: Option<String>,
    #[serde(default)]
    pub pack_size_bytes: u64,
    #[serde(default)]
    pub exported_actions: usize,
    #[serde(default)]
    pub exported_blobs: usize,
    #[serde(default)]
    pub created_at_unix: i64,
}

impl CacheManifestEntry {
    pub fn resolved_tree12(&self) -> Result<String> {
        let t = self.tree.trim();
        anyhow::ensure!(
            t.len() >= 12 && t.bytes().all(|b| b.is_ascii_hexdigit()),
            "Invalid git tree OID `{}` in cache manifest",
            self.tree
        );
        let prefix = t[..12].to_ascii_lowercase();
        if !self.tree12.is_empty() && !self.tree12.eq_ignore_ascii_case(&prefix) {
            anyhow::bail!(
                "Manifest tree12 `{}` does not match tree `{}`",
                self.tree12,
                self.tree
            );
        }
        Ok(prefix)
    }

    pub fn pack_asset_name(&self) -> Result<String> {
        let t12 = self.resolved_tree12()?;
        let canonical = format!("cas-{t12}.tlpack");
        let name = self.pack_asset.clone().unwrap_or_else(|| canonical.clone());
        validate_asset_name(&name)?;
        anyhow::ensure!(
            name == canonical,
            "Non-canonical CAS pack asset name `{name}` (expected `{canonical}`)"
        );
        Ok(name)
    }

    pub fn manifest_asset_name(&self) -> Result<String> {
        let t12 = self.resolved_tree12()?;
        let canonical = format!("manifest-{t12}.json");
        let name = self
            .manifest_asset
            .clone()
            .unwrap_or_else(|| canonical.clone());
        validate_asset_name(&name)?;
        anyhow::ensure!(
            name == canonical,
            "Non-canonical manifest asset name `{name}` (expected `{canonical}`)"
        );
        Ok(name)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CacheLatestIndex {
    pub schema: u32,
    pub repo: String,
    pub tag: String,
    #[serde(default)]
    pub updated_at_unix: i64,
    #[serde(default)]
    pub entries: Vec<CacheManifestEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntrySelection {
    Ancestor {
        entry: CacheManifestEntry,
        distance: usize,
        matched_commit: String,
    },
    NewestToolchainFallback {
        entry: CacheManifestEntry,
    },
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct HydrateCasSummary {
    pub modules_materialized: usize,
    pub lake_traces_written: usize,
    pub verified_manifest_entries: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachePushReport {
    pub status: String,
    pub repo: String,
    pub tag: String,
    pub keep: usize,
    pub tree: String,
    pub tree12: String,
    pub commit: String,
    pub lean_toolchain: String,
    pub lake_manifest_sha256: String,
    pub pack_asset: String,
    pub manifest_asset: String,
    pub pack_sha256: String,
    pub pack_size_bytes: u64,
    pub exported_actions: usize,
    pub exported_blobs: usize,
    pub indexed_entries: usize,
    pub pruned_assets: Vec<String>,
    pub proxy_warmed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proxy_warning: Option<String>,
    pub elapsed_ms: u64,
    /// `github_release` or `cas` (`/v1/cas` chunked upload).
    #[serde(default = "default_push_transport")]
    pub transport: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cas: Option<CasPushSummary>,
}

fn default_push_transport() -> String {
    "github_release".to_string()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasPushSummary {
    pub url: String,
    pub branch: String,
    pub modules: usize,
    pub blobs: usize,
    pub uploaded_blobs: usize,
    pub uploaded_bytes: u64,
    pub reused_blobs: usize,
    pub already_published: bool,
    /// Whether every module's `direct_deps` came from the project DAG (needed for `--cone`).
    pub deps_complete: bool,
    /// Dependency-cone modules published in the manifest.
    #[serde(default)]
    pub dep_cone_modules: usize,
    /// Signed `#893` replay/audit authority entries published to `/authority/{tree12}.auth`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authority_entries_published: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasPullStats {
    pub url: String,
    pub branch: String,
    pub manifest_blake3: String,
    pub manifest_modules: usize,
    pub selected_modules: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cone_targets: Vec<String>,
    pub needed_blobs: usize,
    pub downloaded_blobs: usize,
    pub reused_local_blobs: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authority_entries_imported: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachePullReport {
    pub status: String,
    pub repo: String,
    pub tag: String,
    pub source: String,
    pub selection: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ancestor_distance: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub matched_commit: Option<String>,
    pub tree: String,
    pub tree12: String,
    pub commit: String,
    pub lean_toolchain: String,
    pub pack_asset: String,
    pub pack_sha256: String,
    pub pack_size_bytes: u64,
    pub imported_actions: usize,
    pub imported_blobs: usize,
    pub modules_materialized: usize,
    pub lake_traces_written: usize,
    pub verified_manifest_entries: usize,
    pub elapsed_ms: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cas: Option<CasPullStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dep_cones: Option<crate::module_builder::DepConeInstallReport>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrDiffStats {
    pub files_changed: usize,
    pub insertions: usize,
    pub deletions: usize,
    pub net_loc: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrProtectedPathsEval {
    pub configured_protected_paths: Vec<String>,
    pub touched_files: Vec<String>,
    pub touched_protected_paths: Vec<String>,
    pub trust_tier: String,
    pub diff_stats: PrDiffStats,
    pub slop_flags: Vec<String>,
    pub auto_merge_eligible: bool,
    pub changed_declarations: Vec<String>,
}

// --------------------------------------------------------------------------- Validation & Config

pub fn validate_owner_repo(raw: &str) -> Result<String> {
    let trimmed = raw.trim().trim_end_matches('/').trim_end_matches(".git");
    let Some((owner, repo)) = trimmed.split_once('/') else {
        anyhow::bail!("Invalid GitHub repository `{raw}`: expected `OWNER/REPO`");
    };
    anyhow::ensure!(
        !repo.contains('/'),
        "Invalid GitHub repository `{raw}`: expected `OWNER/REPO` with a single `/`"
    );
    let valid_part = |s: &str| {
        !s.is_empty()
            && s != "."
            && s != ".."
            && !s.starts_with('-')
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    };
    anyhow::ensure!(
        valid_part(owner) && valid_part(repo),
        "Invalid GitHub repository `{raw}`: owner and repo must be safe ASCII identifiers"
    );
    Ok(format!("{owner}/{repo}"))
}

pub fn validate_tag(raw: &str) -> Result<String> {
    let t = raw.trim();
    anyhow::ensure!(
        !t.is_empty()
            && !t.starts_with('-')
            && !t.contains("..")
            && !t.starts_with('/')
            && !t.ends_with('/')
            && t.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'/')),
        "Invalid release tag `{raw}`"
    );
    Ok(t.to_string())
}

pub fn validate_asset_name(name: &str) -> Result<&str> {
    let t = name.trim();
    anyhow::ensure!(
        !t.is_empty()
            && t == name
            && !t.starts_with('-')
            && !t.contains("..")
            && t.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
        "Invalid release asset filename `{name}`"
    );
    Ok(t)
}

pub fn validate_sha256_hex(raw: &str) -> Result<String> {
    let s = raw.trim();
    anyhow::ensure!(
        s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()),
        "Invalid SHA-256 hex digest `{raw}`"
    );
    Ok(s.to_ascii_lowercase())
}

pub fn parse_github_owner_repo_from_remote_url(raw_url: &str) -> Option<String> {
    let s = raw_url.trim();
    if s.is_empty() {
        return None;
    }
    let path = if let Some(rest) = s
        .strip_prefix("https://")
        .or_else(|| s.strip_prefix("http://"))
        .or_else(|| s.strip_prefix("ssh://"))
        .or_else(|| s.strip_prefix("git://"))
    {
        let (host_part, path_part) = rest.split_once('/')?;
        let host_no_user = host_part.rsplit('@').next().unwrap_or(host_part);
        let host = host_no_user.split(':').next().unwrap_or(host_no_user);
        if !host.eq_ignore_ascii_case("github.com") {
            return None;
        }
        path_part
    } else if let Some(rest) = s.strip_prefix("git@") {
        let (host, path_part) = rest.split_once(':')?;
        if !host.eq_ignore_ascii_case("github.com") {
            return None;
        }
        path_part
    } else {
        return None;
    };
    let clean = path.trim_matches('/').trim_end_matches(".git");
    validate_owner_repo(clean).ok()
}

pub fn parse_cache_config_toml(toml_str: &str) -> Result<CacheConfig> {
    if toml_str.trim().is_empty() {
        return Ok(CacheConfig::default());
    }
    let parsed: toml::Value =
        toml::from_str(toml_str).context("Failed to parse `turbo-lean.toml`")?;
    let Some(cache_val) = parsed.get("cache") else {
        return Ok(CacheConfig::default());
    };
    // Present-but-non-table FAILS CLOSED: `cache = true` or a `[[cache]]` array used to
    // fall through to the defaults with no error, silently ignoring the config.
    let Some(table) = cache_val.as_table() else {
        anyhow::bail!(
            "`cache` must be a `[cache]` table in `turbo-lean.toml`; a non-table value \
             would silently fall back to the defaults"
        );
    };
    let opt_bool = |key: &str| -> Result<bool> {
        match table.get(key) {
            None => Ok(false),
            Some(v) => v
                .as_bool()
                .ok_or_else(|| anyhow::anyhow!("`[cache] {key}` must be a boolean")),
        }
    };
    let auto_pull = opt_bool("auto_pull")?;
    let dep_cones = opt_bool("dep_cones")?;
    let repo = match table.get("repo") {
        None => None,
        Some(v) => {
            let s = v
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("`[cache] repo` must be a string"))?;
            if s.trim().is_empty() {
                None
            } else {
                Some(validate_owner_repo(s)?)
            }
        }
    };
    let opt_str = |key: &str, validate: fn(&str) -> Result<String>| -> Result<Option<String>> {
        match table.get(key) {
            None => Ok(None),
            Some(v) => {
                let s = v
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("`[cache] {key}` must be a string"))?;
                if s.trim().is_empty() {
                    Ok(None)
                } else {
                    validate(s).map(Some)
                }
            }
        }
    };
    Ok(CacheConfig {
        auto_pull,
        repo,
        tag: opt_str("tag", validate_tag)?,
        url: opt_str("url", validate_cas_url)?,
        branch: opt_str("branch", validate_cas_branch)?,
        dep_cones,
    })
}

pub fn parse_verify_config_toml(toml_str: &str) -> Result<VerifyConfig> {
    if toml_str.trim().is_empty() {
        return Ok(VerifyConfig::default());
    }
    let parsed: toml::Value =
        toml::from_str(toml_str).context("Failed to parse `turbo-lean.toml`")?;
    let Some(verify_val) = parsed.get("verify") else {
        return Ok(VerifyConfig::default());
    };
    // Present-but-non-table FAILS CLOSED: pr-verify reads `[verify]` strictly from
    // --base's config, and `verify = true` or a `[[verify]]` array used to fall
    // through to the defaults — silently DISABLING protected-path enforcement.
    let Some(table) = verify_val.as_table() else {
        anyhow::bail!(
            "`verify` must be a `[verify]` table in `turbo-lean.toml`; a non-table \
             value would silently disable protected-path enforcement"
        );
    };
    let protected_paths = match table.get("protected_paths") {
        None => Vec::new(),
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| {
                anyhow::anyhow!("`[verify] protected_paths` must be an array of glob strings")
            })?;
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let s = item.as_str().ok_or_else(|| {
                    anyhow::anyhow!("`[verify] protected_paths` entries must be strings")
                })?;
                let norm = normalize_rel_path(s);
                if !norm.is_empty() {
                    out.push(norm);
                }
            }
            out
        }
    };
    let parse_usize_opt = |key: &str, default_val: usize| -> Result<usize> {
        match table.get(key) {
            None => Ok(default_val),
            Some(v) => {
                let raw = v.as_integer().ok_or_else(|| {
                    anyhow::anyhow!("`[verify] {key}` must be a non-negative integer")
                })?;
                anyhow::ensure!(
                    raw >= 0,
                    "`[verify] {key}` must be non-negative (got {raw})"
                );
                usize::try_from(raw)
                    .map_err(|_| anyhow::anyhow!("`[verify] {key}` overflows usize ({raw})"))
            }
        }
    };
    let max_mechanical_net_loc =
        parse_usize_opt("max_mechanical_net_loc", DEFAULT_MAX_MECHANICAL_NET_LOC)?;
    let max_mechanical_files =
        parse_usize_opt("max_mechanical_files", DEFAULT_MAX_MECHANICAL_FILES)?;
    Ok(VerifyConfig {
        protected_paths,
        max_mechanical_net_loc,
        max_mechanical_files,
    })
}

/// Resolve the Lean project directory from `--project-dir`: prefers `project_dir` itself if it
/// contains a Lean marker (`lean-toolchain`, `lakefile.lean`, `lakefile.toml`, `lake-manifest.json`),
/// else falls back to `<project_dir>/lean` when that subdirectory contains one (e.g. `Th0rgal/turbo-lean`).
pub fn resolve_lean_project_dir(project_dir: &Path) -> PathBuf {
    let canon = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let has_marker = |d: &Path| {
        d.join("lean-toolchain").is_file()
            || d.join("lakefile.lean").is_file()
            || d.join("lakefile.toml").is_file()
            || d.join("lake-manifest.json").is_file()
    };
    if has_marker(&canon) {
        return canon;
    }
    let lean_sub = canon.join("lean");
    if has_marker(&lean_sub) {
        return lean_sub;
    }
    canon
}

fn read_cache_config(project_dir: &Path, config_rev: Option<&str>) -> Result<CacheConfig> {
    let cfg_opt = splitter::read_project_config(project_dir, config_rev)?;
    match cfg_opt {
        Some(txt) => parse_cache_config_toml(&txt),
        None => Ok(CacheConfig::default()),
    }
}

/// Resolve canonical upstream `OWNER/REPO`:
/// `explicit_repo` (when `allow_explicit_override`) -> `[cache] repo` in `turbo-lean.toml`
/// (pinned to `config_rev` when provided) -> git remote `upstream` -> git remote `origin` ->
/// `GITHUB_REPOSITORY`.
pub fn resolve_canonical_repo(
    explicit_repo: Option<&str>,
    project_dir: &Path,
    config_rev: Option<&str>,
    allow_explicit_override: bool,
) -> Result<String> {
    if allow_explicit_override {
        if let Some(raw) = explicit_repo.filter(|s| !s.trim().is_empty()) {
            return validate_owner_repo(raw);
        }
    }
    let cfg = read_cache_config(project_dir, config_rev)?;
    if let Some(repo) = cfg.repo {
        return Ok(repo);
    }
    for remote in ["upstream", "origin"] {
        if let Ok(out) = run_git_readonly(
            project_dir,
            &["config", "--get", &format!("remote.{remote}.url")],
            config_rev.is_some(),
        ) {
            if out.status.success() {
                let raw = String::from_utf8_lossy(&out.stdout);
                if let Some(repo) = parse_github_owner_repo_from_remote_url(&raw) {
                    return Ok(repo);
                }
            }
        }
    }
    if let Ok(gh_repo) = std::env::var("GITHUB_REPOSITORY") {
        if !gh_repo.trim().is_empty() {
            return validate_owner_repo(&gh_repo);
        }
    }
    anyhow::bail!(
        "Could not resolve canonical GitHub `OWNER/REPO` from `--repo`, `[cache] repo`, git `upstream`/`origin`, or `GITHUB_REPOSITORY`"
    )
}

// --------------------------------------------------------------------------- Path Glob & Protected Paths

fn normalize_rel_path(raw: &str) -> String {
    let mut s = raw.trim().replace('\\', "/");
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    s.trim_start_matches('/').to_string()
}

/// Single path-segment glob matcher (`*` matches 0+ non-`/` chars, `?` matches 1 non-`/` char).
fn segment_glob_match(pat: &str, seg: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let s: Vec<char> = seg.chars().collect();
    let (m, n) = (p.len(), s.len());
    let mut dp = vec![vec![false; n + 1]; m + 1];
    dp[0][0] = true;
    for i in 1..=m {
        if p[i - 1] == '*' {
            dp[i][0] = dp[i - 1][0];
        }
    }
    for i in 1..=m {
        for j in 1..=n {
            dp[i][j] = match p[i - 1] {
                '*' => dp[i - 1][j] || dp[i][j - 1],
                '?' => dp[i - 1][j - 1],
                c => c == s[j - 1] && dp[i - 1][j - 1],
            };
        }
    }
    dp[m][n]
}

/// Segment-aware path glob matcher supporting `**` (zero or more directory segments), `*`, and `?`.
/// Examples:
/// - `TRUSTED.md` matches `TRUSTED.md` only
/// - `**/Spec/**` matches `Spec/Foo.lean`, `a/Spec/b/c.lean`
/// - `**/Spec.lean` matches `Spec.lean`, `lean/TurboLean/Spec.lean`
/// - `.github/**` matches `.github/workflows/ci.yml`
pub fn path_glob_match(pattern: &str, path: &str) -> bool {
    let norm_pat = normalize_rel_path(pattern);
    let norm_path = normalize_rel_path(path);
    if norm_pat.is_empty() || norm_path.is_empty() {
        return false;
    }
    let pat_segs: Vec<&str> = norm_pat.split('/').filter(|s| !s.is_empty()).collect();
    let path_segs: Vec<&str> = norm_path.split('/').filter(|s| !s.is_empty()).collect();
    let (m, n) = (pat_segs.len(), path_segs.len());
    let mut dp = vec![vec![false; n + 1]; m + 1];
    dp[0][0] = true;
    for i in 1..=m {
        if pat_segs[i - 1] == "**" {
            dp[i][0] = dp[i - 1][0];
        }
    }
    for i in 1..=m {
        for j in 1..=n {
            if pat_segs[i - 1] == "**" {
                // `**` matches zero segments (`dp[i-1][j]`) or consumes one more segment (`dp[i][j-1]`).
                dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
            } else if segment_glob_match(pat_segs[i - 1], path_segs[j - 1]) {
                dp[i][j] = dp[i - 1][j - 1];
            }
        }
    }
    dp[m][n]
}

fn parse_nul_delimited_paths(bytes: &[u8]) -> Vec<String> {
    bytes
        .split(|&b| b == 0)
        .filter(|s| !s.is_empty())
        .map(|s| normalize_rel_path(&String::from_utf8_lossy(s)))
        .filter(|s| !s.is_empty())
        .collect()
}

fn is_lake_internal_path(rel_path: &str) -> bool {
    rel_path == ".lake" || rel_path.starts_with(".lake/") || rel_path.contains("/.lake/")
}

const DOC_SUBDIR_ALLOWED_EXTS: &[&str] = &[
    ".md", ".txt", ".rst", ".adoc", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".pdf",
    ".bib", ".tex",
];

fn has_allowed_doc_subdir_ext(norm_path: &str) -> bool {
    let lower = norm_path.to_ascii_lowercase();
    DOC_SUBDIR_ALLOWED_EXTS
        .iter()
        .any(|ext| lower.ends_with(ext))
}

fn is_plain_license_filename(norm_path: &str) -> bool {
    let fname = norm_path.rsplit('/').next().unwrap_or(norm_path);
    if !segment_glob_match("LICENSE*", fname) {
        return false;
    }
    match fname.rsplit_once('.') {
        None => true,
        Some((_, ext)) => matches!(
            ext.to_ascii_lowercase().as_str(),
            "md" | "txt" | "rst" | "adoc" | "mit" | "apache" | "bsd"
        ),
    }
}

/// Returns `true` when `rel_path` is non-code documentation matching [`DOC_PATH_GLOBS`]
/// (`*.md`, `docs/**`, `SPEC_CARDS/**`, `roadmap/**`, `LICENSE*`). Code or script files placed
/// inside `docs/**`, `SPEC_CARDS/**`, or `roadmap/**` (such as `docs/Exploit.lean` or
/// `docs/tool.py`) return `false` so they never bypass `audited_lean_files` as `docs_only`.
/// Callers must always check `effective_protected_paths` first so `TRUSTED.md`, `.github/**`,
/// etc. stay fail-closed.
pub fn is_doc_path(rel_path: &str) -> bool {
    let norm = normalize_rel_path(rel_path);
    if norm.is_empty() {
        return false;
    }
    if path_glob_match("*.md", &norm) || path_glob_match("**/*.md", &norm) {
        return true;
    }
    if (path_glob_match("LICENSE*", &norm) || path_glob_match("**/LICENSE*", &norm))
        && is_plain_license_filename(&norm)
    {
        return true;
    }
    if (path_glob_match("docs/**", &norm)
        || path_glob_match("SPEC_CARDS/**", &norm)
        || path_glob_match("roadmap/**", &norm))
        && has_allowed_doc_subdir_ext(&norm)
    {
        return true;
    }
    false
}

fn strip_lean_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_str = false;
    let mut escaped = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
        } else if b == b'"' {
            in_str = true;
            i += 1;
        } else if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            return &line[..i];
        } else {
            i += 1;
        }
    }
    line
}

fn has_lean_attr_token(code: &str, attr_name: &str) -> bool {
    let mut rest = code;
    while let Some(pos) = rest.find('[') {
        let before = &rest[..pos];
        let is_attr_open = before.ends_with('@')
            || before
                .trim_end()
                .rsplit_once(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map(|(_, tok)| tok == "attribute")
                .unwrap_or_else(|| before.trim() == "attribute");
        let after = &rest[pos + 1..];
        if is_attr_open {
            let body = match after.find(']') {
                Some(end) => &after[..end],
                None => after,
            };
            for entry in body.split(',') {
                let mut toks = entry.split_whitespace();
                let first = toks.next().unwrap_or("");
                let target = if matches!(first, "local" | "scoped") {
                    toks.next().unwrap_or("")
                } else {
                    first
                };
                if target == attr_name {
                    return true;
                }
            }
        }
        rest = after;
    }
    false
}

/// Scan a single added `.lean` line (without leading diff `+`) for option or attribute escalations.
pub fn scan_lean_added_line_escalations(added_line: &str) -> Vec<&'static str> {
    let code = strip_lean_line_comment(added_line).trim();
    if code.is_empty() {
        return Vec::new();
    }
    let mut flags = Vec::new();
    if code.contains("maxHeartbeats") {
        flags.push("maxHeartbeats");
    }
    if code.contains("maxRecDepth") {
        flags.push("maxRecDepth");
    }
    if code.contains("skipKernelTC") {
        flags.push("skipKernelTC");
    }
    if code.contains("trustCompiler") {
        flags.push("trustCompiler");
    }
    if let Some(idx) = code.find("linter.") {
        if code[idx + "linter.".len()..].contains("false") {
            flags.push("linter.false");
        }
    }
    if code.contains("@[implemented_by") || has_lean_attr_token(code, "implemented_by") {
        flags.push("@[implemented_by");
    }
    if code.contains("@[extern") || has_lean_attr_token(code, "extern") {
        flags.push("@[extern");
    }
    if code.contains("@[csimp") || has_lean_attr_token(code, "csimp") {
        flags.push("@[csimp");
    }
    flags
}

fn parse_nul_delimited_numstat(bytes: &[u8]) -> Vec<(usize, usize, String)> {
    let mut out = Vec::new();
    for rec in bytes.split(|&b| b == 0).filter(|s| !s.is_empty()) {
        let s = String::from_utf8_lossy(rec);
        let mut parts = s.splitn(3, '\t');
        let (Some(ins_s), Some(del_s), Some(raw_path)) =
            (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let path = normalize_rel_path(raw_path);
        if path.is_empty() {
            continue;
        }
        let ins = ins_s.trim().parse::<usize>().unwrap_or(0);
        let del = del_s.trim().parse::<usize>().unwrap_or(0);
        out.push((ins, del, path));
    }
    out
}

fn scan_unified_lean_diff_escalations(diff_text: &str) -> BTreeSet<(String, &'static str)> {
    let mut found = BTreeSet::new();
    let mut current_file: Option<String> = None;
    for raw_line in diff_text.lines() {
        if let Some(rest) = raw_line.strip_prefix("+++ ") {
            let trimmed = rest.trim();
            if trimmed == "/dev/null" {
                current_file = None;
            } else {
                let p = trimmed.strip_prefix("b/").unwrap_or(trimmed);
                let norm = normalize_rel_path(p);
                current_file = (!norm.is_empty()).then_some(norm);
            }
            continue;
        }
        if raw_line.starts_with("diff --git ") || raw_line.starts_with("--- ") {
            continue;
        }
        if let Some(added) = raw_line.strip_prefix('+') {
            if let Some(ref file) = current_file {
                if file.ends_with(".lean") {
                    for kind in scan_lean_added_line_escalations(added) {
                        found.insert((file.clone(), kind));
                    }
                }
            }
        }
    }
    found
}

/// Evaluate [`IMPLICIT_PROTECTED_PATHS`] unioned with `[verify] protected_paths` (read strictly
/// from `--base`'s `turbo-lean.toml`) against all files touched between `--base` and the current
/// working tree (tracked diffs + untracked files), classify `trust_tier` across 3 tiers
/// (`"docs_only"`, `"mechanical_only"`, `"spec_or_tcb_delta"`), and compute anti-slop metrics.
pub fn evaluate_pr_protected_paths(
    project_dir: &Path,
    base: &str,
    interface_drift: bool,
    statement_edited_theorems: &[String],
    audited_lean_files: &BTreeMap<String, String>,
) -> Result<PrProtectedPathsEval> {
    anyhow::ensure!(
        !base.trim().is_empty() && !base.starts_with('-'),
        "Invalid `--base` ref `{base}`"
    );
    let base_cfg_text = splitter::read_project_config(project_dir, Some(base))?;
    let verify_cfg = match base_cfg_text {
        Some(ref txt) => parse_verify_config_toml(txt)?,
        None => VerifyConfig::default(),
    };
    let effective_protected = verify_cfg.effective_protected_paths();

    let canon_proj = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let toplevel_out = run_git_readonly(&canon_proj, &["rev-parse", "--show-toplevel"], true)?;
    anyhow::ensure!(
        toplevel_out.status.success(),
        "`git rev-parse --show-toplevel` failed in `{}`: {}",
        canon_proj.display(),
        String::from_utf8_lossy(&toplevel_out.stderr).trim()
    );
    let toplevel = PathBuf::from(String::from_utf8_lossy(&toplevel_out.stdout).trim());
    let canon_top = toplevel.canonicalize().unwrap_or(toplevel);

    // 1. Tracked changes from `<base>` to the working tree (`--no-renames` emits both old & new paths).
    let diff_out = run_git_readonly(
        &canon_top,
        &["diff", "--name-only", "--no-renames", "-z", base, "--"],
        true,
    )?;
    anyhow::ensure!(
        diff_out.status.success(),
        "`git diff --name-only --no-renames -z {base} --` failed: {}",
        String::from_utf8_lossy(&diff_out.stderr).trim()
    );
    let tracked_touched: BTreeSet<String> = parse_nul_delimited_paths(&diff_out.stdout)
        .into_iter()
        .collect();
    let mut touched_set: BTreeSet<String> = tracked_touched.clone();

    // 2. Untracked non-ignored files in the working tree (excluding `.lake/` build/package dirs).
    let untracked_out = run_git_readonly(
        &canon_top,
        &["ls-files", "--others", "--exclude-standard", "-z"],
        true,
    )?;
    anyhow::ensure!(
        untracked_out.status.success(),
        "`git ls-files --others --exclude-standard -z` failed: {}",
        String::from_utf8_lossy(&untracked_out.stderr).trim()
    );
    let mut untracked_only: BTreeSet<String> = BTreeSet::new();
    for rel in parse_nul_delimited_paths(&untracked_out.stdout) {
        if !is_lake_internal_path(&rel) {
            if !tracked_touched.contains(&rel) {
                untracked_only.insert(rel.clone());
            }
            touched_set.insert(rel);
        }
    }

    let proj_prefix = canon_proj
        .strip_prefix(&canon_top)
        .ok()
        .map(|p| normalize_rel_path(&p.to_string_lossy()))
        .filter(|s| !s.is_empty());

    let audited_norm: HashSet<String> = audited_lean_files
        .keys()
        .map(|k| normalize_rel_path(k))
        .filter(|k| !k.is_empty())
        .collect();

    let project_rel_of = |rel: &str| -> Option<String> {
        proj_prefix
            .as_deref()
            .and_then(|pfx| rel.strip_prefix(&format!("{pfx}/")))
            .map(str::to_string)
    };

    let mut touched_protected: BTreeSet<String> = BTreeSet::new();
    for rel in &touched_set {
        let proj_rel = project_rel_of(rel);
        let matched = effective_protected.iter().any(|pat| {
            path_glob_match(pat, rel)
                || proj_rel.as_deref().is_some_and(|pr| path_glob_match(pat, pr))
        });
        if matched {
            touched_protected.insert(rel.clone());
        }
    }

    let is_non_protected_doc = |rel: &str| -> bool {
        if touched_protected.contains(rel) {
            return false;
        }
        let proj_rel = project_rel_of(rel);
        is_doc_path(rel) || proj_rel.as_deref().is_some_and(is_doc_path)
    };

    let is_audited_lean = |rel: &str| -> bool {
        let mapped_rel = match proj_prefix.as_deref() {
            Some(pfx) => rel.strip_prefix(&format!("{pfx}/")),
            None => Some(rel),
        };
        mapped_rel.is_some_and(|mr| {
            mr.ends_with(".lean")
                && !path_glob_match("lakefile.lean", mr)
                && !path_glob_match("**/lakefile.lean", mr)
                && audited_norm.contains(mr)
        })
    };

    let has_unaudited_non_doc_delta = touched_set
        .iter()
        .any(|rel| !is_audited_lean(rel) && !is_non_protected_doc(rel));

    let touched_protected_paths: Vec<String> = touched_protected.iter().cloned().collect();
    let pinned_statements_changed = interface_drift || !statement_edited_theorems.is_empty();
    let trust_tier = if touched_protected_paths.is_empty()
        && !pinned_statements_changed
        && !has_unaudited_non_doc_delta
    {
        if !touched_set.is_empty() && touched_set.iter().all(|rel| is_non_protected_doc(rel)) {
            TRUST_TIER_DOCS_ONLY.to_string()
        } else {
            TRUST_TIER_MECHANICAL_ONLY.to_string()
        }
    } else {
        TRUST_TIER_SPEC_OR_TCB_DELTA.to_string()
    };

    // 3. Compute `diff_stats` across non-doc files vs `base` (tracked numstat + untracked files).
    let numstat_out = run_git_readonly(
        &canon_top,
        &["diff", "--numstat", "--no-renames", "-z", base, "--"],
        true,
    )?;
    anyhow::ensure!(
        numstat_out.status.success(),
        "`git diff --numstat --no-renames -z {base} --` failed: {}",
        String::from_utf8_lossy(&numstat_out.stderr).trim()
    );
    let mut non_doc_insertions: usize = 0;
    let mut non_doc_deletions: usize = 0;
    for (ins, del, rel) in parse_nul_delimited_numstat(&numstat_out.stdout) {
        if !is_lake_internal_path(&rel) && !is_non_protected_doc(&rel) {
            non_doc_insertions = non_doc_insertions.saturating_add(ins);
            non_doc_deletions = non_doc_deletions.saturating_add(del);
        }
    }
    for rel in &untracked_only {
        if !is_non_protected_doc(rel) {
            if let Ok(bytes) = fs::read(canon_top.join(rel)) {
                let line_count = if bytes.is_empty() {
                    0
                } else {
                    let nl = bytes.iter().filter(|&&b| b == b'\n').count();
                    if bytes.last() == Some(&b'\n') {
                        nl
                    } else {
                        nl + 1
                    }
                };
                non_doc_insertions = non_doc_insertions.saturating_add(line_count);
            }
        }
    }
    let non_doc_files_changed = touched_set
        .iter()
        .filter(|rel| !is_non_protected_doc(rel))
        .count();
    let net_loc = (non_doc_insertions as i64) - (non_doc_deletions as i64);
    let diff_stats = PrDiffStats {
        files_changed: non_doc_files_changed,
        insertions: non_doc_insertions,
        deletions: non_doc_deletions,
        net_loc,
    };

    // 4. Scan added `+` lines in `.lean` diffs vs `base` (plus new untracked `.lean` files).
    let tracked_lean_paths: Vec<&str> = tracked_touched
        .iter()
        .map(String::as_str)
        .filter(|p| p.ends_with(".lean"))
        .collect();
    let mut lean_escalations: BTreeSet<(String, &'static str)> = BTreeSet::new();
    if !tracked_lean_paths.is_empty() {
        let mut args = vec![
            "-c",
            "core.quotePath=false",
            "diff",
            "--unified=0",
            "--no-color",
            "--no-ext-diff",
            "--no-renames",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            base,
            "--",
        ];
        args.extend(tracked_lean_paths);
        let patch_out = run_git_readonly(&canon_top, &args, true)?;
        anyhow::ensure!(
            patch_out.status.success(),
            "`git diff --unified=0 {base}` failed: {}",
            String::from_utf8_lossy(&patch_out.stderr).trim()
        );
        let diff_text = String::from_utf8_lossy(&patch_out.stdout);
        lean_escalations.extend(scan_unified_lean_diff_escalations(&diff_text));
    }
    for rel in &untracked_only {
        if rel.ends_with(".lean") {
            if let Ok(content) = fs::read_to_string(canon_top.join(rel)) {
                for line in content.lines() {
                    for kind in scan_lean_added_line_escalations(line) {
                        lean_escalations.insert((rel.clone(), kind));
                    }
                }
            }
        }
    }

    let mut slop_flags = Vec::new();
    if trust_tier == TRUST_TIER_MECHANICAL_ONLY {
        if diff_stats.net_loc > verify_cfg.max_mechanical_net_loc as i64 {
            slop_flags.push(format!(
                "max_mechanical_net_loc_exceeded: net_loc={} > max={}",
                diff_stats.net_loc, verify_cfg.max_mechanical_net_loc
            ));
        }
        if diff_stats.files_changed > verify_cfg.max_mechanical_files {
            slop_flags.push(format!(
                "max_mechanical_files_exceeded: files_changed={} > max={}",
                diff_stats.files_changed, verify_cfg.max_mechanical_files
            ));
        }
        for (file, kind) in lean_escalations {
            slop_flags.push(format!("lean_escalation:{kind}:{file}"));
        }
    }

    let auto_merge_eligible = matches!(
        trust_tier.as_str(),
        TRUST_TIER_DOCS_ONLY | TRUST_TIER_MECHANICAL_ONLY
    ) && slop_flags.is_empty();
    let changed_declarations = statement_edited_theorems.to_vec();

    Ok(PrProtectedPathsEval {
        configured_protected_paths: effective_protected,
        touched_files: touched_set.into_iter().collect(),
        touched_protected_paths,
        trust_tier,
        diff_stats,
        slop_flags,
        auto_merge_eligible,
        changed_declarations,
    })
}

// --------------------------------------------------------------------------- Hardened Git & `gh`

fn run_git_readonly(
    dir: &Path,
    args: &[&str],
    strict_min_git: bool,
) -> Result<std::process::Output> {
    match crate::trusted_tools::git(dir) {
        Ok(mut cmd) => Ok(cmd
            .arg("-C")
            .arg(dir)
            .args(args)
            .output()
            .with_context(|| format!("Failed to run `git {:?}`", args))?),
        Err(strict_err) => {
            if strict_min_git {
                return Err(strict_err);
            }
            let mut cmd = crate::trusted_tools::system_command("git")
                .with_context(|| format!("Failed to locate system git ({strict_err})"))?;
            cmd.env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_TERMINAL_PROMPT", "0")
                .env("GIT_NO_LAZY_FETCH", "1")
                .args([
                    "-c",
                    "core.fsmonitor=false",
                    "-c",
                    "core.hooksPath=/dev/null",
                    "-c",
                    "protocol.ext.allow=never",
                ])
                .arg("-C")
                .arg(dir)
                .args(args);
            Ok(cmd
                .output()
                .with_context(|| format!("Failed to run fallback `git {:?}`", args))?)
        }
    }
}

fn git_stdout_trimmed_with_policy(
    dir: &Path,
    args: &[&str],
    strict_min_git: bool,
) -> Result<String> {
    let out = run_git_readonly(dir, args, strict_min_git)?;
    anyhow::ensure!(
        out.status.success(),
        "`git {}` failed in `{}`: {}",
        args.join(" "),
        dir.display(),
        String::from_utf8_lossy(&out.stderr).trim()
    );
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn git_stdout_trimmed(dir: &Path, args: &[&str]) -> Result<String> {
    git_stdout_trimmed_with_policy(dir, args, false)
}

fn resolve_gh_bin(project_dir: &Path) -> Result<PathBuf> {
    if let Ok(raw) = std::env::var("TURBO_LEAN_GH_BIN") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            return crate::trusted_tools::outside_checkout(Path::new(trimmed), project_dir)
                .context("`TURBO_LEAN_GH_BIN` must be an executable outside the checkout");
        }
    }
    let mut search_dirs: Vec<PathBuf> = Vec::new();
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            if dir.is_absolute() && !search_dirs.contains(&dir) {
                search_dirs.push(dir);
            }
        }
    }
    for std_dir in [
        "/usr/bin",
        "/usr/local/bin",
        "/opt/homebrew/bin",
        "/run/current-system/sw/bin",
    ] {
        let p = PathBuf::from(std_dir);
        if !search_dirs.contains(&p) {
            search_dirs.push(p);
        }
    }
    for dir in search_dirs {
        let cand = dir.join("gh");
        if let Ok(ok_path) = crate::trusted_tools::outside_checkout(&cand, project_dir) {
            return Ok(ok_path);
        }
    }
    anyhow::bail!("`gh` CLI not found outside checkout; install GitHub CLI (`gh`)")
}

fn run_gh(project_dir: &Path, args: &[&str]) -> Result<std::process::Output> {
    let gh = resolve_gh_bin(project_dir)?;
    Command::new(&gh)
        .args(args)
        .current_dir(project_dir)
        .output()
        .with_context(|| format!("Failed to invoke `{}` {:?}", gh.display(), args))
}

fn read_github_token() -> Option<String> {
    for var in ["GH_TOKEN", "GITHUB_TOKEN"] {
        if let Ok(val) = std::env::var(var) {
            let t = val.trim();
            if !t.is_empty() {
                return Some(t.to_string());
            }
        }
    }
    None
}

fn read_proxy_url() -> Option<String> {
    std::env::var("LEANCI_CACHE_PROXY_URL")
        .ok()
        .map(|s| s.trim().trim_end_matches('/').to_string())
        .filter(|s| !s.is_empty() && (s.starts_with("http://") || s.starts_with("https://")))
}

fn read_proxy_token() -> Option<String> {
    for var in ["LEANCI_CACHE_PROXY_TOKEN", "TURBO_LEAN_REMOTE_TOKEN"] {
        if let Ok(val) = std::env::var(var) {
            let t = val.trim();
            if !t.is_empty() {
                return Some(t.to_string());
            }
        }
    }
    None
}

// --------------------------------------------------------------------------- HTTP / Streaming I/O

#[derive(Debug)]
enum DownloadOutcome {
    Ok { bytes: u64, sha256: String },
    NotFound,
}

fn sha256_file(path: &Path) -> Result<(u64, String)> {
    let mut f = fs::File::open(path)
        .with_context(|| format!("Failed to open `{}` for SHA-256", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    let mut total = 0u64;
    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        total += n as u64;
    }
    Ok((total, pack::encode_hex_bytes(&hasher.finalize())))
}

fn url_host_lowercase(url: &str) -> Option<String> {
    let (_, rest) = url.trim().split_once("://")?;
    let authority = rest.split(['/', '?', '#']).next()?;
    if authority.contains(['@', '\\']) {
        return None;
    }
    let host = if authority.starts_with('[') {
        authority.split(']').next()?.trim_start_matches('[')
    } else {
        authority.split(':').next()?
    };
    (!host.is_empty()).then(|| host.to_ascii_lowercase())
}

fn resolve_redirect_url(current_url: &str, location: &str, require_https: bool) -> Result<String> {
    let loc = location.trim();
    anyhow::ensure!(!loc.is_empty(), "Empty HTTP redirect Location header");
    let next = if loc.starts_with("https://") || loc.starts_with("http://") {
        loc.to_string()
    } else if loc.starts_with('/') {
        let (scheme, rest) = current_url
            .split_once("://")
            .ok_or_else(|| anyhow::anyhow!("Invalid current URL `{current_url}`"))?;
        let authority = rest.split(['/', '?', '#']).next().unwrap_or("");
        format!("{scheme}://{authority}{loc}")
    } else {
        anyhow::bail!("Unsupported redirect Location `{loc}`");
    };
    if require_https {
        anyhow::ensure!(
            next.starts_with("https://"),
            "Refusing insecure HTTPS -> non-HTTPS redirect to `{next}`"
        );
    }
    Ok(next)
}

fn stream_reader_to_file_sha256(
    reader: impl Read,
    dest: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<(u64, String)> {
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let tmp = dest.with_extension(format!("part.{}", pack::next_tmp_id()));
    let res = (|| -> Result<(u64, String)> {
        let mut f = fs::File::create(&tmp)?;
        let mut limited = reader.take(max_bytes.saturating_add(1));
        let mut hasher = Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        let mut total = 0u64;
        loop {
            let n = limited.read(&mut buf)?;
            if n == 0 {
                break;
            }
            total = total.saturating_add(n as u64);
            if total > max_bytes {
                anyhow::bail!("{label} exceeded maximum download limit ({max_bytes} bytes)");
            }
            f.write_all(&buf[..n])?;
            hasher.update(&buf[..n]);
        }
        f.flush()?;
        drop(f);
        fs::rename(&tmp, dest)?;
        Ok((total, pack::encode_hex_bytes(&hasher.finalize())))
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

/// Download a URL anonymously (zero credentials) following up to `MAX_REDIRECTS` redirects.
/// Enforces no HTTPS -> HTTP downgrade when `require_https` is true.
fn download_url_anonymous_to_file(
    initial_url: &str,
    dest: &Path,
    max_bytes: u64,
    connect_timeout_secs: u64,
    read_timeout_secs: u64,
    require_https: bool,
) -> Result<DownloadOutcome> {
    if require_https {
        anyhow::ensure!(
            initial_url.starts_with("https://"),
            "Expected https:// URL, got `{initial_url}`"
        );
    }
    let agent = ureq::AgentBuilder::new()
        .timeout_connect(Duration::from_secs(connect_timeout_secs.max(1)))
        .timeout(Duration::from_secs(read_timeout_secs.max(5)))
        .redirects(0)
        .build();
    let mut url = initial_url.to_string();
    for _ in 0..=MAX_REDIRECTS {
        let call = agent
            .get(&url)
            .set("User-Agent", "turbo-lean-cache-sync")
            .call();
        match call {
            Ok(resp) => {
                let status = resp.status();
                if matches!(status, 301 | 302 | 303 | 307 | 308) {
                    let loc = resp
                        .header("Location")
                        .ok_or_else(|| anyhow::anyhow!("HTTP {status} without Location header"))?;
                    url = resolve_redirect_url(&url, loc, require_https)?;
                    continue;
                }
                if status == 404 {
                    return Ok(DownloadOutcome::NotFound);
                }
                if status != 200 {
                    anyhow::bail!("GET {url} returned HTTP {status}");
                }
                let (bytes, sha256) =
                    stream_reader_to_file_sha256(resp.into_reader(), dest, max_bytes, &url)?;
                return Ok(DownloadOutcome::Ok { bytes, sha256 });
            }
            Err(ureq::Error::Status(code, resp)) => {
                if matches!(code, 301 | 302 | 303 | 307 | 308) {
                    let loc = resp
                        .header("Location")
                        .ok_or_else(|| anyhow::anyhow!("HTTP {code} without Location header"))?;
                    url = resolve_redirect_url(&url, loc, require_https)?;
                    continue;
                }
                if code == 404 {
                    return Ok(DownloadOutcome::NotFound);
                }
                anyhow::bail!("GET {url} returned HTTP {code}");
            }
            Err(ureq::Error::Transport(e)) => {
                anyhow::bail!("HTTP GET {url} transport error: {e}");
            }
        }
    }
    anyhow::bail!("Too many redirects (> {MAX_REDIRECTS}) while downloading {initial_url}")
}

/// Authenticated GitHub Releases API download for private repositories.
/// Sends `Authorization: Bearer <token>` strictly to `api.github.com` and drops it before
/// following the signed `https://` asset redirect (modeled on `orb_release.py`).
fn download_github_api_asset_to_file(
    repo: &str,
    tag: &str,
    asset_name: &str,
    token: &str,
    dest: &Path,
    max_bytes: u64,
) -> Result<DownloadOutcome> {
    validate_asset_name(asset_name)?;
    let agent = ureq::AgentBuilder::new()
        .timeout_connect(Duration::from_secs(10))
        .timeout(Duration::from_secs(120))
        .redirects(0)
        .build();
    let release_url = format!("https://api.github.com/repos/{repo}/releases/tags/{tag}");
    anyhow::ensure!(
        url_host_lowercase(&release_url).as_deref() == Some("api.github.com"),
        "Refusing to send GitHub token to non-API host"
    );
    let rel_resp = match agent
        .get(&release_url)
        .set("Accept", "application/vnd.github+json")
        .set("X-GitHub-Api-Version", "2022-11-28")
        .set("User-Agent", "turbo-lean-cache-sync")
        .set("Authorization", &format!("Bearer {token}"))
        .call()
    {
        Ok(r) => r,
        Err(ureq::Error::Status(404, _)) => return Ok(DownloadOutcome::NotFound),
        Err(ureq::Error::Status(code, _)) => {
            anyhow::bail!("GitHub API GET {release_url} returned HTTP {code}");
        }
        Err(ureq::Error::Transport(e)) => {
            anyhow::bail!("GitHub API GET {release_url} transport error: {e}");
        }
    };
    let mut rel_body = Vec::new();
    rel_resp
        .into_reader()
        .take(MAX_INDEX_BYTES)
        .read_to_end(&mut rel_body)?;
    let rel_json: serde_json::Value =
        serde_json::from_slice(&rel_body).context("Invalid GitHub release JSON")?;
    let asset_id = rel_json
        .get("assets")
        .and_then(|v| v.as_array())
        .and_then(|arr| {
            arr.iter().find_map(|a| {
                if a.get("name").and_then(|n| n.as_str()) == Some(asset_name) {
                    a.get("id").and_then(|id| id.as_u64())
                } else {
                    None
                }
            })
        });
    let Some(asset_id) = asset_id else {
        return Ok(DownloadOutcome::NotFound);
    };
    let asset_api_url = format!("https://api.github.com/repos/{repo}/releases/assets/{asset_id}");
    anyhow::ensure!(
        url_host_lowercase(&asset_api_url).as_deref() == Some("api.github.com"),
        "Refusing to send GitHub token to non-API host"
    );
    let call = agent
        .get(&asset_api_url)
        .set("Accept", "application/octet-stream")
        .set("X-GitHub-Api-Version", "2022-11-28")
        .set("User-Agent", "turbo-lean-cache-sync")
        .set("Authorization", &format!("Bearer {token}"))
        .call();
    match call {
        Ok(resp) => {
            let status = resp.status();
            if matches!(status, 301 | 302 | 303 | 307 | 308) {
                let loc = resp
                    .header("Location")
                    .ok_or_else(|| anyhow::anyhow!("GitHub asset redirect missing Location"))?;
                let next = resolve_redirect_url(&asset_api_url, loc, true)?;
                return download_url_anonymous_to_file(&next, dest, max_bytes, 10, 120, true);
            }
            if status == 404 {
                return Ok(DownloadOutcome::NotFound);
            }
            if status != 200 {
                anyhow::bail!("GitHub asset download returned HTTP {status}");
            }
            let (bytes, sha256) = stream_reader_to_file_sha256(
                resp.into_reader(),
                dest,
                max_bytes,
                &asset_api_url,
            )?;
            Ok(DownloadOutcome::Ok { bytes, sha256 })
        }
        Err(ureq::Error::Status(code, resp)) => {
            if matches!(code, 301 | 302 | 303 | 307 | 308) {
                let loc = resp
                    .header("Location")
                    .ok_or_else(|| anyhow::anyhow!("GitHub asset redirect missing Location"))?;
                let next = resolve_redirect_url(&asset_api_url, loc, true)?;
                return download_url_anonymous_to_file(&next, dest, max_bytes, 10, 120, true);
            }
            if code == 404 {
                return Ok(DownloadOutcome::NotFound);
            }
            anyhow::bail!("GitHub asset download returned HTTP {code}");
        }
        Err(ureq::Error::Transport(e)) => {
            anyhow::bail!("GitHub asset download transport error: {e}");
        }
    }
}

fn proxy_asset_url(proxy_base: &str, repo: &str, tag: &str, asset_name: &str) -> String {
    format!(
        "{}/v1/cas/{}/{}/{}",
        proxy_base.trim_end_matches('/'),
        repo,
        tag,
        asset_name
    )
}

fn proxy_put_file(
    proxy_base: &str,
    repo: &str,
    tag: &str,
    asset_name: &str,
    src_path: &Path,
    content_type: &str,
) -> Result<()> {
    validate_asset_name(asset_name)?;
    let url = proxy_asset_url(proxy_base, repo, tag, asset_name);
    let bytes = fs::read(src_path)?;
    let agent = ureq::AgentBuilder::new()
        .timeout_connect(Duration::from_secs(5))
        .timeout(Duration::from_secs(60))
        .redirects(0)
        .build();
    let mut req = agent
        .put(&url)
        .set("Content-Type", content_type)
        .set("User-Agent", "turbo-lean-cache-sync");
    if let Some(tok) = read_proxy_token() {
        let is_https = url.starts_with("https://");
        let is_loopback = pack::is_loopback_http_url(&url);
        if is_https || is_loopback {
            req = req.set("Authorization", &format!("Bearer {tok}"));
        }
    }
    match req.send_bytes(&bytes) {
        Ok(resp) if (200..300).contains(&resp.status()) => Ok(()),
        Ok(resp) => anyhow::bail!("PUT {url} returned HTTP {}", resp.status()),
        Err(ureq::Error::Status(code, _)) => anyhow::bail!("PUT {url} returned HTTP {code}"),
        Err(ureq::Error::Transport(e)) => anyhow::bail!("PUT {url} failed: {e}"),
    }
}

fn proxy_get_file(
    proxy_base: &str,
    repo: &str,
    tag: &str,
    asset_name: &str,
    dest: &Path,
    max_bytes: u64,
) -> Result<DownloadOutcome> {
    validate_asset_name(asset_name)?;
    let url = proxy_asset_url(proxy_base, repo, tag, asset_name);
    let agent = ureq::AgentBuilder::new()
        .timeout_connect(Duration::from_secs(3))
        .timeout(Duration::from_secs(60))
        .redirects(0)
        .build();
    let mut req = agent
        .get(&url)
        .set("User-Agent", "turbo-lean-cache-sync");
    if let Some(tok) = read_proxy_token() {
        let is_https = url.starts_with("https://");
        let is_loopback = pack::is_loopback_http_url(&url);
        if is_https || is_loopback {
            req = req.set("Authorization", &format!("Bearer {tok}"));
        }
    }
    match req.call() {
        Ok(resp) if resp.status() == 200 => {
            let (bytes, sha256) =
                stream_reader_to_file_sha256(resp.into_reader(), dest, max_bytes, &url)?;
            Ok(DownloadOutcome::Ok { bytes, sha256 })
        }
        Ok(resp) if resp.status() == 404 => Ok(DownloadOutcome::NotFound),
        Ok(resp) => anyhow::bail!("GET {url} returned HTTP {}", resp.status()),
        Err(ureq::Error::Status(404, _)) => Ok(DownloadOutcome::NotFound),
        Err(ureq::Error::Status(code, _)) => anyhow::bail!("GET {url} returned HTTP {code}"),
        Err(ureq::Error::Transport(e)) => anyhow::bail!("GET {url} failed: {e}"),
    }
}

fn github_release_download_url(repo: &str, tag: &str, asset_name: &str) -> String {
    format!("https://github.com/{repo}/releases/download/{tag}/{asset_name}")
}

fn download_via_gh_cli(
    project_dir: &Path,
    repo: &str,
    tag: &str,
    asset_name: &str,
    dest: &Path,
    max_bytes: u64,
) -> Result<DownloadOutcome> {
    validate_asset_name(asset_name)?;
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let out = run_gh(
        project_dir,
        &[
            "release",
            "download",
            tag,
            "--repo",
            repo,
            "--pattern",
            asset_name,
            "--output",
            &dest.to_string_lossy(),
            "--clobber",
        ],
    )?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        if stderr.contains("release not found")
            || stderr.contains("no assets match")
            || stderr.contains("Not Found")
        {
            return Ok(DownloadOutcome::NotFound);
        }
        anyhow::bail!("`gh release download` failed: {}", stderr.trim());
    }
    let meta = fs::metadata(dest)?;
    if meta.len() > max_bytes {
        let _ = fs::remove_file(dest);
        anyhow::bail!(
            "`{asset_name}` downloaded via `gh` exceeded maximum download limit ({max_bytes} bytes)"
        );
    }
    let (bytes, sha256) = sha256_file(dest)?;
    Ok(DownloadOutcome::Ok { bytes, sha256 })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PullTransport {
    Proxy,
    AnonymousHttps,
    GhCli,
    GithubApi,
}

impl PullTransport {
    fn as_str(self) -> &'static str {
        match self {
            Self::Proxy => "proxy",
            Self::AnonymousHttps => "https",
            Self::GhCli => "gh",
            Self::GithubApi => "github_api",
        }
    }
}

fn fetch_asset_with_transport(
    transport: PullTransport,
    proxy_url: Option<&str>,
    project_dir: &Path,
    repo: &str,
    tag: &str,
    asset_name: &str,
    dest: &Path,
    max_bytes: u64,
) -> Result<DownloadOutcome> {
    validate_asset_name(asset_name)?;
    match transport {
        PullTransport::Proxy => {
            let base = proxy_url.ok_or_else(|| anyhow::anyhow!("Proxy URL unavailable"))?;
            proxy_get_file(base, repo, tag, asset_name, dest, max_bytes)
        }
        PullTransport::AnonymousHttps => {
            let url = github_release_download_url(repo, tag, asset_name);
            download_url_anonymous_to_file(&url, dest, max_bytes, 10, 120, true)
        }
        PullTransport::GhCli => {
            download_via_gh_cli(project_dir, repo, tag, asset_name, dest, max_bytes)
        }
        PullTransport::GithubApi => {
            let tok = read_github_token()
                .ok_or_else(|| anyhow::anyhow!("No GITHUB_TOKEN/GH_TOKEN available"))?;
            download_github_api_asset_to_file(repo, tag, asset_name, &tok, dest, max_bytes)
        }
    }
}

// --------------------------------------------------------------------------- Ancestor Selection

/// Update a rolling `latest.json` index with `entry`, deduplicating by `tree`, keeping newest first,
/// and truncating to `keep`.
pub fn upsert_latest_index(
    prev: Option<CacheLatestIndex>,
    repo: &str,
    tag: &str,
    entry: CacheManifestEntry,
    keep: usize,
    now_unix: i64,
) -> CacheLatestIndex {
    let keep = keep.max(1);
    let mut entries = vec![entry.clone()];
    if let Some(old) = prev {
        for item in old.entries {
            if item.schema == CACHE_MANIFEST_SCHEMA
                && !item.tree.eq_ignore_ascii_case(&entry.tree)
            {
                entries.push(item);
            }
        }
    }
    entries.truncate(keep);
    CacheLatestIndex {
        schema: CACHE_MANIFEST_SCHEMA,
        repo: repo.to_string(),
        tag: tag.to_string(),
        updated_at_unix: now_unix,
        entries,
    }
}

/// Select the nearest first-parent ancestor matching `local_toolchain`, falling back to the newest
/// `local_toolchain`-matching entry in `index` for partial cone hits.
pub fn select_cache_entry(
    index: &CacheLatestIndex,
    local_toolchain: &str,
    ancestors: &[(String, String)],
) -> Result<EntrySelection> {
    anyhow::ensure!(
        index.schema == CACHE_MANIFEST_SCHEMA,
        "Unsupported cache index schema {} (expected {})",
        index.schema,
        CACHE_MANIFEST_SCHEMA
    );
    let entries: Vec<&CacheManifestEntry> = index
        .entries
        .iter()
        .filter(|e| e.schema == CACHE_MANIFEST_SCHEMA)
        .collect();
    let Some((idx, ancestor)) = nearest_entry(
        &entries,
        |e| &e.tree,
        |e| &e.lean_toolchain,
        local_toolchain,
        ancestors,
    ) else {
        let available: BTreeSet<&str> = index
            .entries
            .iter()
            .map(|e| e.lean_toolchain.trim())
            .collect();
        anyhow::bail!(
            "No portable CAS entry in `{}` tag `{}` matches local lean_toolchain `{}` (available: {:?})",
            index.repo,
            index.tag,
            local_toolchain.trim(),
            available
        );
    };
    let entry = CacheManifestEntry::clone(entries[idx]);
    Ok(match ancestor {
        Some((distance, matched_commit)) => EntrySelection::Ancestor {
            entry,
            distance,
            matched_commit,
        },
        None => EntrySelection::NewestToolchainFallback { entry },
    })
}

/// Among `entries` (newest first) built with `local_toolchain`, pick the one whose tree is the
/// nearest of `ancestors` (`(commit, tree)` pairs, nearest first), returning its index and
/// `(distance, commit)`; otherwise the newest matching entry with no ancestor match.
fn nearest_entry<T>(
    entries: &[T],
    tree: impl Fn(&T) -> &str,
    toolchain: impl Fn(&T) -> &str,
    local_toolchain: &str,
    ancestors: &[(String, String)],
) -> Option<(usize, Option<(usize, String)>)> {
    let want_tc = local_toolchain.trim();
    let matching: Vec<usize> = (0..entries.len())
        .filter(|&i| toolchain(&entries[i]).trim() == want_tc)
        .collect();
    let first = *matching.first()?;
    let mut by_tree: HashMap<String, usize> = HashMap::new();
    for &i in &matching {
        by_tree
            .entry(tree(&entries[i]).trim().to_ascii_lowercase())
            .or_insert(i);
    }
    for (distance, (commit, t)) in ancestors.iter().enumerate() {
        if let Some(&i) = by_tree.get(&t.trim().to_ascii_lowercase()) {
            return Some((i, Some((distance, commit.clone()))));
        }
    }
    Some((first, None))
}

fn collect_first_parent_ancestors(
    git_dir: &Path,
    rev: &str,
    strict_min_git: bool,
) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    let mut seen_trees: HashSet<String> = HashSet::new();

    let push_pair = |commit: String,
                     tree: String,
                     out: &mut Vec<(String, String)>,
                     seen: &mut HashSet<String>| {
        let t_norm = tree.trim().to_ascii_lowercase();
        if !t_norm.is_empty() && seen.insert(t_norm.clone()) {
            out.push((commit.trim().to_ascii_lowercase(), t_norm));
        }
    };

    // Prefer `merge-base(rev, origin/main)` (or `upstream/main` / `main`), falling back to `rev`.
    // Check `rev` itself first so exact commits on `main` (or pushed branches) hit at distance 0.
    if let (Ok(rev_commit), Ok(rev_tree)) = (
        git_stdout_trimmed_with_policy(git_dir, &["rev-parse", "--verify", rev], strict_min_git),
        git_stdout_trimmed_with_policy(
            git_dir,
            &["rev-parse", "--verify", &format!("{rev}^{{tree}}")],
            strict_min_git,
        ),
    ) {
        push_pair(rev_commit, rev_tree, &mut out, &mut seen_trees);
    }

    let start_rev = ["origin/main", "upstream/main", "main"]
        .iter()
        .find_map(|base_ref| {
            git_stdout_trimmed_with_policy(git_dir, &["merge-base", rev, base_ref], strict_min_git)
                .ok()
                .filter(|s| !s.is_empty())
        })
        .unwrap_or_else(|| rev.to_string());

    let max_arg = MAX_ANCESTOR_COMMITS.to_string();
    if let Ok(raw) = git_stdout_trimmed_with_policy(
        git_dir,
        &[
            "rev-list",
            "--first-parent",
            "-n",
            &max_arg,
            "--format=%H %T",
            &start_rev,
        ],
        strict_min_git,
    ) {
        for line in raw.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("commit ") || trimmed.is_empty() {
                continue;
            }
            if let Some((c, t)) = trimmed.split_once(' ') {
                if c.len() == 40 && t.len() == 40 {
                    push_pair(c.to_string(), t.to_string(), &mut out, &mut seen_trees);
                }
            }
        }
    }
    out
}

// --------------------------------------------------------------------------- CAS Hydration

fn compute_dep_csimp_posture_for_hydration(
    dag: &crate::module_builder::ModuleDag,
    node: &crate::module_builder::ModuleNode,
    active_obs: &BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>,
) -> Option<String> {
    let mut stack: Vec<&str> = node.direct_dag_deps.iter().map(String::as_str).collect();
    for (ext_m, _) in &node.external_olean_deps {
        stack.push(ext_m.as_str());
    }
    let mut visited: HashSet<&str> = HashSet::new();
    let mut ancestor_map: BTreeMap<String, Vec<crate::kernel::CompiledCsimpObservation>> =
        BTreeMap::new();
    let mut any_non_empty = false;
    while let Some(d) = stack.pop() {
        if !visited.insert(d) {
            continue;
        }
        if let Some(obs) = active_obs.get(d) {
            if !obs.entries.is_empty() {
                any_non_empty = true;
            }
            ancestor_map.insert(d.to_string(), obs.entries.clone());
            for imp in &obs.imports {
                if !visited.contains(imp.as_str()) {
                    stack.push(imp.as_str());
                }
            }
        }
        if let Some(dn) = dag.nodes.get(d) {
            for dd in &dn.direct_dag_deps {
                if !visited.contains(dd.as_str()) {
                    stack.push(dd.as_str());
                }
            }
            for (ext_m, _) in &dn.external_olean_deps {
                if !visited.contains(ext_m.as_str()) {
                    stack.push(ext_m.as_str());
                }
            }
        }
    }
    any_non_empty.then(|| {
        crate::kernel::compute_transitive_csimp_posture_digest(&node.module_name, &ancestor_map)
    })
}

fn outputs_stay_within_node_artifacts(
    outputs: &[BlobEntry],
    target_root: &Path,
    node: &crate::module_builder::ModuleNode,
) -> bool {
    let mut expected: HashSet<PathBuf> = HashSet::new();
    let norm = |p: &Path| {
        let mut acc = PathBuf::new();
        for comp in p.components() {
            match comp {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => {
                    acc.pop();
                }
                other => acc.push(other.as_os_str()),
            }
        }
        acc
    };
    expected.insert(norm(&node.olean_path));
    expected.insert(norm(&PathBuf::from(format!(
        "{}.server",
        node.olean_path.display()
    ))));
    expected.insert(norm(&PathBuf::from(format!(
        "{}.private",
        node.olean_path.display()
    ))));
    expected.insert(norm(&node.ilean_path));
    expected.insert(norm(&node.olean_path.with_extension("ir")));
    expected.insert(norm(&PathBuf::from(format!(
        "{}.sig",
        node.olean_path.with_extension("ir").display()
    ))));
    expected.insert(norm(&node.c_path));

    outputs
        .iter()
        .filter(|o| !o.rel_path.starts_with("thm:"))
        .all(|o| {
            !o.rel_path.contains("..")
                && !Path::new(&o.rel_path).is_absolute()
                && expected.contains(&norm(&target_root.join(&o.rel_path)))
        })
}

/// Resolve the Lake project at `canon_dir` and its module DAG over every root lib/exe target.
fn load_project_dag(
    canon_dir: &Path,
    expand_dependency_packages: bool,
) -> Option<(
    crate::module_builder::ProjectConfig,
    crate::module_builder::ModuleDag,
)> {
    let cfg = crate::module_builder::resolve_project_config(canon_dir).ok()?;
    if cfg.lean_bin.as_os_str().is_empty() || cfg.lean_githash == "lean-not-installed" {
        return None;
    }
    let root_base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
    let mut targets: Vec<String> = cfg
        .root_pkg
        .libs
        .iter()
        .map(|l| format!("@{}/{}", root_base, l.name))
        .collect();
    for exe in &cfg.root_pkg.exes {
        let t = format!("@{}/{}:default", root_base, exe.name);
        if !targets.contains(&t) {
            targets.push(t);
        }
    }
    let build = |targets: &[String]| {
        if expand_dependency_packages {
            crate::module_builder::build_module_dag_for_cone_export(&cfg, targets)
        } else {
            crate::module_builder::build_module_dag_with_trust(&cfg, targets, false)
        }
    };
    // A root target a trusted build cannot resolve (e.g. a negative-control fixture library the
    // soundness gate refuses) drops out; the DAG of the others is what this checkout built.
    let dag = build(&targets)
        .or_else(|_| {
            let resolvable: Vec<String> = targets
                .iter()
                .filter(|t| build(std::slice::from_ref(*t)).is_ok())
                .cloned()
                .collect();
            anyhow::ensure!(!resolvable.is_empty(), "No root target resolves");
            build(&resolvable)
        })
        .or_else(|_| crate::module_builder::build_module_dag(&cfg, &[]))
        .ok()?;
    Some((cfg, dag))
}

/// The dependency-cone modules a trusted build of `lean_dir` publishes (see
/// `module_builder::collect_dep_cone_publications`).
fn collect_push_dep_cones(
    store: &TurboStore,
    lean_dir: &Path,
    targets: &[String],
) -> Result<Vec<crate::module_builder::DepConePublication>> {
    let canon = lean_dir.canonicalize()?;
    let (cfg, dag) = if targets.is_empty() {
        load_project_dag(&canon, false)
    } else {
        let cfg = crate::module_builder::resolve_project_config(&canon)?;
        let dag = crate::module_builder::build_module_dag_with_trust(&cfg, targets, false)?;
        Some((cfg, dag))
    }
    .context("Cannot resolve the trusted project DAG")?;
    crate::module_builder::collect_dep_cone_publications(store, &cfg, &dag)
}

/// Materialize matching `module_unit` CAS hits into `.lake/build` (without compiling missing
/// modules) and write Lake `.trace`/`.hash` + `.turbo_verified_sources.json` so both
/// `turbo-lean` and `lake build` are immediately warm.
pub fn hydrate_lake_build_from_cas(
    store: &mut TurboStore,
    lean_dir: &Path,
    trust_domain: &str,
) -> HydrateCasSummary {
    let mut summary = HydrateCasSummary::default();
    let canon_dir = lean_dir
        .canonicalize()
        .unwrap_or_else(|_| lean_dir.to_path_buf());
    if crate::lake_build::worktree_auto_link_disabled(&canon_dir) {
        return summary;
    }
    for guard_dir in [
        canon_dir.join(".lake"),
        canon_dir.join(".lake/build"),
        canon_dir.join(".lake/build/lib"),
        canon_dir.join(".lake/build/lib/lean"),
        canon_dir.join(".lake/build/ir"),
    ] {
        if fs::symlink_metadata(&guard_dir).is_ok_and(|m| m.file_type().is_symlink()) {
            return summary;
        }
    }
    let Some((cfg, dag)) = load_project_dag(&canon_dir, false) else {
        return summary;
    };
    let project_name = canon_dir
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "lean-project".to_string());

    let mut dep_full: HashMap<String, String> = HashMap::new();
    let mut dep_export: HashMap<String, String> = HashMap::new();
    let mut dep_meta: HashMap<String, String> = HashMap::new();
    let mut csimp_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
        BTreeMap::new();
    let mut tainted_elab_host_effect_mods: HashSet<String> = HashSet::new();

    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        let dep_tainted = node
            .expected_all_deps
            .iter()
            .any(|d| tainted_elab_host_effect_mods.contains(d));
        let node_has_elab_host_effects = dep_tainted
            || fs::read_to_string(&node.src_path)
                .map(|src| {
                    crate::module_builder::node_source_has_disallowed_elab_host_effects(
                        &cfg, node, &src,
                    )
                })
                .unwrap_or(true);
        if node_has_elab_host_effects {
            tainted_elab_host_effect_mods.insert(mod_name.clone());
        }
        let is_ro = !node.pkg_root.starts_with(&canon_dir)
            || crate::lake_build::worktree_auto_link_disabled(&node.pkg_root);
        let already_on_disk = node.olean_path.is_file() && node.ilean_path.is_file();
        let has_symlink_ancestor = |p: &Path, root: &Path| -> bool {
            let mut cur = p.parent();
            while let Some(dir) = cur {
                if fs::symlink_metadata(dir).is_ok_and(|m| m.file_type().is_symlink()) {
                    return true;
                }
                if dir == root {
                    break;
                }
                cur = dir.parent();
            }
            false
        };
        if !is_ro
            && !already_on_disk
            && !node_has_elab_host_effects
            && !has_symlink_ancestor(&node.olean_path, &canon_dir)
        {
            let (vis_map, is_mod_map) =
                crate::module_builder::compute_node_dep_visibility_map(&cfg, &dag, node);
            let ext_map: HashMap<&str, &Path> = node
                .external_olean_deps
                .iter()
                .map(|(m, p)| (m.as_str(), p.as_path()))
                .collect();
            let mut dep_pairs: Vec<(String, String)> = Vec::new();
            let mut all_deps_ok = true;
            for d in &node.expected_all_deps {
                let vis = vis_map
                    .get(d)
                    .copied()
                    .unwrap_or(crate::module_builder::DepImportVisibility::All);
                let dep_is_mod = is_mod_map.get(d).copied().unwrap_or(false);
                let use_tiered = node.is_module && dep_is_mod;
                let dig_opt = if dag.nodes.contains_key(d) {
                    match (use_tiered, vis) {
                        (true, crate::module_builder::DepImportVisibility::PublicExport) => {
                            dep_export.get(d).cloned()
                        }
                        (true, crate::module_builder::DepImportVisibility::MetaExport) => {
                            dep_meta.get(d).cloned()
                        }
                        _ => dep_full.get(d).cloned(),
                    }
                } else if let Some(&ext_p) = ext_map.get(d.as_str()) {
                    match (use_tiered, vis) {
                        (true, crate::module_builder::DepImportVisibility::PublicExport) => {
                            crate::module_builder::compute_dep_export_olean_digest(ext_p).ok()
                        }
                        (true, crate::module_builder::DepImportVisibility::MetaExport) => {
                            crate::module_builder::compute_dep_meta_olean_digest(ext_p).ok()
                        }
                        _ => crate::module_builder::compute_olean_artifact_set_digest(ext_p).ok(),
                    }
                } else {
                    None
                };
                if let Some(dig) = dig_opt {
                    dep_pairs.push((d.clone(), dig));
                } else {
                    all_deps_ok = false;
                    break;
                }
            }
            let raw_imp_dynlibs = crate::module_builder::compute_module_raw_import_dynlibs(&dag, node);
            let mut dynlib_digests: Vec<(String, String)> = Vec::new();
            if all_deps_ok {
                for dp in &raw_imp_dynlibs {
                    let Ok(bytes) = fs::read(dp) else {
                        all_deps_ok = false;
                        break;
                    };
                    let tag = dp
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or("dynlib")
                        .to_string();
                    dynlib_digests.push((tag, blake3::hash(&bytes).to_hex().to_string()));
                }
            }
            if all_deps_ok {
                dep_pairs.sort_by(|a, b| a.0.cmp(&b.0));
                dep_pairs.dedup_by(|a, b| a.0 == b.0);
                let posture = compute_dep_csimp_posture_for_hydration(&dag, node, &csimp_obs);
                if let Ok((primary_key, fallback_c_key)) =
                    crate::module_builder::compute_module_cas_key_pair_with_dynlibs_and_csimp(
                        &cfg,
                        node,
                        &dep_pairs,
                        node.needs_c,
                        !node.needs_c,
                        &dynlib_digests,
                        posture.as_deref(),
                    )
                {
                    let hit = store
                        .get_cached_action(&primary_key, trust_domain)
                        .ok()
                        .flatten()
                        .or_else(|| {
                            fallback_c_key.as_deref().and_then(|k| {
                                store.get_cached_action(k, trust_domain).ok().flatten()
                            })
                        });
                    let target_root = if node.pkg_root.starts_with(&canon_dir) {
                        &canon_dir
                    } else {
                        &node.pkg_root
                    };
                    if let Some(outputs) =
                        hit.filter(|o| outputs_stay_within_node_artifacts(o, target_root, node))
                    {
                        if let Ok(obs_opt) =
                            crate::zygote::read_cached_csimp_posture_blob(store, &outputs)
                        {
                            let checked_outputs: Vec<BlobEntry> = outputs
                                .iter()
                                .filter(|e| {
                                    !e.rel_path.starts_with("thm:")
                                        && (node.needs_c || e.kind != "c")
                                })
                                .cloned()
                                .collect();
                            if !checked_outputs.is_empty()
                                && store
                                    .materialize_into_worktree(
                                        target_root,
                                        &project_name,
                                        &checked_outputs,
                                    )
                                    .is_ok()
                            {
                                summary.modules_materialized += 1;
                                if let Some(obs) = obs_opt {
                                    csimp_obs.insert(mod_name.clone(), obs);
                                }
                                if let Ok(actual_dig) =
                                    crate::module_builder::compute_olean_artifact_set_digest(
                                        &node.olean_path,
                                    )
                                {
                                    if crate::module_builder::write_lake_module_hashes_and_trace(
                                        &cfg,
                                        &dag,
                                        node,
                                        &actual_dig,
                                        Some(&actual_dig),
                                        true,
                                    )
                                    .is_ok()
                                    {
                                        summary.lake_traces_written += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if node.olean_path.is_file() && node.ilean_path.is_file() {
            if let Ok(dig) =
                crate::module_builder::compute_olean_artifact_set_digest(&node.olean_path)
            {
                dep_full.insert(mod_name.clone(), dig);
            }
            if let Ok(ed) = crate::module_builder::compute_dep_export_olean_digest(&node.olean_path)
            {
                dep_export.insert(mod_name.clone(), ed);
            }
            if let Ok(md) = crate::module_builder::compute_dep_meta_olean_digest(&node.olean_path) {
                dep_meta.insert(mod_name.clone(), md);
            }
        }
    }

    if let Ok(rep) = crate::module_builder::hydrate_project_traces_with_store(&canon_dir, Some(store)) {
        summary.verified_manifest_entries = rep.entries_written;
    }
    summary
}

// --------------------------------------------------------------------------- `cache push` & `cache pull`

struct TempStageDir(PathBuf);
impl TempStageDir {
    fn new(prefix: &str) -> Result<Self> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let dir = base.join(format!(
                "turbo_cache_{}_{}_{}",
                prefix,
                std::process::id(),
                pack::next_tmp_id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            }
        }
        anyhow::bail!("Failed to create exclusive temporary staging directory after 64 attempts")
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempStageDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fetch_existing_release_assets_and_latest(
    project_dir: &Path,
    repo: &str,
    tag: &str,
    stage: &Path,
) -> Result<(bool, Vec<String>, Option<CacheLatestIndex>)> {
    let view = run_gh(
        project_dir,
        &["release", "view", tag, "--repo", repo, "--json", "assets"],
    )?;
    if !view.status.success() {
        let stderr = String::from_utf8_lossy(&view.stderr);
        if stderr.contains("release not found") || stderr.contains("Not Found") {
            return Ok((false, Vec::new(), None));
        }
        anyhow::bail!("`gh release view {tag} --repo {repo}` failed: {}", stderr.trim());
    }
    let val: serde_json::Value =
        serde_json::from_slice(&view.stdout).context("Invalid JSON from `gh release view`")?;
    let existing_assets: Vec<String> = val
        .get("assets")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|a| a.get("name").and_then(|n| n.as_str()).map(String::from))
                .collect()
        })
        .unwrap_or_default();

    let prev_latest = if existing_assets.iter().any(|a| a == "latest.json") {
        let prev_path = stage.join("prev_latest.json");
        match download_via_gh_cli(
            project_dir,
            repo,
            tag,
            "latest.json",
            &prev_path,
            MAX_INDEX_BYTES,
        ) {
            Ok(DownloadOutcome::Ok { .. }) => fs::read(&prev_path)
                .ok()
                .and_then(|b| serde_json::from_slice::<CacheLatestIndex>(&b).ok()),
            _ => None,
        }
    } else {
        None
    };
    Ok((true, existing_assets, prev_latest))
}

pub fn run_cache_push(
    store: &TurboStore,
    repo_opt: Option<&str>,
    tag_opt: Option<&str>,
    keep: usize,
    project_dir: &Path,
    cas: &CasOptions,
    scope_file: Option<&Path>,
) -> Result<CachePushReport> {
    let t0 = Instant::now();
    anyhow::ensure!(keep >= 1, "`--keep` must be at least 1");
    let lean_dir = resolve_lean_project_dir(project_dir);
    let cache_cfg = read_cache_config(project_dir, None)?;
    let repo = resolve_canonical_repo(repo_opt, project_dir, None, true)?;
    let tag = validate_tag(
        tag_opt
            .or(cache_cfg.tag.as_deref())
            .unwrap_or(DEFAULT_CACHE_TAG),
    )?;

    let git_top = PathBuf::from(git_stdout_trimmed(project_dir, &["rev-parse", "--show-toplevel"])?);
    let commit = git_stdout_trimmed(&git_top, &["rev-parse", "HEAD"])?;
    let tree = git_stdout_trimmed(&git_top, &["rev-parse", "HEAD^{tree}"])?;
    anyhow::ensure!(
        tree.len() >= 12 && tree.bytes().all(|b| b.is_ascii_hexdigit()),
        "Unexpected git tree OID `{tree}`"
    );
    let tree12 = tree[..12].to_ascii_lowercase();
    let lean_toolchain = crate::lake_build::detect_toolchain(&lean_dir);
    let lake_manifest_sha256 =
        crate::remote_prebuild::compute_project_manifest_sha256(&lean_dir).unwrap_or_default();

    // Chunked per-module push to `cas.lean.ci` when configured. A CAS that is unsupported,
    // unreachable or refuses our credentials falls back to GitHub Releases (with a warning).
    // When the endpoint only comes from `LEANCI_CACHE_PROXY_URL`, Releases are still published
    // as before, so release-path consumers never go stale.
    let endpoint = resolve_cas_url(cas.url.as_deref(), true, &cache_cfg, None)?;
    anyhow::ensure!(scope_file.is_none() || endpoint.is_some(), "--scope requires a CAS endpoint");
    // `cache push --target`: the targets this build built.
    let push_targets: Vec<String> =
        cas.cone.iter().map(|p| p.to_string_lossy().into_owned()).collect();
    let mut scoped_export = None;
    let mut cas_summary: Option<CasPushSummary> = None;
    let mut cas_warning: Option<String> = None;
    if let Some(endpoint) = endpoint {
        // A shared store can contain private work from other checkouts. Establish the
        // publication scope before either transport can upload even its first blob.
        let scope = if let Some(path) = scope_file {
            let recorded: PublicationScope = serde_json::from_reader(fs::File::open(path)?)?;
            let project = project_in_tree(&lean_dir)?;
            anyhow::ensure!(recorded.repo.eq_ignore_ascii_case(&repo)
                && recorded.commit == commit && recorded.tree == tree && recorded.project == project,
                "Cache scope does not match repository, commit, tree and project");
            anyhow::ensure!(!recorded.actions.is_empty(), "Empty cache publication scope");
            pack::ExportInclusionFilter {
                allowed_actions: Some(recorded.actions.into_iter().collect()),
                allowed_replay_modules: None,
                allowed_replay_artifact_digests: Some(recorded.replay_digests.into_iter().collect()),
            }
        } else {
            current_tree_export_filter(
                store,
                &lean_dir,
                cas.dep_cones || cache_cfg.dep_cones,
                &push_targets,
            )
                .context("Cannot prove cache scope; run cache scope in the trusted built checkout")?
        };
        let branch = resolve_push_branch(cas.branch.as_deref(), &cache_cfg)?;
        let client = CasClient::new(&endpoint, &repo);
        let dep_cones = if !(cas.dep_cones || cache_cfg.dep_cones) {
            Vec::new()
        } else if scope_file.is_some() {
            eprintln!(
                "[turbo-lean] warning: cache push --scope publishes no dependency cones (the publishing job holds no dependency build); push from the trusted build job instead"
            );
            Vec::new()
        } else {
            collect_push_dep_cones(store, &lean_dir, &push_targets)
                .context("Cannot collect the dependency cones to publish")?
        };
        let attempt = cas_push(
            store,
            scope.allowed_actions.as_ref().context("Unscoped publication actions")?,
            &client,
            &branch,
            keep,
            &lean_dir,
            &commit.to_ascii_lowercase(),
            &tree.to_ascii_lowercase(),
            &lean_toolchain,
            &lake_manifest_sha256,
            &dep_cones,
        );
        scoped_export = Some(scope);
        match attempt {
            Ok(CasAttempt::Done(st)) => {
                if st.already_published {
                    eprintln!(
                        "[turbo-lean] cache push: {}@{} already has a different manifest for tree {tree12}; latest.json was not refreshed",
                        repo, st.branch
                    );
                }
                let summary = CasPushSummary {
                    url: endpoint.url.clone(),
                    branch: st.branch,
                    modules: st.modules,
                    blobs: st.blobs,
                    uploaded_blobs: st.uploaded_blobs,
                    uploaded_bytes: st.uploaded_bytes,
                    reused_blobs: st.blobs - st.uploaded_blobs,
                    already_published: st.already_published,
                    deps_complete: st.deps_complete,
                    dep_cone_modules: st.dep_cone_modules,
                    authority_entries_published: st.authority_entries_published,
                };
                if endpoint.source != CasUrlSource::Env {
                    return Ok(CachePushReport {
                        status: "pushed".to_string(),
                        repo,
                        tag: format!("cas:{}", summary.branch),
                        keep,
                        tree: tree.to_ascii_lowercase(),
                        tree12: tree12.clone(),
                        commit: commit.to_ascii_lowercase(),
                        lean_toolchain,
                        lake_manifest_sha256,
                        pack_asset: format!("manifests/{tree12}.json"),
                        manifest_asset: format!("manifests/{tree12}.json"),
                        pack_sha256: String::new(),
                        pack_size_bytes: summary.uploaded_bytes,
                        exported_actions: summary.modules,
                        exported_blobs: summary.blobs,
                        indexed_entries: 0,
                        pruned_assets: Vec::new(),
                        proxy_warmed: false,
                        proxy_warning: None,
                        elapsed_ms: t0.elapsed().as_millis() as u64,
                        transport: "cas".to_string(),
                        cas: Some(summary),
                    });
                }
                cas_summary = Some(summary);
            }
            Ok(CasAttempt::Unavailable(why)) => cas_warning = Some(why),
            Err(e) => cas_warning = Some(format!("{e:#}")),
        }
        if let Some(why) = &cas_warning {
            eprintln!("[turbo-lean] warning: cache push: CAS unavailable ({why}); using GitHub Releases");
        }
    }

    let stage = TempStageDir::new("push")?;
    let pack_asset = format!("cas-{tree12}.tlpack");
    let manifest_asset = format!("manifest-{tree12}.json");
    let pack_path = stage.path().join(&pack_asset);
    let manifest_path = stage.path().join(&manifest_asset);
    let latest_path = stage.path().join("latest.json");

    let empty_set = HashSet::new();
    let (exported_actions, exported_blobs, _raw_bytes, _attestation_digest) =
        pack::export_pack_with_delta_and_signing_key(
            store,
            &pack_path,
            true,
            &empty_set,
            &empty_set,
            None,
            scoped_export.as_ref(),
            None,
            None,
        )
            .context("Failed to export portable CAS bundle (`export --portable-only`)")?;
    anyhow::ensure!(
        exported_actions > 0,
        "No portable CAS actions found to push; run `turbo-lean build` first"
    );
    let (pack_size_bytes, pack_sha256) = sha256_file(&pack_path)?;
    let now = crate::db::now_unix();
    let entry = CacheManifestEntry {
        schema: CACHE_MANIFEST_SCHEMA,
        tree: tree.to_ascii_lowercase(),
        tree12: tree12.clone(),
        commit: commit.to_ascii_lowercase(),
        lean_toolchain: lean_toolchain.clone(),
        lake_manifest_sha256: lake_manifest_sha256.clone(),
        pack_sha256: pack_sha256.clone(),
        pack_asset: Some(pack_asset.clone()),
        manifest_asset: Some(manifest_asset.clone()),
        pack_size_bytes,
        exported_actions,
        exported_blobs,
        created_at_unix: now,
    };
    fs::write(&manifest_path, serde_json::to_vec_pretty(&entry)?)?;

    let (release_exists, existing_assets, prev_latest) =
        fetch_existing_release_assets_and_latest(&git_top, &repo, &tag, stage.path())?;
    if !release_exists {
        let create = run_gh(
            &git_top,
            &[
                "release",
                "create",
                &tag,
                "--repo",
                &repo,
                "--prerelease",
                "--title",
                "turbo-lean portable CAS cache",
                "--notes",
                "Automated main-branch portable CAS packs",
            ],
        )?;
        anyhow::ensure!(
            create.status.success(),
            "`gh release create {tag} --repo {repo}` failed: {}",
            String::from_utf8_lossy(&create.stderr).trim()
        );
    }

    let latest = upsert_latest_index(prev_latest, &repo, &tag, entry, keep, now);
    fs::write(&latest_path, serde_json::to_vec_pretty(&latest)?)?;

    // Publish pack + manifest FIRST so `latest.json` never points to missing assets.
    let pack_str = pack_path.to_string_lossy().to_string();
    let manifest_str = manifest_path.to_string_lossy().to_string();
    let latest_str = latest_path.to_string_lossy().to_string();
    let up_assets = run_gh(
        &git_top,
        &[
            "release",
            "upload",
            &tag,
            "--repo",
            &repo,
            "--clobber",
            &pack_str,
            &manifest_str,
        ],
    )?;
    anyhow::ensure!(
        up_assets.status.success(),
        "`gh release upload` (pack+manifest) failed: {}",
        String::from_utf8_lossy(&up_assets.stderr).trim()
    );
    let up_latest = run_gh(
        &git_top,
        &[
            "release",
            "upload",
            &tag,
            "--repo",
            &repo,
            "--clobber",
            &latest_str,
        ],
    )?;
    anyhow::ensure!(
        up_latest.status.success(),
        "`gh release upload` (latest.json) failed: {}",
        String::from_utf8_lossy(&up_latest.stderr).trim()
    );

    // Prune superseded `cas-*` / `manifest-*` assets beyond `--keep`.
    let mut retained: HashSet<String> = HashSet::new();
    retained.insert("latest.json".to_string());
    for item in &latest.entries {
        if let Ok(pa) = item.pack_asset_name() {
            retained.insert(pa);
        }
        if let Ok(ma) = item.manifest_asset_name() {
            retained.insert(ma);
        }
    }
    let mut pruned_assets = Vec::new();
    for asset in existing_assets {
        if (asset.starts_with("cas-") || asset.starts_with("manifest-"))
            && !retained.contains(&asset)
            && validate_asset_name(&asset).is_ok()
        {
            let del = run_gh(
                &git_top,
                &["release", "delete-asset", &tag, &asset, "--repo", &repo, "--yes"],
            );
            if del.is_ok_and(|o| o.status.success()) {
                pruned_assets.push(asset);
            }
        }
    }

    // If `LEANCI_CACHE_PROXY_URL` is set/reachable, also push/warm there (non-fatal if unreachable).
    let mut proxy_warmed = cas_summary.is_some();
    let mut proxy_warning = cas_warning;
    if let Some(proxy_base) = read_proxy_url().filter(|_| cas_summary.is_none()) {
        let warm_res = (|| -> Result<()> {
            proxy_put_file(
                &proxy_base,
                &repo,
                &tag,
                &pack_asset,
                &pack_path,
                "application/octet-stream",
            )?;
            proxy_put_file(
                &proxy_base,
                &repo,
                &tag,
                &manifest_asset,
                &manifest_path,
                "application/json",
            )?;
            proxy_put_file(
                &proxy_base,
                &repo,
                &tag,
                "latest.json",
                &latest_path,
                "application/json",
            )?;
            Ok(())
        })();
        match warm_res {
            Ok(()) => proxy_warmed = true,
            Err(e) => {
                proxy_warning = Some(format!("{e}"));
                eprintln!("[turbo-lean] warning: LEANCI_CACHE_PROXY_URL warm skipped: {e}");
            }
        }
    }

    Ok(CachePushReport {
        status: "pushed".to_string(),
        repo,
        tag,
        keep,
        tree: tree.to_ascii_lowercase(),
        tree12,
        commit: commit.to_ascii_lowercase(),
        lean_toolchain,
        lake_manifest_sha256,
        pack_asset,
        manifest_asset,
        pack_sha256,
        pack_size_bytes,
        exported_actions,
        exported_blobs,
        indexed_entries: latest.entries.len(),
        pruned_assets,
        proxy_warmed,
        proxy_warning,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        transport: default_push_transport(),
        cas: cas_summary,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn run_cache_pull(
    store: &mut TurboStore,
    repo_opt: Option<&str>,
    tag_opt: Option<&str>,
    rev: &str,
    project_dir: &Path,
    config_rev: Option<&str>,
    allow_explicit_override: bool,
    trust_domain: &str,
    cas: &CasOptions,
) -> Result<CachePullReport> {
    let t0 = Instant::now();
    anyhow::ensure!(!rev.trim().is_empty() && !rev.starts_with('-'), "Invalid `--rev` `{rev}`");
    let lean_dir = resolve_lean_project_dir(project_dir);
    let cache_cfg = read_cache_config(project_dir, config_rev)?;
    let repo = resolve_canonical_repo(repo_opt, project_dir, config_rev, allow_explicit_override)?;
    let tag = validate_tag(
        tag_opt
            .or(cache_cfg.tag.as_deref())
            .unwrap_or(DEFAULT_CACHE_TAG),
    )?;
    let local_toolchain = crate::lake_build::detect_toolchain(&lean_dir);
    let proxy_url = read_proxy_url();
    let stage = TempStageDir::new("pull")?;
    let strict_min_git = config_rev.is_some();
    let git_top = git_stdout_trimmed_with_policy(
        project_dir,
        &["rev-parse", "--show-toplevel"],
        strict_min_git,
    )
    .map(PathBuf::from)
    .unwrap_or_else(|_| project_dir.to_path_buf());
    let ancestors = collect_first_parent_ancestors(&git_top, rev, strict_min_git);

    let td_trim = trust_domain.trim();
    let is_untrusted = td_trim == "untrusted" || td_trim.starts_with("untrusted:");
    anyhow::ensure!(
        td_trim == "trusted" || is_untrusted,
        "Invalid `--trust-domain` `{trust_domain}`: expected `trusted` or `untrusted`"
    );
    let requested_domain = if is_untrusted { "untrusted" } else { "trusted" };

    // Chunked per-module pull from `cas.lean.ci`: an exact ancestor there wins; otherwise GitHub
    // Releases are tried, and the CAS's newest same-toolchain manifest is the last resort.
    // Integrity failures never fall back.
    let cas_ctx = match resolve_cas_url(
        cas.url.as_deref(),
        allow_explicit_override,
        &cache_cfg,
        config_rev,
    )? {
        Some(endpoint) => {
            let branch = match cas.branch.as_deref().filter(|_| allow_explicit_override) {
                Some(b) => validate_cas_branch(b)?,
                None => validate_cas_branch(
                    cache_cfg.branch.as_deref().unwrap_or(DEFAULT_CAS_BRANCH),
                )?,
            };
            Some((CasClient::new(&endpoint, &repo), branch))
        }
        None => None,
    };
    let dep_cones = match &cas_ctx {
        Some((client, _)) => dep_cone_pull_allowed(
            cas,
            &cache_cfg,
            config_rev,
            allow_explicit_override && repo_opt.is_some_and(|r| !r.trim().is_empty()),
            client.endpoint.source,
            is_untrusted,
        ),
        None => None,
    };
    let mut cas_newest_available = false;
    if let Some((client, branch)) = &cas_ctx {
        let cas_stage = stage.path().join("cas-ancestor");
        fs::create_dir_all(&cas_stage)?;
        match cas_pull(
            store,
            client,
            branch,
            &lean_dir,
            &ancestors,
            requested_domain,
            &cas.cone,
            &cas_stage,
            false,
            dep_cones,
        )? {
            CasAttempt::Done(report) => return Ok(report),
            CasAttempt::Unavailable(why) => {
                cas_newest_available = why == CAS_NO_ANCESTOR;
                eprintln!(
                    "[turbo-lean] cache pull: CAS unavailable ({why}); using GitHub Releases{}",
                    if cas.cone.is_empty() { "" } else { " (full pull; `--cone` needs the CAS)" }
                );
            }
        }
    }

    #[allow(clippy::redundant_closure_call)]
    let released = (|| -> Result<CachePullReport> {
        // Order of transports: optional LEANCI_CACHE_PROXY_URL -> anonymous public HTTPS -> gh CLI -> GITHUB_TOKEN API.
        let mut transports: Vec<PullTransport> = Vec::new();
        if proxy_url.is_some() {
            transports.push(PullTransport::Proxy);
        }
        transports.push(PullTransport::AnonymousHttps);
        if resolve_gh_bin(project_dir).is_ok() {
            transports.push(PullTransport::GhCli);
        }
        if read_github_token().is_some() {
            transports.push(PullTransport::GithubApi);
        }
    
        let latest_path = stage.path().join("latest.json");
        let mut fetched_latest: Option<(PullTransport, CacheLatestIndex)> = None;
        let mut transport_errors: Vec<String> = Vec::new();
        for tr in &transports {
            match fetch_asset_with_transport(
                *tr,
                proxy_url.as_deref(),
                project_dir,
                &repo,
                &tag,
                "latest.json",
                &latest_path,
                MAX_INDEX_BYTES,
            ) {
                Ok(DownloadOutcome::Ok { .. }) => {
                    let bytes = fs::read(&latest_path)?;
                    let idx: CacheLatestIndex = serde_json::from_slice(&bytes).with_context(|| {
                        format!("Malformed `latest.json` downloaded via {}", tr.as_str())
                    })?;
                    if idx.schema != CACHE_MANIFEST_SCHEMA {
                        transport_errors.push(format!(
                            "{}: unsupported latest.json schema {}",
                            tr.as_str(),
                            idx.schema
                        ));
                        continue;
                    }
                    if !idx.repo.eq_ignore_ascii_case(&repo) || idx.tag != tag {
                        transport_errors.push(format!(
                            "{}: latest.json target mismatch (`{}@{}` != `{repo}@{tag}`)",
                            tr.as_str(),
                            idx.repo,
                            idx.tag
                        ));
                        continue;
                    }
                    fetched_latest = Some((*tr, idx));
                    break;
                }
                Ok(DownloadOutcome::NotFound) => {
                    transport_errors.push(format!("{}: latest.json not found", tr.as_str()));
                }
                Err(e) => {
                    transport_errors.push(format!("{}: {e}", tr.as_str()));
                }
            }
        }
        let (chosen_transport, index) = fetched_latest.ok_or_else(|| {
            anyhow::anyhow!(
                "Failed to fetch `latest.json` for `{repo}` tag `{tag}` ({})",
                transport_errors.join("; ")
            )
        })?;
    
        let selection = select_cache_entry(&index, &local_toolchain, &ancestors)?;
        let (entry, selection_label, ancestor_distance, matched_commit) = match selection {
            EntrySelection::Ancestor {
                entry,
                distance,
                matched_commit,
            } => (entry, "ancestor", Some(distance), Some(matched_commit)),
            EntrySelection::NewestToolchainFallback { entry } => {
                (entry, "newest_toolchain_fallback", None, None)
            }
        };
    
        let tree12 = entry.resolved_tree12()?;
        let pack_asset = entry.pack_asset_name()?;
        let manifest_asset = entry.manifest_asset_name()?;
        let index_pack_sha = validate_sha256_hex(&entry.pack_sha256)?;
    
        let fetch_with_fallback = |asset_name: &str, dest: &Path, max_bytes: u64| -> Result<(u64, String)> {
            let mut ordered = vec![chosen_transport];
            for &tr in &transports {
                if tr != chosen_transport {
                    ordered.push(tr);
                }
            }
            let mut errs = Vec::new();
            for tr in ordered {
                match fetch_asset_with_transport(
                    tr,
                    proxy_url.as_deref(),
                    project_dir,
                    &repo,
                    &tag,
                    asset_name,
                    dest,
                    max_bytes,
                ) {
                    Ok(DownloadOutcome::Ok { bytes, sha256 }) => return Ok((bytes, sha256)),
                    Ok(DownloadOutcome::NotFound) => {
                        errs.push(format!("{}: `{asset_name}` not found", tr.as_str()));
                    }
                    Err(e) => {
                        errs.push(format!("{}: {e}", tr.as_str()));
                    }
                }
            }
            anyhow::bail!(
                "Failed to fetch `{asset_name}` from `{repo}` tag `{tag}` ({})",
                errs.join("; ")
            )
        };
    
        // Fetch `manifest-<tree12>.json` and verify it agrees with `latest.json`.
        let manifest_path = stage.path().join(&manifest_asset);
        fetch_with_fallback(&manifest_asset, &manifest_path, MAX_INDEX_BYTES)
            .with_context(|| format!("Manifest asset `{manifest_asset}` unavailable (fail-closed)"))?;
        let manifest: CacheManifestEntry = serde_json::from_slice(&fs::read(&manifest_path)?)
            .with_context(|| format!("Malformed `{manifest_asset}`"))?;
        anyhow::ensure!(
            manifest.schema == CACHE_MANIFEST_SCHEMA,
            "Unsupported manifest schema {} in `{manifest_asset}`",
            manifest.schema
        );
        anyhow::ensure!(
            manifest.tree.eq_ignore_ascii_case(&entry.tree),
            "Manifest `{manifest_asset}` tree `{}` != latest.json tree `{}`",
            manifest.tree,
            entry.tree
        );
        let manifest_tree12 = manifest.resolved_tree12()?;
        anyhow::ensure!(
            manifest_tree12 == tree12,
            "Manifest `{manifest_asset}` tree12 `{manifest_tree12}` != `{tree12}`"
        );
        let manifest_pack_asset = manifest.pack_asset_name()?;
        anyhow::ensure!(
            manifest_pack_asset == pack_asset,
            "Manifest `{manifest_asset}` pack_asset `{manifest_pack_asset}` != `{pack_asset}`"
        );
        let manifest_self_asset = manifest.manifest_asset_name()?;
        anyhow::ensure!(
            manifest_self_asset == manifest_asset,
            "Manifest `{manifest_asset}` manifest_asset `{manifest_self_asset}` != `{manifest_asset}`"
        );
        anyhow::ensure!(
            manifest.lean_toolchain.trim() == local_toolchain.trim(),
            "Manifest `{manifest_asset}` toolchain `{}` != local `{}`",
            manifest.lean_toolchain,
            local_toolchain
        );
        let expected_pack_sha256 = validate_sha256_hex(&manifest.pack_sha256)?;
        anyhow::ensure!(
            expected_pack_sha256 == index_pack_sha,
            "Manifest `{manifest_asset}` pack_sha256 `{expected_pack_sha256}` != latest.json pack_sha256 `{index_pack_sha}`"
        );
    
        // Fetch `cas-<tree12>.tlpack` and fail closed on any SHA-256 mismatch.
        let pack_path = stage.path().join(&pack_asset);
        let (pack_size_bytes, actual_pack_sha256) =
            fetch_with_fallback(&pack_asset, &pack_path, MAX_PACK_BYTES)?;
        if !actual_pack_sha256.eq_ignore_ascii_case(&expected_pack_sha256) {
            let _ = fs::remove_file(&pack_path);
            anyhow::bail!(
                "SHA-256 integrity mismatch for `{pack_asset}`: expected {expected_pack_sha256}, got {actual_pack_sha256}"
            );
        }
    
        let has_env_pubkey = std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
            .ok()
            .is_some_and(|s| !s.trim().is_empty());
        let allow_unattested_trusted = !is_untrusted && !has_env_pubkey;
    
        let (imported_actions, imported_blobs) = pack::import_pack_with_policy(
            store,
            &pack_path,
            Some(requested_domain),
            None,
            allow_unattested_trusted,
        )
        .with_context(|| format!("Failed to import verified `{pack_asset}` into CAS"))?;
    
        let hydrate = if is_untrusted {
            HydrateCasSummary::default()
        } else {
            hydrate_lake_build_from_cas(store, &lean_dir, requested_domain)
        };
    
        Ok(CachePullReport {
            status: "pulled".to_string(),
            repo,
            tag,
            source: chosen_transport.as_str().to_string(),
            selection: selection_label.to_string(),
            ancestor_distance,
            matched_commit,
            tree: manifest.tree,
            tree12,
            commit: manifest.commit,
            lean_toolchain: manifest.lean_toolchain,
            pack_asset,
            pack_sha256: actual_pack_sha256,
            pack_size_bytes,
            imported_actions,
            imported_blobs,
            modules_materialized: hydrate.modules_materialized,
            lake_traces_written: hydrate.lake_traces_written,
            verified_manifest_entries: hydrate.verified_manifest_entries,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            cas: None,
            dep_cones: None,
        })
    })();
    match (released, &cas_ctx) {
        (Ok(report), _) => Ok(report),
        (Err(release_err), Some((client, branch))) if cas_newest_available => {
            let cas_stage = stage.path().join("cas-newest");
            fs::create_dir_all(&cas_stage)?;
            match cas_pull(
                store,
                client,
                branch,
                &lean_dir,
                &ancestors,
                requested_domain,
                &cas.cone,
                &cas_stage,
                true,
                dep_cones,
            )? {
                CasAttempt::Done(report) => Ok(report),
                CasAttempt::Unavailable(_) => Err(release_err),
            }
        }
        (Err(e), _) => Err(e),
    }
}

pub fn run_cache_command(
    store: &mut TurboStore,
    json: bool,
    command: CacheCommands,
) -> Result<()> {
    match command {
        CacheCommands::Scope { project_dir, repo, out, pack_out } => {
            let lean_dir = resolve_lean_project_dir(&project_dir);
            let filter = current_tree_export_filter(store, &lean_dir, false, &[])?;
            if let Some(pack_out) = pack_out {
                let (actions, _, _, _) = pack::export_pack_with_delta_and_signing_key(
                    store, &pack_out, true, &HashSet::new(), &HashSet::new(), None,
                    Some(&filter), None, None,
                )?;
                anyhow::ensure!(actions > 0, "No reachable portable actions to stage");
            }
            let record = PublicationScope {
                repo: resolve_canonical_repo(repo.as_deref(), &project_dir, None, true)?,
                commit: git_stdout_trimmed(&project_dir, &["rev-parse", "HEAD"])?,
                tree: git_stdout_trimmed(&project_dir, &["rev-parse", "HEAD^{tree}"])?,
                project: project_in_tree(&lean_dir)?,
                actions: filter.allowed_actions.context("Unscoped publication actions")?.into_iter().collect(),
                replay_digests: filter.allowed_replay_artifact_digests.unwrap_or_default().into_iter().collect(),
            };
            std::fs::write(&out, serde_json::to_vec(&record)?)?;
            if json {
                println!("{}", serde_json::json!({"scope": out, "actions": record.actions.len()}));
            } else {
                println!("Recorded {} reachable actions in {}", record.actions.len(), out.display());
            }
            Ok(())
        }
        CacheCommands::Push {
            repo,
            tag,
            keep,
            project_dir,
            url,
            branch,
            scope,
            dep_cones,
            targets,
        } => {
            let cas = CasOptions {
                url,
                branch,
                cone: targets.into_iter().map(PathBuf::from).collect(),
                dep_cones,
            };
            let rep = run_cache_push(store, repo.as_deref(), tag.as_deref(), keep, &project_dir, &cas, scope.as_deref())?;
            if json {
                println!("{}", serde_json::to_string_pretty(&rep)?);
            } else if let Some(c) = &rep.cas {
                println!(
                    "[turbo-lean] CACHE PUSHED {} to {} ({}@{}): {} modules, {}/{} blobs uploaded ({} bytes zstd), {} ms",
                    rep.pack_asset,
                    c.url,
                    rep.repo,
                    c.branch,
                    c.modules,
                    c.uploaded_blobs,
                    c.blobs,
                    c.uploaded_bytes,
                    rep.elapsed_ms
                );
            } else {
                println!(
                    "[turbo-lean] CACHE PUSHED {} to {}@{} ({} actions, {} blobs, {} bytes, sha256={}.., pruned {}, {} ms)",
                    rep.pack_asset,
                    rep.repo,
                    rep.tag,
                    rep.exported_actions,
                    rep.exported_blobs,
                    rep.pack_size_bytes,
                    &rep.pack_sha256[..12],
                    rep.pruned_assets.len(),
                    rep.elapsed_ms
                );
            }
            Ok(())
        }
        CacheCommands::Pull {
            repo,
            tag,
            rev,
            project_dir,
            trust_domain,
            url,
            branch,
            cone,
            base,
            dep_cones,
        } => {
            let rep = run_cache_pull(
                store,
                repo.as_deref(),
                tag.as_deref(),
                &rev,
                &project_dir,
                base.as_deref(),
                true,
                &trust_domain,
                &CasOptions {
                    url,
                    branch,
                    cone,
                    dep_cones,
                },
            )?;
            if json {
                println!("{}", serde_json::to_string_pretty(&rep)?);
            } else {
                println!(
                    "[turbo-lean] CACHE PULLED {} from {}@{} via {} ({}, {} actions, {} blobs, {} modules hydrated, {} traces, {} ms)",
                    rep.pack_asset,
                    rep.repo,
                    rep.tag,
                    rep.source,
                    rep.selection,
                    rep.imported_actions,
                    rep.imported_blobs,
                    rep.modules_materialized,
                    rep.lake_traces_written,
                    rep.elapsed_ms
                );
            }
            Ok(())
        }
        CacheCommands::ReceiptPush {
            url,
            tool,
            tool_version,
            target_blake3,
            policy_blake3,
            status,
            summary,
            verification_receipt_blake3,
            signing_key,
        } => {
            let cas_url = url
                .or_else(|| std::env::var("LEANCI_CACHE_PROXY_URL").ok().filter(|s| !s.trim().is_empty()))
                .or_else(|| std::env::var("TURBO_LEAN_REMOTE_CACHE").ok().filter(|s| !s.trim().is_empty()))
                .ok_or_else(|| anyhow::anyhow!("`cache receipt-push` requires `--url` or `LEANCI_CACHE_PROXY_URL`"))?;
            let sk = signing_key
                .or_else(|| std::env::var("TURBO_LEAN_PACK_SIGNING_KEY").ok().filter(|s| !s.trim().is_empty()))
                .ok_or_else(|| anyhow::anyhow!("`cache receipt-push` requires `--signing-key` or `TURBO_LEAN_PACK_SIGNING_KEY`"))?;
            let key = crate::receipt::compute_stage4_receipt_cas_key(&crate::receipt::Stage4ReceiptKeyInput {
                schema: crate::receipt::STAGE4_RECEIPT_CAS_SCHEMA,
                tool,
                tool_version,
                target_blake3,
                policy_blake3,
            })?;
            let now_unix = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs() as i64)
                .unwrap_or(0);
            let signed = crate::receipt::sign_stage4_cas_receipt(
                &key,
                &status,
                now_unix,
                &summary,
                verification_receipt_blake3.as_deref(),
                &sk,
            )?;
            let tok = crate::rbe::resolve_rbe_auth_token(None);
            publish_stage4_receipt_cas(&cas_url, &key, &signed, tok.as_deref())?;
            let out = serde_json::json!({
                "published": true,
                "receipt_key": signed.receipt_key,
                "status": signed.status,
                "signer_pubkey_hex": signed.signer_pubkey_hex,
            });
            if json {
                println!("{}", serde_json::to_string_pretty(&out)?);
            } else {
                println!("[turbo-lean] PUBLISHED Stage-4 receipt {}", signed.receipt_key);
            }
            Ok(())
        }
        CacheCommands::ReceiptPull {
            url,
            tool,
            tool_version,
            target_blake3,
            policy_blake3,
            trusted_pubkey,
        } => {
            let cas_url = url
                .or_else(|| std::env::var("LEANCI_CACHE_PROXY_URL").ok().filter(|s| !s.trim().is_empty()))
                .or_else(|| std::env::var("TURBO_LEAN_REMOTE_CACHE").ok().filter(|s| !s.trim().is_empty()))
                .ok_or_else(|| anyhow::anyhow!("`cache receipt-pull` requires `--url` or `LEANCI_CACHE_PROXY_URL`"))?;
            let key = crate::receipt::compute_stage4_receipt_cas_key(&crate::receipt::Stage4ReceiptKeyInput {
                schema: crate::receipt::STAGE4_RECEIPT_CAS_SCHEMA,
                tool,
                tool_version,
                target_blake3,
                policy_blake3,
            })?;
            let tok = crate::rbe::resolve_rbe_auth_token(None);
            let found = lookup_stage4_receipt_cas(&cas_url, &key, trusted_pubkey.as_deref(), tok.as_deref())?;
            let out = match found {
                Some(rec) => serde_json::json!({
                    "hit": true,
                    "receipt_key": rec.receipt_key,
                    "status": rec.status,
                    "summary": rec.summary,
                    "signer_pubkey_hex": rec.signer_pubkey_hex,
                }),
                None => serde_json::json!({
                    "hit": false,
                    "receipt_key": key,
                }),
            };
            if json {
                println!("{}", serde_json::to_string_pretty(&out)?);
            } else {
                println!("[turbo-lean] Stage-4 receipt {key}: hit={}", out["hit"]);
            }
            Ok(())
        }
        CacheCommands::ProofStore {
            url,
            goal,
            witness,
            kind,
            axioms_mask,
            lean_githash,
            project_dir,
        } => {
            let cas_url = url
                .or_else(|| std::env::var("LEANCI_CACHE_PROXY_URL").ok().filter(|s| !s.trim().is_empty()))
                .or_else(|| std::env::var("TURBO_LEAN_REMOTE_CACHE").ok().filter(|s| !s.trim().is_empty()))
                .ok_or_else(|| anyhow::anyhow!("`cache proof-store` requires `--url` or `LEANCI_CACHE_PROXY_URL`"))?;
            let lean_dir = resolve_lean_project_dir(&project_dir);
            let tc = crate::module_builder::resolve_project_config(&lean_dir)
                .map(|c| c.toolchain)
                .unwrap_or_else(|_| "lean4".to_string());
            let gh = lean_githash.unwrap_or_else(|| tc.clone());
            let goal_key = crate::rbe::compute_proof_subgoal_cas_key(&gh, axioms_mask, &goal);
            let rec = crate::rbe::ProofSubgoalCasRecord {
                schema: crate::rbe::PROOF_SUBGOAL_CAS_SCHEMA,
                kind,
                lean_toolchain: tc,
                witness,
                metadata: serde_json::json!({}),
            };
            let tok = crate::rbe::resolve_rbe_auth_token(None);
            crate::rbe::store_proof_subgoal_cas(&cas_url, &goal_key, &rec, tok.as_deref())?;
            let out = serde_json::json!({
                "stored": true,
                "goal_key": goal_key,
                "normalized_goal": crate::rbe::alpha_normalize_pruned_goal(&goal),
            });
            if json {
                println!("{}", serde_json::to_string_pretty(&out)?);
            } else {
                println!("[turbo-lean] STORED proof subgoal {goal_key}");
            }
            Ok(())
        }
        CacheCommands::ProofVerify {
            url,
            goal,
            axioms_mask,
            lean_githash,
            project_dir,
            prefix_source,
            decl_name,
            decl_signature,
        } => {
            let cas_url = url
                .or_else(|| std::env::var("LEANCI_CACHE_PROXY_URL").ok().filter(|s| !s.trim().is_empty()))
                .or_else(|| std::env::var("TURBO_LEAN_REMOTE_CACHE").ok().filter(|s| !s.trim().is_empty()));
            let lean_dir = resolve_lean_project_dir(&project_dir);
            let tc = crate::module_builder::resolve_project_config(&lean_dir)
                .map(|c| c.toolchain)
                .unwrap_or_else(|_| "lean4".to_string());
            let gh = lean_githash.unwrap_or_else(|| tc.clone());
            let goal_key = crate::rbe::compute_proof_subgoal_cas_key(&gh, axioms_mask, &goal);
            let ro_roots = crate::db::parse_ro_cas_dirs();
            let tok = crate::rbe::resolve_rbe_auth_token(None);
            let found = crate::rbe::lookup_proof_subgoal_cas(
                &goal_key,
                &ro_roots,
                cas_url.as_deref(),
                tok.as_deref(),
            )?;
            let out = match found {
                None => serde_json::json!({
                    "hit": false,
                    "accepted": false,
                    "goal_key": goal_key,
                }),
                Some(rec) => {
                    match crate::rbe::verify_proof_subgoal_witness_with_kernel(
                        store,
                        &lean_dir,
                        &prefix_source,
                        &decl_name,
                        &decl_signature,
                        &rec,
                    )? {
                        crate::rbe::VerifiedProofWitnessOutcome::Accepted {
                            witness,
                            elapsed_ms,
                        } => serde_json::json!({
                            "hit": true,
                            "accepted": true,
                            "goal_key": goal_key,
                            "witness": witness,
                            "elapsed_ms": elapsed_ms,
                        }),
                        crate::rbe::VerifiedProofWitnessOutcome::Rejected { reason } => serde_json::json!({
                            "hit": true,
                            "accepted": false,
                            "goal_key": goal_key,
                            "rejected_reason": reason,
                        }),
                    }
                }
            };
            if json {
                println!("{}", serde_json::to_string_pretty(&out)?);
            } else {
                println!(
                    "[turbo-lean] proof subgoal {goal_key}: hit={} accepted={}",
                    out["hit"], out["accepted"]
                );
            }
            Ok(())
        }
    }
}

// --------------------------------------------------------------------------- `cas.lean.ci` per-module CAS

pub const CAS_MANIFEST_SCHEMA: u32 = 1;
pub const DEFAULT_CAS_BRANCH: &str = "main";
pub const DEFAULT_CAS_AUDIENCE: &str = "https://cas.lean.ci";
const CAS_WORKERS: usize = 32;
const CAS_MISSING_BATCH: usize = 65_536;
const MAX_CAS_BLOB_BYTES: u64 = 2 * 1024 * 1024 * 1024;
const MAX_CAS_RAW_BLOB_BYTES: u64 = 8 * 1024 * 1024 * 1024;
const MAX_CAS_MANIFEST_BYTES: u64 = 64 * 1024 * 1024;
const CAS_ZSTD_LEVEL: i32 = 3;

/// Validate a `[cache] url` / `--url` CAS endpoint: `http(s)://host[:port][/prefix]`, no
/// credentials, query or fragment.
pub fn validate_cas_url(raw: &str) -> Result<String> {
    let t = raw.trim().trim_end_matches('/');
    let rest = t
        .strip_prefix("https://")
        .or_else(|| t.strip_prefix("http://"))
        .ok_or_else(|| anyhow::anyhow!("CAS url `{raw}` must start with https:// or http://"))?;
    let authority = rest.split('/').next().unwrap_or("");
    anyhow::ensure!(
        !authority.is_empty() && !t.contains(['?', '#', '@', ' ', '\\']),
        "Invalid CAS url `{raw}`"
    );
    Ok(t.to_string())
}

/// Validate a CAS branch name (accepts and strips `refs/heads/`).
pub fn validate_cas_branch(raw: &str) -> Result<String> {
    let b = raw.trim();
    let b = b.strip_prefix("refs/heads/").unwrap_or(b);
    anyhow::ensure!(
        !b.is_empty()
            && b.len() <= 255
            && !b.starts_with(['-', '/', '.'])
            && !b.ends_with(['/', '.'])
            && !b.contains("..")
            && !b.contains("//")
            && !b.ends_with(".lock")
            && b.bytes().all(|c| c.is_ascii_alphanumeric()
                || matches!(c, b'.' | b'_' | b'-' | b'/' | b'+' | b'@')),
        "Invalid CAS branch `{raw}`"
    );
    Ok(b.to_string())
}

fn percent_encode_segment(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// CAS endpoint: `--url` (when explicit overrides are allowed) -> `LEANCI_CACHE_PROXY_URL` ->
/// `[cache] url` (read from the pinned `--base` revision under `pr-verify`).
fn resolve_cas_url(
    explicit: Option<&str>,
    allow_explicit: bool,
    cfg: &CacheConfig,
    config_rev: Option<&str>,
) -> Result<Option<CasEndpoint>> {
    if allow_explicit {
        if let Some(raw) = explicit.filter(|s| !s.trim().is_empty()) {
            return Ok(Some(CasEndpoint::new(
                validate_cas_url(raw)?,
                CasUrlSource::Explicit,
            )));
        }
    }
    if let Some(raw) = read_proxy_url() {
        match validate_cas_url(&raw) {
            Ok(url) => return Ok(Some(CasEndpoint::new(url, CasUrlSource::Env))),
            Err(e) => {
                eprintln!("[turbo-lean] warning: ignoring LEANCI_CACHE_PROXY_URL for /v1/cas: {e}")
            }
        }
    }
    Ok(cfg.url.clone().map(|url| {
        let source = if config_rev.is_some() {
            CasUrlSource::PinnedConfig
        } else {
            CasUrlSource::WorkingTreeConfig
        };
        CasEndpoint::new(url, source)
    }))
}

/// Where a CAS url came from; decides whether credentials may be sent to it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CasUrlSource {
    /// `--url` on the command line.
    Explicit,
    /// `LEANCI_CACHE_PROXY_URL` (also keeps the legacy GitHub Release publish on push).
    Env,
    /// `[cache] url` read from a pinned `--base` revision.
    PinnedConfig,
    /// `[cache] url` from the checked-out working tree, which a PR may control.
    WorkingTreeConfig,
}

#[derive(Debug, Clone)]
struct CasEndpoint {
    url: String,
    source: CasUrlSource,
}

impl CasEndpoint {
    fn new(url: String, source: CasUrlSource) -> Self {
        Self { url, source }
    }

    /// `scheme://host[:port]` of the endpoint, used as the OIDC audience so a token minted for
    /// one endpoint is useless at any other.
    fn origin(&self) -> String {
        let (scheme, rest) = self.url.split_once("://").unwrap_or(("https", &self.url));
        format!("{scheme}://{}", rest.split('/').next().unwrap_or(""))
    }

    /// Static tokens (`LEANCI_CACHE_PROXY_TOKEN`) go only to endpoints the operator chose, or to
    /// the well-known `https://cas.lean.ci`; never to a PR-controlled working-tree url.
    fn may_send_static_token(&self) -> bool {
        self.source != CasUrlSource::WorkingTreeConfig || self.origin() == DEFAULT_CAS_AUDIENCE
    }
}

/// The branch a push publishes: `--branch` -> the GitHub Actions branch being built ->
/// `[cache] branch` -> `main`.
fn resolve_push_branch(explicit: Option<&str>, cfg: &CacheConfig) -> Result<String> {
    if let Some(b) = explicit.filter(|s| !s.trim().is_empty()) {
        return validate_cas_branch(b);
    }
    if let Some(b) = std::env::var("GITHUB_REF")
        .ok()
        .and_then(|r| r.strip_prefix("refs/heads/").map(str::to_string))
    {
        return validate_cas_branch(&b);
    }
    validate_cas_branch(cfg.branch.as_deref().unwrap_or(DEFAULT_CAS_BRANCH))
}

fn is_zero_i64(v: &i64) -> bool {
    *v == 0
}

/// Shape of the `/v1/cas` manifest (`manifests/{tree12}.json`), shared by push and pull.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasManifest {
    pub schema: u32,
    pub repo: String,
    pub commit: String,
    pub tree: String,
    pub tree12: String,
    pub lean_toolchain: String,
    #[serde(default)]
    pub lake_manifest_sha256: String,
    #[serde(default, skip_serializing_if = "is_zero_i64")]
    pub created_at_unix: i64,
    /// `direct_deps` were taken from the project DAG; `--cone` slicing is only sound when true.
    #[serde(default)]
    pub deps_complete: bool,
    pub modules: Vec<CasModule>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ed25519_pubkey: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ed25519_signature: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasModule {
    /// Lean module name (`""` for non-module actions such as theorem shards).
    pub module: String,
    pub action_key: String,
    #[serde(default)]
    pub direct_deps: Vec<String>,
    pub outputs: Vec<CasOutput>,
    pub action: CasActionMeta,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasOutput {
    pub blob_hash: String,
    pub kind: String,
    pub size_bytes: u64,
    pub rel_path: String,
    pub zstd: bool,
}

/// `ActionRecord` fields needed to re-import an action exactly as `.tlpack` would.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CasActionMeta {
    pub toolchain_githash: String,
    pub kind: String,
    #[serde(default)]
    pub output_manifest_hash: String,
    #[serde(default)]
    pub fencing_token: i64,
    #[serde(default)]
    pub duration_ms: i64,
    #[serde(default)]
    pub peak_pss_bytes: i64,
    #[serde(default)]
    pub heartbeats: i64,
}

#[derive(Debug, Clone, Deserialize)]
struct CasLatestIndex {
    schema: u32,
    repo: String,
    branch: String,
    #[serde(default)]
    entries: Vec<CasLatestEntry>,
}

#[derive(Debug, Clone, Deserialize)]
struct CasLatestEntry {
    tree12: String,
    tree: String,
    commit: String,
    lean_toolchain: String,
    manifest_blake3: String,
}

/// Module name of an action from its `.olean` output path (`.../lib/lean/A/B.olean` -> `A.B`).
pub fn cas_module_name(outputs: &[BlobEntry]) -> String {
    outputs
        .iter()
        .filter(|o| o.rel_path.ends_with(".olean"))
        .find_map(|o| {
            let rel = o.rel_path.replace('\\', "/");
            let tail = rel
                .rsplit_once("/lib/lean/")
                .map(|(_, t)| t.to_string())
                .or_else(|| rel.strip_prefix("lib/lean/").map(str::to_string))?;
            Some(tail.trim_end_matches(".olean").replace('/', "."))
        })
        .unwrap_or_default()
}

/// Transitive import closure of `roots` over the manifest's `direct_deps`.
pub fn cas_cone_closure(modules: &[CasModule], roots: &[String]) -> BTreeSet<String> {
    let deps: HashMap<&str, &[String]> = modules
        .iter()
        .map(|m| (m.module.as_str(), m.direct_deps.as_slice()))
        .collect();
    let mut seen = BTreeSet::new();
    let mut stack: Vec<String> = roots.to_vec();
    while let Some(m) = stack.pop() {
        if seen.insert(m.clone()) {
            if let Some(ds) = deps.get(m.as_str()) {
                stack.extend(ds.iter().filter(|d| !seen.contains(*d)).cloned());
            }
        }
    }
    seen
}

/// Map `--cone` targets (`.lean` paths or module names) to manifest module names.
fn cas_cone_roots(
    targets: &[PathBuf],
    lean_dir: &Path,
    modules: &[CasModule],
) -> Result<Vec<String>> {
    let known: HashSet<&str> = modules.iter().map(|m| m.module.as_str()).collect();
    let mut roots = Vec::new();
    for target in targets {
        let raw = target.to_string_lossy().to_string();
        let candidate = if raw.ends_with(".lean") {
            let abs = if target.is_absolute() {
                target.clone()
            } else {
                std::env::current_dir()?.join(target)
            };
            let abs = abs.canonicalize().unwrap_or(abs);
            let rel = abs
                .strip_prefix(lean_dir)
                .map(Path::to_path_buf)
                .unwrap_or_else(|_| target.clone());
            rel.to_string_lossy()
                .trim_end_matches(".lean")
                .replace(['/', '\\'], ".")
        } else {
            raw.clone()
        };
        // Tolerate a `srcDir` prefix (`src/Foo/Bar.lean` -> `Foo.Bar`).
        let found = if known.contains(candidate.as_str()) {
            Some(candidate.clone())
        } else {
            known
                .iter()
                .filter(|m| !m.is_empty() && candidate.ends_with(&format!(".{m}")))
                .max_by_key(|m| m.len())
                .map(|m| m.to_string())
        };
        roots.push(found.ok_or_else(|| {
            anyhow::anyhow!("`--cone {raw}` (module `{candidate}`) is not in the CAS manifest")
        })?);
    }
    Ok(roots)
}

/// Request an OIDC token for `audience` from the GitHub Actions runtime, if running there with
/// `permissions: id-token: write`.
fn github_actions_oidc_token(audience: &str) -> Result<Option<String>> {
    let (Ok(url), Ok(req_token)) = (
        std::env::var("ACTIONS_ID_TOKEN_REQUEST_URL"),
        std::env::var("ACTIONS_ID_TOKEN_REQUEST_TOKEN"),
    ) else {
        return Ok(None);
    };
    anyhow::ensure!(
        url.starts_with("https://") || pack::is_loopback_http_url(&url),
        "Refusing non-HTTPS ACTIONS_ID_TOKEN_REQUEST_URL"
    );
    let sep = if url.contains('?') { '&' } else { '?' };
    let full = format!("{url}{sep}audience={}", percent_encode_segment(audience));
    let resp = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(20))
        .redirects(0)
        .build()
        .get(&full)
        .set("Authorization", &format!("Bearer {req_token}"))
        .set("Accept", "application/json")
        .call()
        .map_err(|e| anyhow::anyhow!("GitHub Actions OIDC token request failed: {e}"))?;
    let body: serde_json::Value = serde_json::from_reader(resp.into_reader().take(MAX_INDEX_BYTES))
        .context("Invalid GitHub Actions OIDC token response")?;
    Ok(body
        .get("value")
        .and_then(|v| v.as_str())
        .map(str::to_string))
}

/// Minimal blocking client for the `/v1/cas` protocol.
struct CasClient {
    base: String,
    endpoint: CasEndpoint,
    repo: String,
    agent: ureq::Agent,
    token: std::sync::OnceLock<Option<String>>,
    /// Set once an anonymous read was refused: the repository is private.
    auth_reads: std::sync::atomic::AtomicBool,
}

enum CasReply {
    Ok(Box<ureq::Response>),
    Status(u16, String),
}

impl CasClient {
    fn new(endpoint: &CasEndpoint, repo: &str) -> Self {
        Self {
            base: endpoint.url.trim_end_matches('/').to_string(),
            endpoint: endpoint.clone(),
            repo: repo.to_string(),
            agent: ureq::AgentBuilder::new()
                .timeout_connect(Duration::from_secs(10))
                .timeout(Duration::from_secs(600))
                .max_idle_connections(CAS_WORKERS * 2)
                .max_idle_connections_per_host(CAS_WORKERS)
                .redirects(0)
                .build(),
            token: std::sync::OnceLock::new(),
            auth_reads: std::sync::atomic::AtomicBool::new(false),
        }
    }

    fn secure_transport(&self) -> bool {
        self.base.starts_with("https://") || pack::is_loopback_http_url(&self.base)
    }

    fn static_token(&self) -> Option<String> {
        read_proxy_token().filter(|_| self.endpoint.may_send_static_token())
    }

    /// Whether a credential could be produced, without minting one (no OIDC round-trip).
    fn can_authenticate(&self) -> bool {
        self.secure_transport()
            && (self.static_token().is_some()
                || std::env::var_os("ACTIONS_ID_TOKEN_REQUEST_URL").is_some())
    }

    /// `LEANCI_CACHE_PROXY_TOKEN` / `TURBO_LEAN_REMOTE_TOKEN` (see `may_send_static_token`), else a
    /// GitHub Actions OIDC token whose audience is this endpoint's origin (overridable with
    /// `LEANCI_CAS_OIDC_AUDIENCE`). Never sent over plain HTTP to non-loopback hosts.
    fn token(&self) -> Option<&str> {
        self.token
            .get_or_init(|| {
                if !self.secure_transport() {
                    return None;
                }
                self.static_token().or_else(|| {
                    // The audience override (e.g. an alias of cas.lean.ci) is honoured only for
                    // operator-chosen endpoints; a PR-controlled url gets its own origin.
                    let aud = std::env::var("LEANCI_CAS_OIDC_AUDIENCE")
                        .ok()
                        .filter(|s| !s.trim().is_empty())
                        .filter(|_| self.endpoint.source != CasUrlSource::WorkingTreeConfig)
                        .unwrap_or_else(|| self.endpoint.origin());
                    github_actions_oidc_token(&aud).unwrap_or_else(|e| {
                        eprintln!("[turbo-lean] warning: {e}");
                        None
                    })
                })
            })
            .as_deref()
    }

    fn repo_path(&self, tail: &str) -> String {
        format!("/v1/cas/repos/{}/{tail}", self.repo)
    }

    fn send(
        &self,
        method: &str,
        path: &str,
        auth: bool,
        content_type: Option<&str>,
        body: Option<&[u8]>,
    ) -> Result<CasReply> {
        let url = format!("{}{path}", self.base);
        let idempotent = matches!(method, "GET" | "HEAD" | "PUT");
        let max_attempts = if idempotent { 4 } else { 1 };
        let mut last_err = None;
        for attempt in 0..max_attempts {
            if attempt > 0 {
                std::thread::sleep(Duration::from_millis(100 * (1u64 << (attempt - 1))));
            }
            let mut req = self
                .agent
                .request(method, &url)
                .set("User-Agent", "turbo-lean-cas");
            if let Some(ct) = content_type {
                req = req.set("Content-Type", ct);
            }
            if auth {
                if let Some(tok) = self.token() {
                    req = req.set("Authorization", &format!("Bearer {tok}"));
                }
            }
            let res = match body {
                Some(b) => req.send_bytes(b),
                None => req.call(),
            };
            match res {
                Ok(resp) => return Ok(CasReply::Ok(Box::new(resp))),
                Err(ureq::Error::Status(code, resp)) => {
                    let mut text = String::new();
                    let _ = resp.into_reader().take(64 * 1024).read_to_string(&mut text);
                    if attempt + 1 < max_attempts && matches!(code, 429 | 500 | 502 | 503 | 504) {
                        continue;
                    }
                    return Ok(CasReply::Status(code, text));
                }
                Err(ureq::Error::Transport(e)) => {
                    last_err = Some(e);
                }
            }
        }
        anyhow::bail!("{method} {url}: {}", last_err.unwrap())
    }

    /// GET, anonymously first (CDN-cacheable) and with credentials once the repo proves private.
    fn get(&self, path: &str) -> Result<CasReply> {
        use std::sync::atomic::Ordering;
        let authed = self.auth_reads.load(Ordering::Relaxed);
        let reply = self.send("GET", path, authed, None, None)?;
        if !authed && self.can_authenticate() {
            if let CasReply::Status(401 | 403 | 404, _) = reply {
                let retry = self.send("GET", path, true, None, None)?;
                if matches!(retry, CasReply::Ok(_)) {
                    self.auth_reads.store(true, Ordering::Relaxed);
                }
                return Ok(retry);
            }
        }
        Ok(reply)
    }

    fn get_small(&self, path: &str, max: u64) -> Result<Result<Vec<u8>, (u16, String)>> {
        match self.get(path)? {
            CasReply::Ok(resp) => {
                let mut buf = Vec::new();
                resp.into_reader().take(max + 1).read_to_end(&mut buf)?;
                anyhow::ensure!(buf.len() as u64 <= max, "{path} exceeds {max} bytes");
                Ok(Ok(buf))
            }
            CasReply::Status(code, text) => Ok(Err((code, text))),
        }
    }
}

/// Collect portable module build outputs. Internal observation and proof records are not modules.
fn collect_portable_actions(store: &TurboStore) -> Result<Vec<crate::db::ActionRecord>> {
    let mut stmt = store.conn.prepare_cached(
        "SELECT a.action_key, a.toolchain_githash, a.kind, a.fencing_token,
                COALESCE(a.output_manifest_hash, ''), a.duration_ms, a.peak_pss_bytes, a.heartbeats,
                b.blob_hash, b.kind, b.size_bytes, ao.rel_path
         FROM actions a
         JOIN action_outputs ao ON ao.action_key = a.action_key
         JOIN blobs b ON b.blob_hash = ao.blob_hash
         WHERE a.kind = 'module_unit' AND a.status = 'completed'
          AND a.trust_domain = 'trusted' AND b.trust_domain = 'trusted'
         ORDER BY a.action_key ASC, ao.rel_path ASC",
    )?;
    let mut rows = stmt.query([])?;
    let mut actions: Vec<crate::db::ActionRecord> = Vec::new();
    while let Some(r) = rows.next()? {
        let key: String = r.get(0)?;
        if actions.last().map(|a| a.action_key.as_str()) != Some(key.as_str()) {
            actions.push(crate::db::ActionRecord {
                action_key: key,
                toolchain_githash: r.get(1)?,
                kind: r.get(2)?,
                status: "completed".into(),
                fencing_token: r.get(3)?,
                output_manifest_hash: r.get(4)?,
                duration_ms: r.get(5)?,
                peak_pss_bytes: r.get(6)?,
                heartbeats: r.get(7)?,
                trust_domain: "trusted".into(),
                outputs: Vec::new(),
            });
        }
        let action = actions.last_mut().expect("pushed above");
        action.outputs.push(BlobEntry {
            blob_hash: r.get(8)?,
            kind: r.get(9)?,
            size_bytes: r.get::<_, i64>(10)?.max(0) as u64,
            rel_path: r.get(11)?,
        });
    }
    actions.retain(|a| {
        !a.outputs.is_empty()
            && a.outputs.len() <= 64
            && a.outputs
                .iter()
                .all(|o| pack::is_portable_artifact(&o.kind, &o.rel_path))
    });
    Ok(actions)
}

type LocalBlobCandidates = Vec<(PathBuf, PathBuf)>;

/// Where a local CAS blob's raw bytes may live (inflating cold `TLZ1` bodies first).
pub(crate) fn local_blob_candidates(store: &TurboStore, hash: &str) -> Result<LocalBlobCandidates> {
    anyhow::ensure!(crate::db::canonical_digest(hash), "Invalid CAS blob digest `{hash}`");
    let shared = pack::shared_cas_blobs_dir_for_store(&store.root);
    let shared_stop = shared.parent().unwrap_or(&shared).to_path_buf();
    Ok(vec![
        (store.root.clone(), store.ensure_blob_uncompressed(hash)?),
        (shared_stop.clone(), shared.join(&hash[..2]).join(hash)),
        (shared_stop, shared.join(hash)),
    ])
}

/// Raw bytes of a local CAS blob, `O_NOFOLLOW`-anchored, BLAKE3- and size-checked.
pub(crate) fn read_local_blob(candidates: &[(PathBuf, PathBuf)], hash: &str, size: u64) -> Result<Vec<u8>> {
    if crate::db::canonical_digest(hash) {
        for (anchor, path) in candidates {
            if let Some(bytes) = crate::db::read_cas_blob_verified_anchored(Some(anchor), path, hash, Some(size)) {
                return Ok(bytes);
            }
        }
        if let Some((_, bytes)) = crate::db::try_open_verified_ro_cas_blob(hash, Some(size))? {
            return Ok(bytes);
        }
    }
    anyhow::bail!("Local CAS blob {hash} is missing or corrupt; rebuild before `cache push`")
}

/// Run `job` over `items` on up to `CAS_WORKERS` threads, stopping at the first error.
fn run_parallel<T: Sync, R: Send>(
    items: &[T],
    job: impl Fn(&T) -> Result<R> + Sync,
) -> Result<Vec<R>> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let results: std::sync::Mutex<Vec<(usize, R)>> =
        std::sync::Mutex::new(Vec::with_capacity(items.len()));
    let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
    std::thread::scope(|s| {
        for _ in 0..CAS_WORKERS.min(items.len().max(1)) {
            s.spawn(|| loop {
                if failed.load(Ordering::Relaxed) {
                    break;
                }
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(item) = items.get(i) else { break };
                match job(item) {
                    Ok(r) => results.lock().unwrap().push((i, r)),
                    Err(e) => {
                        failed.store(true, Ordering::Relaxed);
                        first_err.lock().unwrap().get_or_insert(e);
                        break;
                    }
                }
            });
        }
    });
    if let Some(e) = first_err.into_inner().unwrap() {
        return Err(e);
    }
    let mut out = results.into_inner().unwrap();
    out.sort_by_key(|(i, _)| *i);
    Ok(out.into_iter().map(|(_, r)| r).collect())
}

/// `Unavailable` reason when the CAS only has a newest-toolchain (non-ancestor) manifest.
const CAS_NO_ANCESTOR: &str = "no CAS manifest for an ancestor of this commit";

/// Downloaded bytes that do not match their declared BLAKE3/size: never fall back past this.
#[derive(Debug)]
struct CasIntegrityError(String);

impl std::fmt::Display for CasIntegrityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CasIntegrityError {}

/// Mirror of the server's output rules, re-checked client-side before anything is imported.
fn cas_output_is_valid(o: &CasOutput) -> bool {
    o.zstd
        && o.blob_hash.len() == 64
        && o.blob_hash.bytes().all(|b| b.is_ascii_hexdigit())
        && !o.kind.is_empty()
        && o.kind.len() <= 64
        && o.kind
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && o.size_bytes <= MAX_CAS_RAW_BLOB_BYTES
        && !o.rel_path.is_empty()
        && o.rel_path.len() <= 4096
        && !o.rel_path.starts_with('/')
        && !o.rel_path.contains(['\\', '\0'])
        && !o.rel_path.split('/').any(|seg| seg == "..")
        && pack::is_portable_artifact(&o.kind, &o.rel_path)
}

/// Outcome of a CAS attempt: done, or unavailable (the caller falls back to GitHub Releases).
enum CasAttempt<T> {
    Done(T),
    Unavailable(String),
}

struct CasPushStats {
    branch: String,
    dep_cone_modules: usize,
    modules: usize,
    blobs: usize,
    uploaded_blobs: usize,
    uploaded_bytes: u64,
    already_published: bool,
    deps_complete: bool,
    authority_entries_published: Option<usize>,
}

fn cas_manifest_signing_digest(manifest: &CasManifest) -> Result<[u8; 32]> {
    let mut unsigned = manifest.clone();
    unsigned.ed25519_pubkey = None;
    unsigned.ed25519_signature = None;
    let payload = serde_json::to_vec(&unsigned)?;
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-cas-manifest-sig-v1\n");
    h.update(&payload);
    Ok(*h.finalize().as_bytes())
}

fn sign_cas_manifest_ed25519(manifest: &mut CasManifest, signing_key_hex: &str) -> Result<()> {
    use ed25519_dalek::{Signer, SigningKey};
    let sk = SigningKey::from_bytes(&pack::decode_hex_fixed::<32>(signing_key_hex.trim())?);
    let dig = cas_manifest_signing_digest(manifest)?;
    let sig = sk.sign(&dig);
    manifest.ed25519_pubkey = Some(pack::encode_hex_bytes(sk.verifying_key().as_bytes()));
    manifest.ed25519_signature = Some(pack::encode_hex_bytes(&sig.to_bytes()));
    Ok(())
}

fn verify_cas_manifest_ed25519(manifest: &CasManifest, trusted_pubkey_hex: &str) -> Result<()> {
    use ed25519_dalek::{Signature, VerifyingKey};
    let pk_bytes = pack::decode_hex_fixed::<32>(trusted_pubkey_hex.trim())?;
    let vk = VerifyingKey::from_bytes(&pk_bytes)
        .map_err(|_| CasIntegrityError("Invalid Ed25519 trusted public key".to_string()))?;
    let emb_pk = manifest.ed25519_pubkey.as_deref().ok_or_else(|| {
        CasIntegrityError("CAS manifest missing `ed25519_pubkey`".to_string())
    })?;
    let emb_sig = manifest.ed25519_signature.as_deref().ok_or_else(|| {
        CasIntegrityError("CAS manifest missing `ed25519_signature`".to_string())
    })?;
    let emb_pk_bytes = pack::decode_hex_fixed::<32>(emb_pk.trim())
        .map_err(|e| CasIntegrityError(format!("Malformed CAS manifest pubkey: {e}")))?;
    if emb_pk_bytes != pk_bytes {
        return Err(CasIntegrityError(
            "CAS manifest Ed25519 public key does not match `TURBO_LEAN_PACK_TRUSTED_PUBKEY`".to_string(),
        )
        .into());
    }
    let sig_bytes = pack::decode_hex_fixed::<64>(emb_sig.trim())
        .map_err(|e| CasIntegrityError(format!("Malformed CAS manifest signature: {e}")))?;
    let sig = Signature::from_bytes(&sig_bytes);
    let dig = cas_manifest_signing_digest(manifest)?;
    vk.verify_strict(&dig, &sig).map_err(|_| {
        CasIntegrityError("CAS manifest Ed25519 signature verification failed".to_string())
    })?;
    Ok(())
}

pub const CAS_BATCH_STREAM_MAGIC: &[u8; 8] = b"LCASB01\n";
pub const CAS_BATCH_STREAM_MAX_HASHES: usize = 16_384;

/// Encode a `WIRE_CONTRACT.md` Section 2A `LCASB01\n` `zstd`-compressed batch stream.
pub fn encode_cas_batch_stream_zstd(
    records: &[([u8; 32], &[u8])],
    zstd_level: i32,
) -> Result<Vec<u8>> {
    let mut raw = Vec::new();
    raw.extend_from_slice(CAS_BATCH_STREAM_MAGIC);
    for (hash_raw, payload) in records {
        let len_u32 = u32::try_from(payload.len())
            .context("Batch-stream blob exceeds 4 GiB u32 payload_len limit")?;
        raw.extend_from_slice(hash_raw);
        raw.extend_from_slice(&len_u32.to_le_bytes());
        raw.extend_from_slice(payload);
    }
    raw.extend_from_slice(&[0u8; 36]);
    Ok(zstd::stream::encode_all(&raw[..], zstd_level)?)
}

/// Decode and BLAKE3-verify a `WIRE_CONTRACT.md` Section 2A `LCASB01\n` `zstd`-compressed batch
/// stream fail-closed, writing verified blobs into `dest_dir/<hash_hex>`.
pub fn decode_cas_batch_stream_zstd<R: Read>(
    mut reader: R,
    expected_sizes: &HashMap<String, u64>,
    dest_dir: &Path,
) -> Result<HashSet<String>> {
    let mut decoder = zstd::stream::read::Decoder::new(&mut reader)
        .map_err(|e| CasIntegrityError(format!("CAS batch-stream is not a valid zstd stream: {e}")))?;
    let mut magic = [0u8; 8];
    decoder.read_exact(&mut magic).map_err(|e| {
        CasIntegrityError(format!("CAS batch-stream truncated or corrupt before magic header: {e}"))
    })?;
    if &magic != CAS_BATCH_STREAM_MAGIC {
        return Err(CasIntegrityError(format!(
            "CAS batch-stream invalid magic header {:?} (expected `LCASB01\\n`)",
            magic
        ))
        .into());
    }
    let mut received = HashSet::with_capacity(expected_sizes.len());
    let mut hdr = [0u8; 36];
    let mut io_buf = vec![0u8; 64 * 1024];
    loop {
        decoder.read_exact(&mut hdr).map_err(|e| {
            CasIntegrityError(format!("CAS batch-stream truncated before 36-byte EOF sentinel: {e}"))
        })?;
        let mut hash_raw = [0u8; 32];
        hash_raw.copy_from_slice(&hdr[..32]);
        let payload_len = u32::from_le_bytes([hdr[32], hdr[33], hdr[34], hdr[35]]);
        if hash_raw == [0u8; 32] {
            if payload_len != 0 {
                return Err(CasIntegrityError(format!(
                    "CAS batch-stream zero-hash record has non-zero payload_len {payload_len}"
                ))
                .into());
            }
            break;
        }
        let hash_hex = pack::encode_hex_bytes(&hash_raw);
        let Some(&exp_size) = expected_sizes.get(&hash_hex) else {
            return Err(CasIntegrityError(format!(
                "CAS batch-stream returned unsolicited blob `{hash_hex}`"
            ))
            .into());
        };
        if !received.insert(hash_hex.clone()) {
            return Err(CasIntegrityError(format!(
                "CAS batch-stream returned duplicate blob `{hash_hex}`"
            ))
            .into());
        }
        if payload_len as u64 != exp_size {
            return Err(CasIntegrityError(format!(
                "CAS batch-stream size mismatch for `{hash_hex}`: got {payload_len}, expected {exp_size}"
            ))
            .into());
        }
        let dest = dest_dir.join(&hash_hex);
        let write_res = (|| -> Result<()> {
            let mut out = std::io::BufWriter::new(fs::File::create(&dest)?);
            let mut hasher = blake3::Hasher::new();
            let mut rem = payload_len as usize;
            while rem > 0 {
                let chunk = rem.min(io_buf.len());
                decoder.read_exact(&mut io_buf[..chunk]).map_err(|e| {
                    CasIntegrityError(format!(
                        "CAS batch-stream corrupt or truncated payload for `{hash_hex}`: {e}"
                    ))
                })?;
                hasher.update(&io_buf[..chunk]);
                out.write_all(&io_buf[..chunk])?;
                rem -= chunk;
            }
            out.flush()?;
            let actual = hasher.finalize();
            if actual.as_bytes() != &hash_raw {
                return Err(CasIntegrityError(format!(
                    "BLAKE3 integrity mismatch in CAS batch-stream for `{hash_hex}`: got {}",
                    actual.to_hex()
                ))
                .into());
            }
            Ok(())
        })();
        if write_res.is_err() {
            let _ = fs::remove_file(&dest);
            return Err(write_res.unwrap_err());
        }
    }
    drop(decoder);
    let mut eof_sink = [0u8; 256];
    while reader.read(&mut eof_sink).unwrap_or(0) > 0 {}
    Ok(received)
}

/// Explicit handoff from the trusted build to its publisher. Never load a receipt from
/// repository configuration or an automatically discovered path.
#[derive(Serialize, Deserialize)]
struct PublicationScope {
    repo: String,
    commit: String,
    tree: String,
    project: String,
    actions: BTreeSet<String>,
    replay_digests: BTreeSet<String>,
}

fn project_in_tree(lean_dir: &Path) -> Result<String> {
    git_stdout_trimmed(lean_dir, &["rev-parse", "--show-prefix"])
}

/// Action keys of the current tree's build (the import cones of every root lib/exe target), so
/// a manifest describes this commit rather than everything the local store ever built. With
/// `dep_cones`, dependency packages are published as dependency cones, so each target's cone
/// is the trusted build's own DAG (dependencies as external `.olean`s), the one that computed
/// these keys; a dependency with a Lake recipe (ProofWidgets) cannot be expanded into nodes.
fn current_tree_export_filter(
    store: &TurboStore,
    lean_dir: &Path,
    dep_cones: bool,
    targets: &[String],
) -> Result<pack::ExportInclusionFilter> {
    let canon = lean_dir.canonicalize()?;
    if !targets.is_empty() {
        let filter = crate::module_builder::build_cone_export_filter_with(
            store, &canon, targets, !dep_cones,
        )
        .context("Cannot resolve the cache scope of the given targets")?;
        anyhow::ensure!(
            filter.allowed_actions.as_ref().is_some_and(|a| !a.is_empty()),
            "No reachable build actions for the given targets"
        );
        return Ok(filter);
    }
    let cfg = crate::module_builder::resolve_project_config(&canon)?;
    let targets = cfg.root_pkg.libs.iter().map(|l| &l.name)
        .chain(cfg.root_pkg.exes.iter().map(|e| &e.name));
    let mut actions = HashSet::new();
    let mut replay_digests = HashSet::new();
    for target in targets {
        let filter = match crate::module_builder::build_cone_export_filter_with(
            store, &canon, std::slice::from_ref(target), !dep_cones,
        ) {
            Ok(filter) => filter,
            // A target this build cannot have produced (e.g. a negative-control fixture library
            // the soundness gate refuses) narrows the scope; it never widens it.
            Err(e) if dep_cones => {
                eprintln!("[turbo-lean] warning: cache scope skips `{target}`: {e:#}");
                continue;
            }
            Err(e) => return Err(e.context(format!("Cannot resolve cache scope for {target}"))),
        };
        actions.extend(filter.allowed_actions.context("Unscoped target actions")?);
        replay_digests.extend(filter.allowed_replay_artifact_digests.unwrap_or_default());
    }
    anyhow::ensure!(!actions.is_empty(), "No reachable build actions for this checkout");
    Ok(pack::ExportInclusionFilter {
        allowed_actions: Some(actions),
        allowed_replay_modules: None,
        allowed_replay_artifact_digests: Some(replay_digests),
    })
}

/// Statuses that mean "this CAS will not serve us": fall back to GitHub Releases.
fn cas_refused(code: u16) -> bool {
    matches!(code, 401 | 403 | 404 | 405 | 501)
}

#[allow(clippy::too_many_arguments)]
fn cas_push(
    store: &TurboStore,
    allowed: &HashSet<String>,
    client: &CasClient,
    branch: &str,
    keep: usize,
    lean_dir: &Path,
    commit: &str,
    tree: &str,
    lean_toolchain: &str,
    lake_manifest_sha256: &str,
    dep_cones: &[crate::module_builder::DepConePublication],
) -> Result<CasAttempt<CasPushStats>> {
    let mut actions = collect_portable_actions(store)?;
    actions.retain(|a| allowed.contains(&a.action_key) && !cas_module_name(&a.outputs).is_empty());
    anyhow::ensure!(!actions.is_empty(), "No reachable portable module build actions");
    let mut sizes: BTreeMap<String, u64> = BTreeMap::new();
    for a in &actions {
        for o in &a.outputs {
            sizes.insert(o.blob_hash.clone(), o.size_bytes);
        }
    }
    // Dependency-cone files are bundled per cone key into zstd-compressed `TLCP` v1 pack shards
    // (~32 MiB raw each) so large dependency closures transfer in tens of blobs instead of 40k+.
    let pack_stage = TempStageDir::new("dep-cone-packs")?;
    let mut dep_files: HashMap<String, PathBuf> = HashMap::new();
    let mut by_cone_key: BTreeMap<&str, Vec<&crate::module_builder::DepConePublication>> =
        BTreeMap::new();
    let mut csimp_cands: HashMap<String, LocalBlobCandidates> = HashMap::new();
    for c in dep_cones {
        by_cone_key.entry(c.key.as_str()).or_default().push(c);
        if let Some(cs) = &c.csimp_posture {
            if !csimp_cands.contains_key(&cs.blob_hash) {
                csimp_cands.insert(cs.blob_hash.clone(), local_blob_candidates(store, &cs.blob_hash)?);
            }
        }
    }
    let cone_groups: Vec<(&str, Vec<&crate::module_builder::DepConePublication>)> =
        by_cone_key.into_iter().collect();
    let encoded_cones = run_parallel(&cone_groups, |(key, group)| {
        let shards = crate::module_builder::encode_dep_cone_pack_shards(
            key,
            group,
            crate::module_builder::DEP_CONE_PACK_TARGET_BYTES,
            |cs| read_local_blob(&csimp_cands[&cs.blob_hash], &cs.blob_hash, cs.size_bytes),
        )?;
        let mut staged = Vec::with_capacity(shards.len());
        for (idx, bytes) in shards.into_iter().enumerate() {
            let hash = blake3::hash(&bytes).to_hex().to_string();
            let path = pack_stage.path().join(format!("{key}_{idx}_{hash}"));
            fs::write(&path, &bytes)?;
            staged.push((idx, hash, bytes.len() as u64, path));
        }
        Ok(((*key).to_string(), staged))
    })?;
    for (_, shards) in &encoded_cones {
        for (_, hash, size, path) in shards {
            sizes.insert(hash.clone(), *size);
            dep_files.insert(hash.clone(), path.clone());
        }
    }
    let hashes: Vec<String> = sizes.keys().cloned().collect();

    // 1. Ask which blobs the CAS cannot serve for this repository yet.
    let mut missing: Vec<String> = Vec::new();
    for batch in hashes.chunks(CAS_MISSING_BATCH) {
        let body = serde_json::to_vec(&serde_json::json!({ "blobs": batch }))?;
        let reply = match client.send(
            "POST",
            &client.repo_path("missing-blobs"),
            true,
            Some("application/json"),
            Some(&body),
        ) {
            Ok(reply) => reply,
            Err(e) => return Ok(CasAttempt::Unavailable(format!("{e:#}"))),
        };
        match reply {
            CasReply::Ok(resp) => {
                let v: serde_json::Value =
                    serde_json::from_reader(resp.into_reader().take(MAX_INDEX_BYTES * 8))
                        .context("Invalid missing-blobs response")?;
                let list = v
                    .get("missing")
                    .and_then(|m| m.as_array())
                    .ok_or_else(|| anyhow::anyhow!("missing-blobs response lacks `missing`"))?;
                for h in list {
                    let h = h.as_str().unwrap_or_default().to_ascii_lowercase();
                    anyhow::ensure!(
                        sizes.contains_key(&h),
                        "missing-blobs returned unknown blob `{h}`"
                    );
                    missing.push(h);
                }
            }
            CasReply::Status(code, text) if cas_refused(code) => {
                return Ok(CasAttempt::Unavailable(format!(
                    "{} refused missing-blobs for `{}` (HTTP {code}: {})",
                    client.base,
                    client.repo,
                    text.trim()
                )));
            }
            CasReply::Status(code, text) => {
                anyhow::bail!(
                    "CAS missing-blobs for `{}` returned HTTP {code}: {}",
                    client.repo,
                    text.trim()
                );
            }
        }
    }

    // 2. Upload only those, zstd-compressed and keyed by their raw BLAKE3.
    let sources = missing
        .iter()
        .map(|h| {
            let candidates = match dep_files.get(h) {
                Some(p) => vec![(pack_stage.path().to_path_buf(), p.clone())],
                None => local_blob_candidates(store, h)?,
            };
            Ok((h.clone(), sizes[h], candidates))
        })
        .collect::<Result<Vec<_>>>()?;
    let uploaded = run_parallel(&sources, |(hash, size, candidates)| {
        let raw = read_local_blob(candidates, hash, *size)?;
        let frame = zstd::stream::encode_all(&raw[..], CAS_ZSTD_LEVEL)?;
        let path = format!("/v1/cas/blobs/{hash}?repo={}", client.repo);
        match client.send("PUT", &path, true, Some("application/zstd"), Some(&frame))? {
            CasReply::Ok(resp) => {
                let _ = std::io::copy(&mut resp.into_reader().take(64 * 1024), &mut std::io::sink());
                Ok(frame.len() as u64)
            }
            CasReply::Status(code, text) => {
                anyhow::bail!(
                    "CAS upload of blob {hash} returned HTTP {code}: {}",
                    text.trim()
                )
            }
        }
    })?;

    // 3. Publish the manifest (the server re-checks every blob and rolls `latest.json`).
    // Import edges from the project DAG, plus the dependency-package-expanding DAG that
    // `build_cone_export_filter` uses, so dependency modules in the manifest get edges too.
    let mut deps: HashMap<String, Vec<String>> = HashMap::new();
    if let Ok(canon) = lean_dir.canonicalize() {
        for expand in [false, true] {
            if let Some((_, dag)) = load_project_dag(&canon, expand) {
                for n in dag.nodes.values() {
                    let entry = deps.entry(n.module_name.clone()).or_default();
                    entry.extend(n.direct_dag_deps.iter().cloned());
                    entry.extend(n.external_olean_deps.iter().map(|(m, _)| m.clone()));
                    entry.sort();
                    entry.dedup();
                }
            }
        }
    }
    // `--cone` slicing is only sound if every published module's edges are known.
    let deps_complete = actions.iter().all(|a| {
        let module = cas_module_name(&a.outputs);
        module.is_empty() || deps.contains_key(&module)
    });
    let mut modules: Vec<CasModule> = actions
        .iter()
        .map(|a| {
            let module = cas_module_name(&a.outputs);
            CasModule {
                direct_deps: deps.get(&module).cloned().unwrap_or_default(),
                module,
                action_key: a.action_key.clone(),
                outputs: a
                    .outputs
                    .iter()
                    .map(|o| CasOutput {
                        blob_hash: o.blob_hash.clone(),
                        kind: o.kind.clone(),
                        size_bytes: o.size_bytes,
                        rel_path: o.rel_path.clone(),
                        zstd: true,
                    })
                    .collect(),
                action: CasActionMeta {
                    toolchain_githash: a.toolchain_githash.clone(),
                    kind: a.kind.clone(),
                    output_manifest_hash: a.output_manifest_hash.clone(),
                    fencing_token: a.fencing_token,
                    duration_ms: a.duration_ms,
                    peak_pss_bytes: a.peak_pss_bytes,
                    heartbeats: a.heartbeats,
                },
            }
        })
        .collect();
    // Dependency-cone pack shards: `action_key` binds `(cone_key, shard_idx)` and
    // `output_manifest_hash` carries `cone_key` so consumers match their own pinned packages.
    let dep_cone_modules = dep_cones.len();
    for (key, shards) in encoded_cones {
        for (idx, hash, size, _) in shards {
            modules.push(CasModule {
                module: crate::module_builder::dep_cone_pack_module_name(idx),
                action_key: crate::module_builder::dep_cone_pack_entry_key(&key, idx),
                direct_deps: Vec::new(),
                outputs: vec![CasOutput {
                    blob_hash: hash,
                    kind: "receipt".to_string(),
                    size_bytes: size,
                    rel_path: crate::module_builder::dep_cone_pack_rel_path(idx),
                    zstd: true,
                }],
                action: CasActionMeta {
                    toolchain_githash: lean_toolchain.to_string(),
                    kind: "module_unit".to_string(),
                    output_manifest_hash: key.clone(),
                    fencing_token: 0,
                    duration_ms: 0,
                    peak_pss_bytes: 0,
                    heartbeats: 0,
                },
            });
        }
    }
    let mut manifest = CasManifest {
        schema: CAS_MANIFEST_SCHEMA,
        repo: client.repo.clone(),
        commit: commit.to_string(),
        tree: tree.to_string(),
        tree12: tree[..12].to_string(),
        lean_toolchain: lean_toolchain.to_string(),
        lake_manifest_sha256: lake_manifest_sha256.to_string(),
        // Deterministic bytes: re-pushing an unchanged tree is an idempotent no-op on the server
        // (which then refreshes `latest.json`) instead of an immutability conflict.
        created_at_unix: 0,
        deps_complete,
        modules,
        ed25519_pubkey: None,
        ed25519_signature: None,
    };
    let signing_key_opt = std::env::var("TURBO_LEAN_PACK_SIGNING_KEY")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    if let Some(ref sk) = signing_key_opt {
        sign_cas_manifest_ed25519(&mut manifest, sk)?;
    }
    let body = serde_json::to_vec(&manifest)?;
    let path = client.repo_path(&format!(
        "manifests/{}.json?branch={}&keep={}",
        manifest.tree12,
        percent_encode_segment(branch),
        keep.clamp(1, 20)
    ));
    let already_published =
        match client.send("PUT", &path, true, Some("application/json"), Some(&body))? {
            CasReply::Ok(resp) => {
                let _ = std::io::copy(&mut resp.into_reader().take(64 * 1024), &mut std::io::sink());
                false
            }
            CasReply::Status(409, text) if text.contains("manifest_exists") => true,
            CasReply::Status(code, text) if cas_refused(code) => {
                return Ok(CasAttempt::Unavailable(format!(
                    "{} refused the manifest for `{}`@{branch} (HTTP {code}: {})",
                    client.base,
                    client.repo,
                    text.trim()
                )));
            }
            CasReply::Status(code, text) => {
                anyhow::bail!(
                    "CAS manifest publish for `{}` returned HTTP {code}: {}",
                    client.repo,
                    text.trim()
                )
            }
        };
    let mut authority_entries_published = None;
    if let Some(ref sk) = signing_key_opt {
        let cfg = crate::module_builder::resolve_project_config(lean_dir)
            .context("Cannot resolve Lean project config for remote authority export")?;
        let auth_bundle = crate::authority_pack::export_bundle(store, &cfg, "all", sk)?;
        let auth_bytes = serde_json::to_vec(&auth_bundle)?;
        anyhow::ensure!(
            auth_bytes.len() as u64 <= crate::authority_pack::MAX_BUNDLE_BYTES,
            "Authority bundle of {} bytes exceeds MAX_BUNDLE_BYTES",
            auth_bytes.len()
        );
        let auth_path = client.repo_path(&format!(
            "authority/{}.auth?branch={}",
            manifest.tree12,
            percent_encode_segment(branch)
        ));
        match client.send("PUT", &auth_path, true, Some("application/json"), Some(&auth_bytes))? {
            CasReply::Ok(resp) => {
                let _ = std::io::copy(&mut resp.into_reader().take(64 * 1024), &mut std::io::sink());
                authority_entries_published = Some(auth_bundle.entries.len());
            }
            CasReply::Status(409, _) => {
                authority_entries_published = Some(auth_bundle.entries.len());
            }
            CasReply::Status(404 | 405 | 501, text) => {
                eprintln!(
                    "[turbo-lean] warning: CAS server does not implement `/authority/{}.auth` (HTTP {}): {}",
                    manifest.tree12,
                    text.trim(),
                    client.base
                );
            }
            CasReply::Status(code, text) => {
                anyhow::bail!(
                    "CAS authority publish for `{}` returned HTTP {code}: {}",
                    client.repo,
                    text.trim()
                );
            }
        }
    }
    Ok(CasAttempt::Done(CasPushStats {
        branch: branch.to_string(),
        dep_cone_modules,
        modules: manifest.modules.len(),
        blobs: hashes.len(),
        uploaded_blobs: uploaded.len(),
        uploaded_bytes: uploaded.iter().sum(),
        already_published,
        deps_complete,
        authority_entries_published,
    }))
}

/// Download `hash` and verify that its zstd frame decodes to exactly `size` bytes whose BLAKE3
/// is `hash`, writing the raw bytes to `dest`.
fn cas_fetch_blob(client: &CasClient, hash: &str, size: u64, dest: &Path) -> Result<u64> {
    let resp = match client.get(&format!("/v1/cas/blobs/{hash}"))? {
        CasReply::Ok(resp) => resp,
        CasReply::Status(code, _) => anyhow::bail!("CAS blob {hash} unavailable (HTTP {code})"),
    };
    let mut counted = CountingReader {
        inner: resp.into_reader().take(MAX_CAS_BLOB_BYTES + 1),
        count: 0,
        transport_failed: false,
    };
    let res = (|| -> Result<()> {
        let mut decoder = zstd::stream::read::Decoder::new(&mut counted)
            .map_err(|e| CasIntegrityError(format!("CAS blob {hash} is not a zstd frame: {e}")))?;
        let mut limited = (&mut decoder).take(size + 1);
        let mut out = std::io::BufWriter::new(fs::File::create(dest)?);
        let mut hasher = blake3::Hasher::new();
        let mut buf = vec![0u8; 64 * 1024];
        let mut total = 0u64;
        loop {
            let n = limited.read(&mut buf).map_err(|e| {
                CasIntegrityError(format!("CAS blob {hash}: corrupt zstd stream: {e}"))
            })?;
            if n == 0 {
                break;
            }
            total += n as u64;
            hasher.update(&buf[..n]);
            out.write_all(&buf[..n])?;
        }
        out.flush()?;
        drop(limited);
        drop(decoder);
        // Drain to HTTP EOF so ureq recycles the persistent keep-alive TLS socket.
        let mut eof_sink = [0u8; 256];
        while counted.read(&mut eof_sink).unwrap_or(0) > 0 {}
        let actual = hasher.finalize().to_hex().to_string();
        if total != size || actual != hash {
            return Err(CasIntegrityError(format!(
                "BLAKE3 integrity mismatch for CAS blob {hash}: got {actual} ({total} bytes, expected {size})"
            ))
            .into());
        }
        Ok(())
    })();
    if res.is_err() {
        let _ = fs::remove_file(dest);
    }
    match res {
        Ok(()) => Ok(counted.count),
        // A broken connection is a transport failure (fall back), not tampering.
        Err(e) if counted.transport_failed => Err(anyhow::anyhow!(
            "CAS blob {hash}: download interrupted: {e:#}"
        )),
        Err(e) => Err(e),
    }
}

/// Counts bytes read and remembers whether the *transport* (not the decoder) failed, so a
/// dropped connection falls back instead of being reported as tampering.
struct CountingReader<R> {
    inner: R,
    count: u64,
    transport_failed: bool,
}

impl<R: Read> Read for CountingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        match self.inner.read(buf) {
            Ok(n) => {
                self.count += n as u64;
                Ok(n)
            }
            Err(e) => {
                self.transport_failed = true;
                Err(e)
            }
        }
    }
}

/// Materialize missing blobs from `TURBO_LEAN_RO_CAS_DIR` first (`O_RDONLY | O_NOFOLLOW` + BLAKE3),
/// then fetch remaining blobs via `POST /v1/cas/blobs/batch-stream` (`LCASB01\n`), seamlessly
/// falling back to per-blob `GET /v1/cas/blobs/{hash}` on `404`/`405` or omitted/large blobs.
/// Returns `(http_downloaded_blob_count, http_downloaded_wire_bytes, ro_cas_hit_count)`.
fn cas_materialize_or_fetch_blobs(
    client: &CasClient,
    items: &[(String, u64)],
    blob_dir: &Path,
) -> Result<(usize, u64, usize)> {
    if items.is_empty() {
        return Ok((0, 0, 0));
    }
    let ro_roots = crate::db::parse_ro_cas_dirs();
    let mut ro_hits = 0usize;
    let mut http_missing: Vec<(String, u64)> = Vec::with_capacity(items.len());
    for (hash, size) in items {
        let hit = crate::db::try_materialize_ro_cas_blob_to_path_in(
            &ro_roots,
            hash,
            Some(*size),
            &blob_dir.join(hash),
        )
        .map_err(|e| anyhow::Error::new(CasIntegrityError(format!("{e:#}"))))?;
        if hit {
            ro_hits += 1;
        } else {
            http_missing.push((hash.clone(), *size));
        }
    }
    if http_missing.is_empty() {
        return Ok((0, 0, ro_hits));
    }

    let mut batchable: Vec<(String, u64)> = Vec::new();
    let mut single_gets: Vec<(String, u64)> = Vec::new();
    for (h, sz) in http_missing {
        if sz <= u32::MAX as u64 {
            batchable.push((h, sz));
        } else {
            single_gets.push((h, sz));
        }
    }

    let mut total_wire_bytes = 0u64;
    let mut total_http_blobs = 0usize;

    if batchable.len() >= 2 {
        use std::sync::atomic::Ordering;
        let mut batch_unsupported = false;
        for chunk in batchable.chunks(CAS_BATCH_STREAM_MAX_HASHES) {
            if batch_unsupported {
                single_gets.extend(chunk.iter().cloned());
                continue;
            }
            let hashes: Vec<&str> = chunk.iter().map(|(h, _)| h.as_str()).collect();
            let req_body = serde_json::to_vec(&serde_json::json!({ "hashes": hashes }))?;
            let authed = client.auth_reads.load(Ordering::Relaxed);
            let mut reply = client.send(
                "POST",
                "/v1/cas/blobs/batch-stream",
                authed,
                Some("application/json"),
                Some(&req_body),
            )?;
            if !authed && client.can_authenticate() {
                if let CasReply::Status(401 | 403, _) = reply {
                    let retry = client.send(
                        "POST",
                        "/v1/cas/blobs/batch-stream",
                        true,
                        Some("application/json"),
                        Some(&req_body),
                    )?;
                    if matches!(retry, CasReply::Ok(_)) {
                        client.auth_reads.store(true, Ordering::Relaxed);
                    }
                    reply = retry;
                }
            }
            match reply {
                CasReply::Status(404 | 405 | 501, _) => {
                    batch_unsupported = true;
                    single_gets.extend(chunk.iter().cloned());
                }
                CasReply::Status(code, text) => {
                    anyhow::bail!(
                        "CAS batch-stream returned HTTP {code}: {}",
                        text.trim()
                    );
                }
                CasReply::Ok(resp) => {
                    let expected_map: HashMap<String, u64> = chunk.iter().cloned().collect();
                    let mut counted = CountingReader {
                        inner: resp.into_reader(),
                        count: 0,
                        transport_failed: false,
                    };
                    match decode_cas_batch_stream_zstd(&mut counted, &expected_map, blob_dir) {
                        Ok(received) => {
                            total_wire_bytes += counted.count;
                            total_http_blobs += received.len();
                            for (h, sz) in chunk {
                                if !received.contains(h) {
                                    single_gets.push((h.clone(), *sz));
                                }
                            }
                        }
                        Err(e) if counted.transport_failed => {
                            return Err(anyhow::anyhow!(
                                "CAS batch-stream download interrupted: {e:#}"
                            ));
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
        }
    } else {
        single_gets.extend(batchable);
    }

    if !single_gets.is_empty() {
        let fetched = run_parallel(&single_gets, |(hash, size)| {
            cas_fetch_blob(client, hash, *size, &blob_dir.join(hash))
        })?;
        total_http_blobs += fetched.len();
        total_wire_bytes += fetched.iter().sum::<u64>();
    }
    Ok((total_http_blobs, total_wire_bytes, ro_hits))
}

#[allow(clippy::too_many_arguments)]
fn cas_pull(
    store: &mut TurboStore,
    client: &CasClient,
    branch: &str,
    lean_dir: &Path,
    ancestors: &[(String, String)],
    trust_domain: &str,
    cone: &[PathBuf],
    stage: &Path,
    allow_newest: bool,
    dep_cones: Option<crate::module_builder::DepConeSource>,
) -> Result<CasAttempt<CachePullReport>> {
    let t0 = Instant::now();
    let local_toolchain = crate::lake_build::detect_toolchain(lean_dir);
    let latest_path = client.repo_path(&format!(
        "refs/{}/latest.json",
        percent_encode_segment(branch)
    ));
    let latest_bytes = match client.get_small(&latest_path, MAX_INDEX_BYTES) {
        Ok(Ok(b)) => b,
        Ok(Err((code, _))) => {
            return Ok(CasAttempt::Unavailable(format!(
                "{} has no `{branch}` index for `{}` (HTTP {code})",
                client.base, client.repo
            )))
        }
        Err(e) => return Ok(CasAttempt::Unavailable(format!("{e}"))),
    };
    // An index we cannot use is "unavailable" (fall back), not an integrity failure: nothing
    // from it has been trusted yet.
    let index: CasLatestIndex = match serde_json::from_slice(&latest_bytes) {
        Ok(index) => index,
        Err(e) => {
            return Ok(CasAttempt::Unavailable(format!(
                "malformed CAS latest.json: {e}"
            )))
        }
    };
    if index.schema != CAS_MANIFEST_SCHEMA
        || !index.repo.eq_ignore_ascii_case(&client.repo)
        || index.branch != branch
    {
        return Ok(CasAttempt::Unavailable(format!(
            "CAS latest.json is for `{}@{}` (schema {}), expected `{}@{branch}`",
            index.repo, index.branch, index.schema, client.repo
        )));
    }
    let Some((idx, ancestor)) = nearest_entry(
        &index.entries,
        |e| &e.tree,
        |e| &e.lean_toolchain,
        &local_toolchain,
        ancestors,
    ) else {
        return Ok(CasAttempt::Unavailable(format!(
            "no CAS manifest on `{branch}` matches lean_toolchain `{local_toolchain}`"
        )));
    };
    if ancestor.is_none() && !allow_newest {
        return Ok(CasAttempt::Unavailable(CAS_NO_ANCESTOR.to_string()));
    }
    let entry = &index.entries[idx];
    let tree12 = entry.tree12.to_ascii_lowercase();
    anyhow::ensure!(
        tree12.len() >= 12
            && tree12.bytes().all(|b| b.is_ascii_hexdigit())
            && entry.tree.to_ascii_lowercase().starts_with(&tree12),
        "Invalid tree12 `{}` in CAS latest.json",
        entry.tree12
    );

    // Manifest, bound to latest.json by BLAKE3.
    let manifest_bytes = match client.get_small(
        &client.repo_path(&format!(
            "manifests/{tree12}.json?branch={}",
            percent_encode_segment(branch)
        )),
        MAX_CAS_MANIFEST_BYTES,
    ) {
        Ok(Ok(b)) => b,
        Ok(Err((code, _))) => {
            return Ok(CasAttempt::Unavailable(format!(
                "CAS manifest {tree12} unavailable (HTTP {code})"
            )))
        }
        Err(e) => return Ok(CasAttempt::Unavailable(format!("{e:#}"))),
    };
    let actual = blake3::hash(&manifest_bytes).to_hex().to_string();
    anyhow::ensure!(
        actual.eq_ignore_ascii_case(&entry.manifest_blake3),
        "BLAKE3 integrity mismatch for CAS manifest {tree12}: latest.json pins {}, got {actual}",
        entry.manifest_blake3
    );
    let manifest: CasManifest =
        serde_json::from_slice(&manifest_bytes).context("Malformed CAS manifest")?;
    anyhow::ensure!(
        manifest.schema == CAS_MANIFEST_SCHEMA
            && manifest.repo.eq_ignore_ascii_case(&client.repo)
            && manifest.tree.eq_ignore_ascii_case(&entry.tree)
            && manifest.lean_toolchain.trim() == local_toolchain.trim(),
        "CAS manifest {tree12} does not match latest.json / local toolchain"
    );

    // Optional `--cone` slice (only sound when the manifest's `direct_deps` are complete).
    // Dependency-cone entries are never imported as module actions: they are installed below,
    // and only for this project's own cone keys.
    let is_cone_entry = |m: &CasModule| {
        let key = m.action.output_manifest_hash.to_ascii_lowercase();
        m.action.kind == "module_unit"
            && (crate::module_builder::is_dep_cone_entry(&m.action_key, &key, &m.module)
                || crate::module_builder::parse_dep_cone_pack_entry(&m.action_key, &key, &m.module)
                    .is_some())
    };
    let selected: Vec<&CasModule> = if cone.is_empty() {
        manifest.modules.iter().collect()
    } else if !manifest.deps_complete {
        eprintln!(
            "[turbo-lean] warning: CAS manifest {tree12} has incomplete import edges; pulling every module instead of the `--cone`"
        );
        manifest.modules.iter().collect()
    } else {
        let canon = lean_dir
            .canonicalize()
            .unwrap_or_else(|_| lean_dir.to_path_buf());
        let roots = cas_cone_roots(cone, &canon, &manifest.modules)?;
        let closure = cas_cone_closure(&manifest.modules, &roots);
        manifest
            .modules
            .iter()
            .filter(|m| closure.contains(&m.module))
            .collect()
    };
    let selected: Vec<&CasModule> = selected.into_iter().filter(|m| !is_cone_entry(m)).collect();
    anyhow::ensure!(
        !selected.is_empty(),
        "CAS manifest {tree12} selects no modules"
    );

    let mut needed: BTreeMap<String, (u64, String)> = BTreeMap::new();
    let mut actions = Vec::with_capacity(selected.len());
    for m in &selected {
        anyhow::ensure!(
            !m.outputs.is_empty()
                && m.outputs.len() <= 64
                && m.action_key.len() == 64
                && m.action_key.bytes().all(|b| b.is_ascii_hexdigit())
                && m.outputs.iter().all(cas_output_is_valid),
            "CAS manifest {tree12}: invalid outputs for `{}`",
            m.module
        );
        for o in &m.outputs {
            needed.insert(
                o.blob_hash.to_ascii_lowercase(),
                (o.size_bytes, o.kind.clone()),
            );
        }
        actions.push(crate::db::ActionRecord {
            action_key: m.action_key.clone(),
            toolchain_githash: m.action.toolchain_githash.clone(),
            kind: m.action.kind.clone(),
            status: "completed".into(),
            fencing_token: m.action.fencing_token,
            output_manifest_hash: m.action.output_manifest_hash.clone(),
            duration_ms: m.action.duration_ms,
            peak_pss_bytes: m.action.peak_pss_bytes,
            heartbeats: m.action.heartbeats,
            trust_domain: "trusted".into(),
            outputs: m
                .outputs
                .iter()
                .map(|o| BlobEntry {
                    blob_hash: o.blob_hash.to_ascii_lowercase(),
                    kind: o.kind.clone(),
                    size_bytes: o.size_bytes,
                    rel_path: o.rel_path.clone(),
                })
                .collect(),
        });
    }
    let is_untrusted = trust_domain == "untrusted";
    let trusted_pubkey_opt = std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    if !is_untrusted {
        if let Some(ref pk) = trusted_pubkey_opt {
            if manifest.ed25519_pubkey.is_some() || manifest.ed25519_signature.is_some() {
                verify_cas_manifest_ed25519(&manifest, pk)?;
            }
        }
    }
    let preverified_authority_bundle = if !is_untrusted {
        if let Some(ref pk) = trusted_pubkey_opt {
            let auth_path = client.repo_path(&format!(
                "authority/{tree12}.auth?branch={}",
                percent_encode_segment(branch)
            ));
            match client.get_small(&auth_path, crate::authority_pack::MAX_BUNDLE_BYTES) {
                Ok(Err((404, _))) => None,
                Ok(Err((code, text))) => {
                    return Err(CasIntegrityError(format!(
                        "CAS authority bundle `{tree12}.auth` failed (HTTP {code}): {}",
                        text.trim()
                    ))
                    .into());
                }
                Err(e) => {
                    return Err(CasIntegrityError(format!(
                        "CAS authority bundle `{tree12}.auth` fetch failed: {e:#}"
                    ))
                    .into());
                }
                Ok(Ok(raw_auth)) => {
                    let json_bytes = if raw_auth.starts_with(&[0x28, 0xb5, 0x2f, 0xfd]) {
                        let mut dec = zstd::stream::read::Decoder::new(&raw_auth[..])
                            .map_err(|e| CasIntegrityError(format!("Invalid zstd authority bundle: {e}")))?;
                        let mut out = Vec::new();
                        (&mut dec)
                            .take(crate::authority_pack::MAX_BUNDLE_BYTES + 1)
                            .read_to_end(&mut out)
                            .map_err(|e| CasIntegrityError(format!("Corrupt zstd authority bundle: {e}")))?;
                        if out.len() as u64 > crate::authority_pack::MAX_BUNDLE_BYTES {
                            return Err(CasIntegrityError(
                                "Decompressed authority bundle exceeds MAX_BUNDLE_BYTES".to_string(),
                            )
                            .into());
                        }
                        out
                    } else {
                        raw_auth
                    };
                    let bundle: crate::authority_pack::AuthorityBundle =
                        serde_json::from_slice(&json_bytes).map_err(|e| {
                            CasIntegrityError(format!("Malformed CAS authority bundle `{tree12}.auth`: {e}"))
                        })?;
                    crate::authority_pack::verify_bundle(&bundle, pk)
                        .map_err(|e| CasIntegrityError(format!("{e:#}")))?;
                    Some(bundle)
                }
            }
        } else {
            None
        }
    } else {
        None
    };

    let to_fetch: Vec<(String, u64, String)> = needed
        .iter()
        .filter(|(h, (size, _))| {
            !matches!(
                crate::db::probe_blob_digest(&store.blob_path(h), h, *size),
                crate::db::BlobDisk::Intact
            )
        })
        .map(|(h, (size, kind))| (h.clone(), *size, kind.clone()))
        .collect();
    let blob_dir = stage.join("blobs");
    fs::create_dir_all(&blob_dir)?;
    let fetch_pairs: Vec<(String, u64)> =
        to_fetch.iter().map(|(h, s, _)| (h.clone(), *s)).collect();
    let (http_downloaded_blobs, wire_fetched_bytes, ro_cas_hits) =
        match cas_materialize_or_fetch_blobs(client, &fetch_pairs, &blob_dir) {
            Ok(stats) => stats,
            // Bytes that do not match their BLAKE3 or O_NOFOLLOW fail closed.
            Err(e) if e.downcast_ref::<CasIntegrityError>().is_some() => return Err(e),
            Err(e) => return Ok(CasAttempt::Unavailable(format!("{e:#}"))),
        };

    // Assemble a TLPK v2 pack of the fetched blobs and import it into the verified CAS domain.
    let pack_path = stage.join(format!("cas-{tree12}.tlpack"));
    {
        let header = pack::PackManifest {
            format_version: 2,
            host_arch: std::env::consts::ARCH.to_string(),
            created_at: crate::db::now_unix(),
            actions,
            blobs: to_fetch
                .iter()
                .map(|(hash, size, kind)| pack::PackedBlob {
                    blob_hash: hash.clone(),
                    kind: kind.clone(),
                    size_bytes: *size,
                    portable: true,
                    data_hex_or_base64: Vec::new(),
                })
                .collect(),
            ed25519_pubkey: None,
            ed25519_signature: None,
            replayed_oleans: Vec::new(),
            base_attestation: None,
        };
        let header = serde_json::to_vec(&header)?;
        let mut out = std::io::BufWriter::new(fs::File::create(&pack_path)?);
        out.write_all(b"TLPK\x00\x00\x00\x02")?;
        out.write_all(&(header.len() as u64).to_le_bytes())?;
        out.write_all(&header)?;
        for (hash, _, _) in &to_fetch {
            std::io::copy(&mut fs::File::open(blob_dir.join(hash))?, &mut out)?;
        }
        out.flush()?;
    }
    let verified_dom = if is_untrusted { "untrusted" } else { "trusted" };
    let (imported_actions, imported_blobs) =
        pack::import_cas_manifest_pack_for_domain(store, &pack_path, verified_dom)
            .with_context(|| format!("Failed to import CAS manifest {tree12}"))?;
    // Install dependency cones before hydrating, so the hydrated DAG already uses them.
    let dep_cone_report = if let Some(source) = dep_cones {
        match cas_pull_dep_cones(store, client, lean_dir, is_untrusted, source, &manifest, stage) {
            Ok(rep) => rep,
            Err(e) if e.downcast_ref::<CasIntegrityError>().is_some() => return Err(e),
            Err(e) => {
                eprintln!("[turbo-lean] warning: dependency cones not installed: {e:#}");
                None
            }
        }
    } else {
        None
    };
    let hydrate = if is_untrusted {
        HydrateCasSummary::default()
    } else {
        hydrate_lake_build_from_cas(store, lean_dir, trust_domain)
    };
    let authority_entries_imported = match (preverified_authority_bundle, trusted_pubkey_opt.as_deref()) {
        (Some(bundle), Some(pk)) if !is_untrusted => {
            let cfg = crate::module_builder::resolve_project_config(lean_dir)
                .context("Cannot resolve Lean project config for remote authority import")?;
            let rep = crate::authority_pack::import_bundle(store, &cfg, &bundle, pk)
                .map_err(|e| CasIntegrityError(format!("{e:#}")))?;
            Some(rep.verified_inserted + rep.audit_verified_inserted)
        }
        _ => None,
    };
    let (selection, ancestor_distance, matched_commit) = match ancestor {
        Some((d, c)) => ("ancestor", Some(d), Some(c)),
        None => ("newest_toolchain_fallback", None, None),
    };
    Ok(CasAttempt::Done(CachePullReport {
        status: "pulled".to_string(),
        repo: client.repo.clone(),
        tag: format!("cas:{branch}"),
        source: "cas".to_string(),
        selection: selection.to_string(),
        ancestor_distance,
        matched_commit,
        tree: manifest.tree.to_ascii_lowercase(),
        tree12: tree12.clone(),
        commit: entry.commit.to_ascii_lowercase(),
        lean_toolchain: manifest.lean_toolchain.clone(),
        pack_asset: format!("manifests/{tree12}.json"),
        pack_sha256: String::new(),
        pack_size_bytes: wire_fetched_bytes,
        imported_actions,
        imported_blobs,
        modules_materialized: hydrate.modules_materialized,
        lake_traces_written: hydrate.lake_traces_written,
        verified_manifest_entries: hydrate.verified_manifest_entries,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        cas: Some(CasPullStats {
            url: client.base.clone(),
            branch: branch.to_string(),
            manifest_blake3: actual,
            manifest_modules: manifest.modules.len(),
            selected_modules: selected.len(),
            cone_targets: cone
                .iter()
                .map(|p| p.to_string_lossy().to_string())
                .collect(),
            needed_blobs: needed.len(),
            downloaded_blobs: http_downloaded_blobs,
            reused_local_blobs: (needed.len() - to_fetch.len()) + ro_cas_hits,
            authority_entries_imported,
        }),
        dep_cones: dep_cone_report,
    }))
}

/// The output carrying a dependency-cone module's authority environment digest (64 hex).
const DEP_CONE_ENV_REL_PATH: &str = "thm:dep_cone_env";

/// Whether a pull may install dependency cones. They are trusted without re-verification, so an
/// untrusted pull takes them only from a source the pull request cannot choose: `[cache]` read
/// at a pinned `--base` revision, or `--repo` plus an operator-chosen endpoint (`--url` /
/// `LEANCI_CACHE_PROXY_URL`) and branch, with `--dep-cones` on the command line.
fn dep_cone_pull_allowed(
    cas: &CasOptions,
    cache_cfg: &CacheConfig,
    config_rev: Option<&str>,
    explicit_repo: bool,
    endpoint_source: CasUrlSource,
    is_untrusted: bool,
) -> Option<crate::module_builder::DepConeSource> {
    use crate::module_builder::DepConeSource;
    if !(cas.dep_cones || cache_cfg.dep_cones) {
        return None;
    }
    if std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
        .ok()
        .is_some_and(|s| !s.trim().is_empty())
    {
        eprintln!(
            "[turbo-lean] warning: dependency cones are unsigned and `TURBO_LEAN_PACK_TRUSTED_PUBKEY` requires signed trusted imports; skipping them"
        );
        return None;
    }
    let operator_endpoint = matches!(endpoint_source, CasUrlSource::Explicit | CasUrlSource::Env);
    let operator_branch = cas.branch.is_some() || cache_cfg.branch.is_none();
    let pinned = config_rev.is_some()
        || (cas.dep_cones && explicit_repo && operator_endpoint && operator_branch);
    match (pinned, is_untrusted) {
        (true, _) => Some(DepConeSource::Pinned),
        (false, false) => Some(DepConeSource::Local),
        (false, true) => {
            eprintln!(
                "[turbo-lean] warning: an untrusted pull installs dependency cones only with `--base <trusted rev>`, or with `--dep-cones --repo --url` (and `--branch` when the working tree sets one); skipping them"
            );
            None
        }
    }
}

/// Install the manifest's dependency cones for this project's pinned packages: entries whose
/// `output_manifest_hash` is one of the project's cone keys and whose `action_key` is the entry
/// key of their module under it. Files already present locally with the right BLAKE3 are reused;
/// the rest are downloaded and BLAKE3-checked.
fn cas_pull_dep_cones(
    store: &mut TurboStore,
    client: &CasClient,
    lean_dir: &Path,
    is_untrusted: bool,
    source: crate::module_builder::DepConeSource,
    manifest: &CasManifest,
    stage: &Path,
) -> Result<Option<crate::module_builder::DepConeInstallReport>> {
    use crate::module_builder::{DepConeFile, DepConeInstallModule, DEP_CONE_SUFFIXES};
    if crate::module_builder::dep_cone_dir().is_none() {
        return Ok(None);
    }
    let canon = lean_dir.canonicalize()?;
    let cfg = crate::module_builder::resolve_project_config_with_trust(&canon, is_untrusted)?;
    let keys: HashMap<String, (PathBuf, crate::module_builder::DepConeKey)> =
        crate::module_builder::dep_cone_keys(&cfg)
            .into_iter()
            .map(|(root, k)| (k.key.clone(), (root, k)))
            .collect();
    if keys.is_empty() {
        return Ok(None);
    }
    struct Planned {
        key: String,
        module: String,
        files: BTreeMap<String, (DepConeFile, Option<PathBuf>)>,
        csimp: Option<(String, u64)>,
        env: Option<(String, u64)>,
    }
    let mut planned_packs: Vec<(String, usize, String, u64)> = Vec::new();
    let mut seen_pack_shards: HashSet<(String, usize)> = HashSet::new();
    let mut packed_keys: HashSet<String> = HashSet::new();
    let mut to_fetch: BTreeMap<String, u64> = BTreeMap::new();
    for m in &manifest.modules {
        let key = m.action.output_manifest_hash.to_ascii_lowercase();
        if m.action.kind != "module_unit" || !keys.contains_key(&key) {
            continue;
        }
        let Some(idx) =
            crate::module_builder::parse_dep_cone_pack_entry(&m.action_key, &key, &m.module)
        else {
            continue;
        };
        if m.outputs.len() != 1
            || !cas_output_is_valid(&m.outputs[0])
            || m.outputs[0].kind != "receipt"
            || m.outputs[0].rel_path != crate::module_builder::dep_cone_pack_rel_path(idx)
            || !seen_pack_shards.insert((key.clone(), idx))
        {
            return Err(CasIntegrityError(format!(
                "Dependency cone pack entry `{}` is invalid or duplicated",
                m.module
            ))
            .into());
        }
        let hash = m.outputs[0].blob_hash.to_ascii_lowercase();
        let size = m.outputs[0].size_bytes;
        to_fetch.insert(hash.clone(), size);
        packed_keys.insert(key.clone());
        planned_packs.push((key, idx, hash, size));
    }
    let mut planned: Vec<Planned> = Vec::new();
    for m in &manifest.modules {
        let key = m.action.output_manifest_hash.to_ascii_lowercase();
        if m.action.kind != "module_unit"
            || packed_keys.contains(&key)
            || !crate::module_builder::is_dep_cone_entry(&m.action_key, &key, &m.module)
        {
            continue;
        }
        let Some((pkg_root, k)) = keys.get(&key) else {
            continue;
        };
        let rel = crate::module_builder::module_name_to_rel_slash(&m.module);
        let prefix = format!("lib/lean/{rel}.");
        let mut files = BTreeMap::new();
        let mut csimp = None;
        let mut env = None;
        for o in &m.outputs {
            let hash = o.blob_hash.to_ascii_lowercase();
            if !cas_output_is_valid(o) {
                return Err(CasIntegrityError(format!(
                    "Dependency cone entry `{}` has an invalid output",
                    m.module
                ))
                .into());
            }
            if o.rel_path == "thm:csimp_posture" && o.kind == "csimp_posture" && csimp.is_none() {
                csimp = Some((hash, o.size_bytes));
                continue;
            }
            if o.rel_path == DEP_CONE_ENV_REL_PATH && o.kind == "receipt" && env.is_none() {
                env = Some((hash, o.size_bytes));
                continue;
            }
            let suffix = o
                .rel_path
                .strip_prefix(&prefix)
                .filter(|s| DEP_CONE_SUFFIXES.contains(s))
                .filter(|s| crate::module_builder::dep_cone_file_kind(s) == o.kind);
            let Some(suffix) = suffix else {
                return Err(CasIntegrityError(format!(
                    "Dependency cone entry `{}` has an unexpected output `{}`",
                    m.module, o.rel_path
                ))
                .into());
            };
            let f = DepConeFile {
                blake3: hash,
                size: o.size_bytes,
            };
            let local = crate::module_builder::local_dep_cone_file(
                &cfg, k, pkg_root, &m.module, suffix, &f,
            );
            if local.is_none() {
                to_fetch.insert(f.blake3.clone(), f.size);
            }
            if files.insert(suffix.to_string(), (f, local)).is_some() {
                return Err(CasIntegrityError(format!(
                    "Dependency cone entry `{}` repeats `{suffix}`",
                    m.module
                ))
                .into());
            }
        }
        if !files.contains_key("olean") {
            return Err(CasIntegrityError(format!(
                "Dependency cone entry `{}` has no `.olean`",
                m.module
            ))
            .into());
        }
        for (h, size) in csimp.iter().chain(env.iter()) {
            to_fetch.insert(h.clone(), *size);
        }
        planned.push(Planned {
            key,
            module: m.module.clone(),
            files,
            csimp,
            env,
        });
    }
    if planned_packs.is_empty() && planned.is_empty() {
        return Ok(None);
    }
    let blob_dir = stage.join("dep-cone-blobs");
    fs::create_dir_all(&blob_dir)?;
    let fetch: Vec<(String, u64)> = to_fetch.into_iter().collect();
    cas_materialize_or_fetch_blobs(client, &fetch, &blob_dir)?;
    let mut cones: BTreeMap<String, Vec<DepConeInstallModule>> = BTreeMap::new();
    if !planned_packs.is_empty() {
        planned_packs.sort_by(|a, b| (a.0.as_str(), a.1).cmp(&(b.0.as_str(), b.1)));
        let pack_stage = stage.join("dep-cone-pack-files");
        fs::create_dir_all(&pack_stage)?;
        let decoded = run_parallel(&planned_packs, |(key, idx, hash, _)| {
            let raw = fs::read(blob_dir.join(hash))?;
            let mods =
                crate::module_builder::decode_dep_cone_pack_shard(key, &raw, &pack_stage, *idx)
                    .map_err(|e| anyhow::Error::new(CasIntegrityError(format!("{e:#}"))))?;
            Ok((key.clone(), mods))
        })?;
        let mut seen_mods: HashSet<(String, String)> = HashSet::new();
        for (key, mods) in decoded {
            for m in mods {
                if !seen_mods.insert((key.clone(), m.module.clone())) {
                    return Err(CasIntegrityError(format!(
                        "Duplicate module `{}` across dependency cone pack shards",
                        m.module
                    ))
                    .into());
                }
                cones.entry(key.clone()).or_default().push(m);
            }
        }
    }
    for p in planned {
        let files = p
            .files
            .into_iter()
            .map(|(suffix, (f, local))| {
                let src = local.unwrap_or_else(|| blob_dir.join(&f.blake3));
                (suffix, (f, src))
            })
            .collect();
        let csimp_posture = match &p.csimp {
            Some((h, _)) => Some(fs::read(blob_dir.join(h))?),
            None => None,
        };
        let env_digest = match &p.env {
            Some((h, _)) => {
                let raw = fs::read(blob_dir.join(h))?;
                std::str::from_utf8(&raw)
                    .ok()
                    .filter(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
                    .map(str::to_ascii_lowercase)
            }
            None => None,
        };
        cones.entry(p.key).or_default().push(DepConeInstallModule {
            module: p.module,
            files,
            csimp_posture,
            env_digest,
        });
    }
    let domains: &[&str] = if is_untrusted {
        &["untrusted", "untrusted:ci", "untrusted:pr"]
    } else {
        &["trusted"]
    };
    Ok(Some(crate::module_builder::install_dep_cones(
        store, &cfg, source, cones, domains,
    )?))
}
// --------------------------------------------------------------------------- `[cache] auto_pull`

fn is_lake_build_cold(lean_dir: &Path) -> bool {
    let lib_dir = lean_dir.join(".lake").join("build").join("lib").join("lean");
    if !lib_dir.is_dir() {
        return true;
    }
    for entry in walkdir::WalkDir::new(&lib_dir).into_iter().flatten() {
        if entry.file_type().is_file()
            && entry
                .path()
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e == "olean")
        {
            return false;
        }
    }
    true
}

/// Best-effort `[cache] auto_pull = true` on cold `.lake/build` directories.
/// Never writes to stdout (preserves `--json` contracts) and never trusts working-tree
/// `[cache]` overrides when `config_rev` is pinned (`pr-verify` / `ci-verify --base`).
pub fn maybe_auto_pull_on_cold_build(
    store: &mut TurboStore,
    project_dir: &Path,
    config_rev: Option<&str>,
    require_pinned_rev: bool,
    is_untrusted: bool,
) {
    if std::env::var("TURBO_LEAN_NO_AUTO_PULL")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
    {
        return;
    }
    if require_pinned_rev && config_rev.is_none() {
        return;
    }
    let lean_dir = resolve_lean_project_dir(project_dir);
    if !is_lake_build_cold(&lean_dir) {
        return;
    }
    let Ok(cfg) = read_cache_config(project_dir, config_rev) else {
        return;
    };
    if !cfg.auto_pull {
        return;
    }
    let has_env_pubkey = std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
        .ok()
        .is_some_and(|s| !s.trim().is_empty());
    let pinned_repo_trusted = if config_rev.is_some() && !is_untrusted && !has_env_pubkey {
        cfg.repo.is_some()
            || git_stdout_trimmed_with_policy(
                project_dir,
                &["remote", "get-url", "upstream"],
                true,
            )
            .is_ok()
    } else {
        true
    };
    let trust_domain = if is_untrusted || !pinned_repo_trusted {
        "untrusted"
    } else {
        "trusted"
    };
    match run_cache_pull(
        store,
        None,
        cfg.tag.as_deref(),
        "HEAD",
        project_dir,
        config_rev,
        false,
        trust_domain,
        &CasOptions::default(),
    ) {
        Ok(rep) => {
            eprintln!(
                "[turbo-lean] auto_pull: imported {} ({} actions, {} modules hydrated) from {}@{} via {} in {} ms",
                rep.pack_asset,
                rep.imported_actions,
                rep.modules_materialized,
                rep.repo,
                rep.tag,
                rep.source,
                rep.elapsed_ms
            );
        }
        Err(e) => {
            eprintln!("[turbo-lean] auto_pull skipped: {e}");
        }
    }
}

// --------------------------------------------------------------------------- Stage-4 Signed Receipt CAS HTTP Client (`/v1/cas/receipts/{key}`)

/// Lookup and cryptographically verify a Stage-4 signed receipt at `GET /v1/cas/receipts/{key}`
/// against `trusted_pubkey_opt` (`TURBO_LEAN_PACK_TRUSTED_PUBKEY` fallback).
/// Returns `Ok(None)` strictly on HTTP `404`; fails closed (`Err`) on any signature, key, or schema tamper.
pub fn lookup_stage4_receipt_cas(
    cas_url: &str,
    key: &str,
    trusted_pubkey_opt: Option<&str>,
    auth_token: Option<&str>,
) -> Result<Option<crate::receipt::Stage4SignedCasReceipt>> {
    let base = validate_cas_url(cas_url)?;
    let key_norm = key.trim().to_ascii_lowercase();
    anyhow::ensure!(
        crate::db::canonical_digest(&key_norm),
        "Invalid Stage-4 receipt CAS key `{key}`"
    );
    let endpoint = CasEndpoint::new(base, CasUrlSource::Explicit);
    let client = CasClient::new(&endpoint, "stage4/receipts");
    if let Some(tok) = auth_token.filter(|t| !t.trim().is_empty()) {
        let _ = client.token.set(Some(tok.trim().to_string()));
    }
    let path = format!("/v1/cas/receipts/{key_norm}");
    match client.get_small(&path, MAX_INDEX_BYTES)? {
        Err((404, _)) => Ok(None),
        Err((code, text)) => anyhow::bail!(
            "Stage-4 receipt CAS GET `{path}` failed (HTTP {code}): {}",
            text.trim()
        ),
        Ok(bytes) => {
            let receipt: crate::receipt::Stage4SignedCasReceipt =
                serde_json::from_slice(&bytes).context("Malformed Stage-4 receipt CAS JSON")?;
            crate::receipt::verify_stage4_cas_receipt(&receipt, &key_norm, trusted_pubkey_opt)?;
            Ok(Some(receipt))
        }
    }
}

/// Publish a Stage-4 Ed25519-signed receipt to `PUT /v1/cas/receipts/{key}`, verifying its
/// self-signature and key binding before transmission.
pub fn publish_stage4_receipt_cas(
    cas_url: &str,
    key: &str,
    receipt: &crate::receipt::Stage4SignedCasReceipt,
    auth_token: Option<&str>,
) -> Result<()> {
    let base = validate_cas_url(cas_url)?;
    let key_norm = key.trim().to_ascii_lowercase();
    anyhow::ensure!(
        crate::db::canonical_digest(&key_norm),
        "Invalid Stage-4 receipt CAS key `{key}`"
    );
    crate::receipt::verify_stage4_cas_receipt(
        receipt,
        &key_norm,
        Some(receipt.signer_pubkey_hex.as_str()),
    )?;
    let endpoint = CasEndpoint::new(base, CasUrlSource::Explicit);
    let client = CasClient::new(&endpoint, "stage4/receipts");
    if let Some(tok) = auth_token.filter(|t| !t.trim().is_empty()) {
        let _ = client.token.set(Some(tok.trim().to_string()));
    }
    let body = serde_json::to_vec(receipt)?;
    let path = format!("/v1/cas/receipts/{key_norm}");
    match client.send("PUT", &path, true, Some("application/json"), Some(&body))? {
        CasReply::Ok(resp) => {
            let _ = std::io::copy(&mut resp.into_reader().take(64 * 1024), &mut std::io::sink());
            Ok(())
        }
        CasReply::Status(code, text) => anyhow::bail!(
            "Stage-4 receipt CAS PUT `{path}` failed (HTTP {code}): {}",
            text.trim()
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_glob_matches_protected_path_examples() {
        let pats = [
            "TRUSTED.md",
            "**/Spec/**",
            "**/Spec.lean",
            "turbo-lean.toml",
            ".github/**",
        ];
        let matched = |p: &str| pats.iter().any(|pat| path_glob_match(pat, p));

        assert!(matched("TRUSTED.md"));
        assert!(!matched("docs/TRUSTED.md"));
        assert!(!matched("UNTRUSTED.md"));

        assert!(matched("Spec/Core.lean"));
        assert!(matched("lean/Foo/Spec/Bar/Baz.lean"));
        assert!(!matched("lean/Foo/MySpec/Bar.lean"));

        assert!(matched("Spec.lean"));
        assert!(matched("lean/TurboLean/Spec.lean"));
        assert!(!matched("lean/TurboLean/MySpec.lean"));

        assert!(matched("turbo-lean.toml"));
        assert!(!matched("sub/turbo-lean.toml"));

        assert!(matched(".github/workflows/ci.yml"));
        assert!(matched(".github/CODEOWNERS"));
        assert!(!matched("sub/.github/workflows/ci.yml"));
        assert!(!matched(".github_extra/ci.yml"));

        assert!(!matched("lean/TurboLean/Proofs/Impl.lean"));
        assert!(!matched("src/main.rs"));
    }

    #[test]
    fn parse_github_remote_urls() {
        assert_eq!(
            parse_github_owner_repo_from_remote_url("https://github.com/Th0rgal/turbo-lean.git"),
            Some("Th0rgal/turbo-lean".to_string())
        );
        assert_eq!(
            parse_github_owner_repo_from_remote_url("https://github.com/Th0rgal/turbo-lean"),
            Some("Th0rgal/turbo-lean".to_string())
        );
        assert_eq!(
            parse_github_owner_repo_from_remote_url("git@github.com:Th0rgal/turbo-lean.git"),
            Some("Th0rgal/turbo-lean".to_string())
        );
        assert_eq!(
            parse_github_owner_repo_from_remote_url("ssh://git@github.com/Th0rgal/turbo-lean.git"),
            Some("Th0rgal/turbo-lean".to_string())
        );
        assert_eq!(
            parse_github_owner_repo_from_remote_url("https://gitlab.com/Th0rgal/turbo-lean.git"),
            None
        );
    }

    #[test]
    fn validate_identifiers_reject_injection() {
        assert!(validate_owner_repo("Th0rgal/turbo-lean").is_ok());
        assert!(validate_owner_repo("-evil/repo").is_err());
        assert!(validate_owner_repo("a/b/c").is_err());
        assert!(validate_owner_repo("../etc").is_err());
        assert!(validate_tag("turbo-lean-cache").is_ok());
        assert!(validate_tag("--flag").is_err());
        assert!(validate_tag("a/../b").is_err());
        assert!(validate_asset_name("cas-0123456789ab.tlpack").is_ok());
        assert!(validate_asset_name("../escape.tlpack").is_err());
        assert!(validate_asset_name("sub/cas.tlpack").is_err());
    }

    #[test]
    fn redirect_and_canonical_asset_binding_fail_closed() {
        assert!(resolve_redirect_url(
            "https://github.com/Th0rgal/turbo-lean/releases/download/t/latest.json",
            "http://evil.example/latest.json",
            true
        )
        .is_err());
        assert_eq!(
            resolve_redirect_url(
                "https://github.com/Th0rgal/turbo-lean/releases/download/t/latest.json",
                "https://objects.githubusercontent.com/signed",
                true
            )
            .unwrap(),
            "https://objects.githubusercontent.com/signed"
        );
        assert_eq!(
            url_host_lowercase("https://api.github.com/repos/Th0rgal/turbo-lean").as_deref(),
            Some("api.github.com")
        );
        assert_eq!(
            url_host_lowercase("https://user@api.github.com/repos/Th0rgal/turbo-lean"),
            None
        );

        let bad_entry = CacheManifestEntry {
            schema: 1,
            tree: "abcdef0123456789abcdef0123456789abcdef01".to_string(),
            tree12: "abcdef012345".to_string(),
            commit: "abcdef0123456789abcdef0123456789abcdef01".to_string(),
            lean_toolchain: "leanprover/lean4:v4.36.0".to_string(),
            lake_manifest_sha256: String::new(),
            pack_sha256: "a".repeat(64),
            pack_asset: Some("cas-999999999999.tlpack".to_string()),
            manifest_asset: Some("manifest-abcdef012345.json".to_string()),
            pack_size_bytes: 10,
            exported_actions: 1,
            exported_blobs: 1,
            created_at_unix: 1,
        };
        assert!(bad_entry.pack_asset_name().is_err());
        assert_eq!(
            bad_entry.manifest_asset_name().unwrap(),
            "manifest-abcdef012345.json"
        );
    }

    #[test]
    fn select_cache_entry_prefers_nearest_ancestor_then_newest_toolchain() {
        let mk = |tree: &str, commit: &str, tc: &str| CacheManifestEntry {
            schema: 1,
            tree: tree.to_string(),
            tree12: tree[..12].to_string(),
            commit: commit.to_string(),
            lean_toolchain: tc.to_string(),
            lake_manifest_sha256: String::new(),
            pack_sha256: "a".repeat(64),
            pack_asset: None,
            manifest_asset: None,
            pack_size_bytes: 100,
            exported_actions: 1,
            exported_blobs: 1,
            created_at_unix: 10,
        };
        let t_new = "1111111111111111111111111111111111111111";
        let t_old = "2222222222222222222222222222222222222222";
        let t_other_tc = "3333333333333333333333333333333333333333";
        let index = CacheLatestIndex {
            schema: 1,
            repo: "Th0rgal/turbo-lean".to_string(),
            tag: "turbo-lean-cache".to_string(),
            updated_at_unix: 10,
            entries: vec![
                mk(t_other_tc, "c0", "leanprover/lean4:v4.99.0"),
                mk(t_new, "c1", "leanprover/lean4:v4.36.0"),
                mk(t_old, "c2", "leanprover/lean4:v4.36.0"),
            ],
        };

        // Ancestor at distance 1 hits `t_old` even though `t_new` is newer.
        let anc = vec![
            ("head".to_string(), t_other_tc.to_string()),
            ("parent".to_string(), t_old.to_string()),
        ];
        match select_cache_entry(&index, "leanprover/lean4:v4.36.0", &anc).unwrap() {
            EntrySelection::Ancestor {
                entry,
                distance,
                matched_commit,
            } => {
                assert_eq!(entry.tree, t_old);
                assert_eq!(distance, 1);
                assert_eq!(matched_commit, "parent");
            }
            other => panic!("expected ancestor hit, got {other:?}"),
        }

        // Disjoint history falls back to newest matching toolchain (`t_new`).
        let disjoint = vec![(
            "unrelated".to_string(),
            "9999999999999999999999999999999999999999".to_string(),
        )];
        match select_cache_entry(&index, "leanprover/lean4:v4.36.0", &disjoint).unwrap() {
            EntrySelection::NewestToolchainFallback { entry } => {
                assert_eq!(entry.tree, t_new);
            }
            other => panic!("expected toolchain fallback, got {other:?}"),
        }

        // Unmatched toolchain fails closed.
        assert!(select_cache_entry(&index, "leanprover/lean4:v4.1.0", &disjoint).is_err());
    }

    #[test]
    fn upsert_latest_index_deduplicates_and_truncates() {
        let mk = |c: char| CacheManifestEntry {
            schema: 1,
            tree: std::iter::repeat_n(c, 40).collect(),
            tree12: std::iter::repeat_n(c, 12).collect(),
            commit: std::iter::repeat_n(c, 40).collect(),
            lean_toolchain: "leanprover/lean4:v4.36.0".to_string(),
            lake_manifest_sha256: String::new(),
            pack_sha256: std::iter::repeat_n(c, 64).collect(),
            pack_asset: None,
            manifest_asset: None,
            pack_size_bytes: 10,
            exported_actions: 1,
            exported_blobs: 1,
            created_at_unix: 1,
        };
        let mut idx = None;
        for c in ['a', 'b', 'c', 'd', 'e', 'f'] {
            idx = Some(upsert_latest_index(
                idx,
                "Th0rgal/turbo-lean",
                "turbo-lean-cache",
                mk(c),
                5,
                100,
            ));
        }
        let idx = idx.unwrap();
        assert_eq!(idx.entries.len(), 5);
        assert_eq!(idx.entries[0].tree12, "ffffffffffff");
        assert_eq!(idx.entries[4].tree12, "bbbbbbbbbbbb");
        // Re-pushing 'd' moves it to front without duplicating.
        let idx2 = upsert_latest_index(
            Some(idx),
            "Th0rgal/turbo-lean",
            "turbo-lean-cache",
            mk('d'),
            5,
            200,
        );
        assert_eq!(idx2.entries.len(), 5);
        assert_eq!(idx2.entries[0].tree12, "dddddddddddd");
        assert_eq!(
            idx2.entries
                .iter()
                .filter(|e| e.tree12 == "dddddddddddd")
                .count(),
            1
        );
    }

    #[test]
    fn parse_cache_and_verify_toml() {
        let txt = r#"
[cache]
auto_pull = true
repo = "Th0rgal/turbo-lean"
tag = "turbo-lean-cache"

[verify]
protected_paths = [
  "TRUSTED.md",
  "**/Spec/**",
  "**/Spec.lean",
  "turbo-lean.toml",
  ".github/**",
]
"#;
        let c = parse_cache_config_toml(txt).unwrap();
        assert!(c.auto_pull);
        assert_eq!(c.repo.as_deref(), Some("Th0rgal/turbo-lean"));
        assert_eq!(c.tag.as_deref(), Some("turbo-lean-cache"));

        let v = parse_verify_config_toml(txt).unwrap();
        assert_eq!(
            v.protected_paths,
            vec![
                "TRUSTED.md",
                "**/Spec/**",
                "**/Spec.lean",
                "turbo-lean.toml",
                ".github/**",
            ]
        );
        assert_eq!(v.max_mechanical_net_loc, 400);
        assert_eq!(v.max_mechanical_files, 12);
        let eff = v.effective_protected_paths();
        for imp in IMPLICIT_PROTECTED_PATHS {
            assert!(
                eff.contains(&imp.to_string()),
                "missing implicit protected path {imp}"
            );
        }

        let custom = parse_verify_config_toml(
            "[verify]\nmax_mechanical_net_loc = 250\nmax_mechanical_files = 6\n",
        )
        .unwrap();
        assert_eq!(custom.max_mechanical_net_loc, 250);
        assert_eq!(custom.max_mechanical_files, 6);
        assert!(parse_verify_config_toml("[verify]\nmax_mechanical_net_loc = -1\n").is_err());
        // Fail CLOSED on a present-but-non-table `verify`: the old `.and_then(as_table)`
        // read `verify = 3` (and `[[verify]]`) as ABSENT and silently disabled
        // protected-path enforcement.
        for bad in ["verify = 3\n", "[[verify]]\nprotected_paths = [\"x\"]\n"] {
            let msg = format!(
                "{:#}",
                parse_verify_config_toml(bad).expect_err("a non-table `verify` must refuse")
            );
            assert!(msg.contains("must be a `[verify]` table"), "{bad:?}: {msg}");
        }
        // An ABSENT `verify` still defaults: the fail-closed arm is for present-but-wrong.
        assert!(parse_verify_config_toml("[cache]\nauto_pull = true\n").is_ok());
    }

    #[test]
    fn implicit_protected_doc_and_lean_slop_scanner_unit_checks() {
        let cfg = VerifyConfig::default();
        let eff = cfg.effective_protected_paths();
        let is_prot = |p: &str| eff.iter().any(|pat| path_glob_match(pat, p));

        for prot in [
            "turbo-lean.toml",
            "lean/turbo-lean.toml",
            ".github/workflows/ci.yml",
            "CODEOWNERS",
            ".github/CODEOWNERS",
            "TRUSTED.md",
            "docs/TRUSTED.md",
            "lean-toolchain",
            "lean/lean-toolchain",
            "lakefile.lean",
            "lean/lakefile.lean",
            "lakefile.toml",
            "sub/lakefile.toml",
            "lake-manifest.json",
            "lean/lake-manifest.json",
            "Cargo.toml",
            "crates/turbo-lean/Cargo.toml",
            "Cargo.lock",
            "sub/Cargo.lock",
            "build.rs",
            "crates/turbo-lean/build.rs",
            "shim.c",
            "c/runtime/shim.c",
            "include/api.h",
            "c/Makefile",
            "lean/TurboLean/Kernel.lean",
            "lean/TurboLean/Spec.lean",
            "lean/TurboLean/Spec/Core.lean",
            "Spec/Core.lean",
        ] {
            assert!(is_prot(prot), "{prot} must match IMPLICIT_PROTECTED_PATHS");
        }
        assert!(!is_prot("README.md"));
        assert!(!is_prot("docs/GUIDE.md"));
        assert!(!is_prot("SPEC_CARDS/auth.md"));
        assert!(!is_prot("roadmap/GOALS.md"));
        assert!(!is_prot("LICENSE"));
        assert!(!is_prot("lean/TurboLean/Proofs/Helper.lean"));

        assert!(is_doc_path("README.md"));
        assert!(is_doc_path("docs/architecture.svg"));
        assert!(is_doc_path("SPEC_CARDS/gate.md"));
        assert!(is_doc_path("roadmap/OPEN_CHALLENGES.md"));
        assert!(is_doc_path("LICENSE-MIT"));
        assert!(!is_doc_path("lean/TurboLean/Proofs/Helper.lean"));
        assert!(!is_doc_path("docs/Sneaky.lean"));
        assert!(!is_doc_path("docs/tool.py"));
        assert!(!is_doc_path("roadmap/run.sh"));
        assert!(!is_doc_path("LICENSE.py"));

        assert_eq!(
            scan_lean_added_line_escalations("set_option maxHeartbeats 800000"),
            vec!["maxHeartbeats"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("set_option maxRecDepth 8192 in"),
            vec!["maxRecDepth"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("set_option debug.skipKernelTC true"),
            vec!["skipKernelTC"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("open Lean in #check Lean.trustCompiler"),
            vec!["trustCompiler"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("set_option linter.unusedVariables false"),
            vec!["linter.false"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("@[implemented_by fastImpl] def specImpl := 1"),
            vec!["@[implemented_by"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("@[inline, extern \"c_sym\"] opaque f : Nat"),
            vec!["@[extern"]
        );
        assert_eq!(
            scan_lean_added_line_escalations("attribute [local csimp] fast_eq"),
            vec!["@[csimp"]
        );
        // Pure comments and ordinary simp lemma brackets must not false-positive.
        assert!(
            scan_lean_added_line_escalations("  -- avoids maxHeartbeats and @[csimp] escalation")
                .is_empty()
        );
        assert!(scan_lean_added_line_escalations("  simp [csimp_helper, extern_lemma]").is_empty());
    }

    fn blob(rel: &str) -> BlobEntry {
        BlobEntry {
            blob_hash: "ab".repeat(32),
            kind: "olean".into(),
            size_bytes: 1,
            rel_path: rel.into(),
        }
    }

    fn cas_module(name: &str, deps: &[&str]) -> CasModule {
        CasModule {
            module: name.into(),
            action_key: "cd".repeat(32),
            direct_deps: deps.iter().map(|d| d.to_string()).collect(),
            outputs: Vec::new(),
            action: CasActionMeta {
                toolchain_githash: String::new(),
                kind: "module_unit".into(),
                output_manifest_hash: String::new(),
                fencing_token: 0,
                duration_ms: 0,
                peak_pss_bytes: 0,
                heartbeats: 0,
            },
        }
    }

    #[test]
    fn cas_module_names_come_from_olean_paths() {
        assert_eq!(
            cas_module_name(&[blob(".lake/build/lib/lean/Foo/Bar.olean")]),
            "Foo.Bar"
        );
        assert_eq!(
            cas_module_name(&[blob(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/X.olean")]),
            "Mathlib.X"
        );
        assert_eq!(cas_module_name(&[blob("thm:csimp_posture")]), "");
    }

    #[test]
    fn cas_cone_closure_is_transitive_and_ignores_unknown_deps() {
        let ms = vec![
            cas_module("A", &[]),
            cas_module("B", &["A", "Init.Core"]),
            cas_module("C", &["B"]),
            cas_module("D", &["A"]),
        ];
        let got = cas_cone_closure(&ms, &["C".to_string()]);
        assert_eq!(
            got.into_iter().collect::<Vec<_>>(),
            ["A", "B", "C", "Init.Core"]
        );
        let roots = cas_cone_roots(
            &[PathBuf::from("src/C.lean"), PathBuf::from("D")],
            Path::new("/nonexistent"),
            &ms,
        )
        .unwrap();
        assert_eq!(roots, ["C", "D"]);
        assert!(cas_cone_roots(&[PathBuf::from("Nope.lean")], Path::new("/x"), &ms).is_err());
    }

    #[test]
    fn cas_url_branch_and_config_validation() {
        assert_eq!(validate_cas_url("https://cas.lean.ci/").unwrap(), "https://cas.lean.ci");
        assert!(validate_cas_url("http://127.0.0.1:9/").is_ok());
        for bad in ["ftp://x", "https://", "https://u:p@x", "https://x/?a=b", "https://x#f"] {
            assert!(validate_cas_url(bad).is_err(), "{bad}");
        }
        assert_eq!(validate_cas_branch("refs/heads/feature/x").unwrap(), "feature/x");
        for bad in ["", "-x", "a..b", "a b", "/x", "x.lock"] {
            assert!(validate_cas_branch(bad).is_err(), "{bad:?}");
        }
        let cfg = parse_cache_config_toml(
            "[cache]\nurl = \"https://cas.lean.ci\"\nbranch = \"master\"\n",
        )
        .unwrap();
        assert_eq!(cfg.url.as_deref(), Some("https://cas.lean.ci"));
        assert_eq!(cfg.branch.as_deref(), Some("master"));
        assert!(parse_cache_config_toml("[cache]\nurl = \"file:///etc\"\n").is_err());
        assert!(parse_cache_config_toml("[cache]\nbranch = 3\n").is_err());
        // Fail CLOSED on a present-but-non-table `cache`: the old `.and_then(as_table)`
        // read `cache = true` (and `[[cache]]`) as ABSENT and silently served the
        // defaults.
        for bad in ["cache = true\n", "[[cache]]\nauto_pull = true\n"] {
            let msg = format!(
                "{:#}",
                parse_cache_config_toml(bad).expect_err("a non-table `cache` must refuse")
            );
            assert!(msg.contains("must be a `[cache]` table"), "{bad:?}: {msg}");
        }
        // An ABSENT `cache` still defaults: the fail-closed arm is for present-but-wrong.
        assert!(parse_cache_config_toml("[verify]\n").is_ok());
    }

    #[test]
    fn nearest_entry_prefers_closest_ancestor_with_matching_toolchain() {
        let entries = [("t3", "v2"), ("t2", "v1"), ("t1", "v1")];
        let anc = vec![("c9".to_string(), "t9".to_string()), ("c1".to_string(), "t1".to_string())];
        let pick = |tc: &str| nearest_entry(&entries, |e| e.0, |e| e.1, tc, &anc);
        assert_eq!(pick("v1"), Some((2, Some((1, "c1".to_string())))));
        assert_eq!(pick("v2"), Some((0, None)));
        assert_eq!(pick("v3"), None);
    }

    #[test]
    fn cas_endpoint_origin_and_static_token_scope() {
        let ep = |url: &str, source| CasEndpoint::new(url.to_string(), source);
        assert_eq!(
            ep("https://cas.lean.ci/prefix", CasUrlSource::Explicit).origin(),
            "https://cas.lean.ci"
        );
        assert_eq!(
            ep("http://127.0.0.1:9/x", CasUrlSource::Env).origin(),
            "http://127.0.0.1:9"
        );
        for source in [CasUrlSource::Explicit, CasUrlSource::Env, CasUrlSource::PinnedConfig] {
            assert!(ep("https://evil.example", source).may_send_static_token());
        }
        assert!(!ep("https://evil.example", CasUrlSource::WorkingTreeConfig).may_send_static_token());
        assert!(ep("https://cas.lean.ci", CasUrlSource::WorkingTreeConfig).may_send_static_token());
    }

    #[test]
    fn cas_outputs_are_validated_like_the_server() {
        let ok = CasOutput {
            blob_hash: "ab".repeat(32),
            kind: "olean".into(),
            size_bytes: 10,
            rel_path: ".lake/build/lib/lean/A.olean".into(),
            zstd: true,
        };
        assert!(cas_output_is_valid(&ok));
        let bad = |f: &dyn Fn(&mut CasOutput)| {
            let mut o = ok.clone();
            f(&mut o);
            !cas_output_is_valid(&o)
        };
        assert!(bad(&|o| o.zstd = false));
        assert!(bad(&|o| o.rel_path = "../x.olean".into()));
        assert!(bad(&|o| o.rel_path = "a\\b.olean".into()));
        assert!(bad(&|o| o.rel_path = String::new()));
        assert!(bad(&|o| o.kind = "o-lean".into()));
        assert!(bad(&|o| o.size_bytes = MAX_CAS_RAW_BLOB_BYTES + 1));
        assert!(bad(&|o| o.rel_path = ".lake/build/lib/A.so".into()));
    }
}
