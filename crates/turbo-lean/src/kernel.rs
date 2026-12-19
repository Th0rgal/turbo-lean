use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::str::FromStr;
use std::time::{Duration, Instant};

pub const KERNEL_ENGINE_ENV: &str = "TURBO_LEAN_KERNEL_ENGINE";
pub const KERNEL_ENGINE_FROM_CONFIG_ENV: &str = "TURBO_LEAN_KERNEL_ENGINE_FROM_CONFIG";
pub const CON_LECHE_BIN_ENV: &str = "TURBO_CON_LECHE_BIN";
pub const CON_LECHE_REQUIRE_RECEIPT_SHA256_ENV: &str = "TURBO_CON_LECHE_REQUIRE_RECEIPT_SHA256";
pub const CON_LECHE_ALLOWLIST_SHA256_ENV: &str = "TURBO_CON_LECHE_ALLOWLIST_SHA256";
pub const PINNED_CON_LECHE_REV: &str = "4b413316a972b63468800e19d9180c1b6c64bcad";
pub const PINNED_CON_LECHE_TOOLCHAIN: &str = "leanprover/lean4:v4.37.1";
pub const BRIDGE_CON_LECHE_BIN_REL: &str =
    "verification/con-leche-bridge/.lake/packages/con-leche/.lake/build/bin/con-leche";
pub const CON_LECHE_RECEIPT_REL: &str = "benchmarks/h3_con_leche_native_receipt.json";
pub const CON_LECHE_PROBE_HELP_TIMEOUT: Duration = Duration::from_secs(2);
pub const CON_LECHE_REQUIRED_HELP_FLAGS: [&str; 4] =
    ["--olean", "--search-path", "--verified", "--jobs"];
pub const CON_LECHE_SEMANTIC_FLAGS: &str = "--verified --olean";
/// Bump whenever independent-root verification semantics change. This tag
/// binds both shard authority and the action keys carried by CI/PR receipts.
pub(crate) const CON_LECHE_ROOT_POLICY: &str = "independent-main-closures-v1";
pub const DEFAULT_MAX_CON_LECHE_JOBS: usize = 8;
pub const ALIEN_BIN_ENV: &str = "TURBO_ALIEN_BIN";
pub const ALIEN_SHA256_ENV: &str = "TURBO_ALIEN_SHA256";
pub const LEAN_EXPORT_BIN_ENV: &str = "TURBO_LEAN_EXPORT_BIN";
pub const PINNED_ALIEN_REV: &str = "13cd627417c91985ff593a705c3945602a09f19d";
pub const PINNED_ALIEN_REPO: &str = "https://github.com/tani/alien";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelEngineSelection {
    Auto,
    Standard,
    ConLeche,
    Both,
    Alien,
    BothAlien,
}

impl KernelEngineSelection {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Standard => "standard",
            Self::ConLeche => "con-leche",
            Self::Both => "both",
            Self::Alien => "alien",
            Self::BothAlien => "both-alien",
        }
    }

    #[inline(always)]
    pub const fn to_c_abi_tag(self) -> u8 {
        match self {
            Self::Auto => 0,
            Self::Standard => 1,
            Self::ConLeche => 2,
            Self::Both => 3,
            Self::Alien => 4,
            Self::BothAlien => 5,
        }
    }

    pub fn parse_selection(raw: &str) -> Result<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "standard" => Ok(Self::Standard),
            "con-leche" | "con_leche" => Ok(Self::ConLeche),
            "both" => Ok(Self::Both),
            "alien" => Ok(Self::Alien),
            "both-alien" | "both_alien" | "alien-both" | "alien+standard" | "standard+alien" => Ok(Self::BothAlien),
            other => anyhow::bail!("Invalid kernel engine `{other}`: expected one of `auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`"),
        }
    }
}

impl fmt::Display for KernelEngineSelection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for KernelEngineSelection {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self> {
        Self::parse_selection(s)
    }
}

impl Serialize for KernelEngineSelection {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for KernelEngineSelection {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        Self::parse_selection(&s).map_err(serde::de::Error::custom)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedKernelEngine {
    Standard,
    ConLeche,
    Both,
    Alien,
    BothAlien,
}

impl ResolvedKernelEngine {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Standard => "standard",
            Self::ConLeche => "con-leche",
            Self::Both => "both",
            Self::Alien => "alien",
            Self::BothAlien => "both-alien",
        }
    }

    #[inline(always)]
    pub const fn from_c_abi_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Standard),
            2 => Some(Self::ConLeche),
            3 => Some(Self::Both),
            4 => Some(Self::Alien),
            5 => Some(Self::BothAlien),
            _ => None,
        }
    }

    pub fn parse_resolved(raw: &str) -> Result<Self> {
        let trimmed = raw.trim();
        match trimmed {
            "standard" => Ok(Self::Standard),
            "con-leche" => Ok(Self::ConLeche),
            "both" => Ok(Self::Both),
            "alien" => Ok(Self::Alien),
            "both-alien" => Ok(Self::BothAlien),
            _ => anyhow::bail!(
                "Invalid resolved kernel_engine `{}`: expected one of `standard`, `con-leche`, `both`, `alien`, or `both-alien`",
                trimmed
            ),
        }
    }
}

impl fmt::Display for ResolvedKernelEngine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Serialize for ResolvedKernelEngine {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for ResolvedKernelEngine {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        Self::parse_resolved(&s).map_err(serde::de::Error::custom)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelProvenance {
    pub requested_engine: KernelEngineSelection,
    pub kernel_engine: ResolvedKernelEngine,
    pub lean_toolchain: String,
    pub con_leche_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_leche_bin_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alien_bin_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fallback_reason: Option<String>,
    /// Resolved `con-leche` executable path bound at resolution time (not serialized into JSON
    /// receipts; paired with `con_leche_bin_digest` to prevent exec-time TOCTOU binary swapping).
    #[serde(skip)]
    pub con_leche_bin_path: Option<PathBuf>,
    /// Resolved `alien` executable path bound at resolution time (paired with `alien_bin_digest`
    /// for exec-time TOCTOU rehash).
    #[serde(skip)]
    pub alien_bin_path: Option<PathBuf>,
    #[serde(skip)]
    pub export: Option<ExportProvenance>,
}

impl KernelProvenance {
    pub fn insert_json_fields(&self, val: &mut serde_json::Value) {
        if let Some(obj) = val.as_object_mut() {
            obj.insert(
                "kernel_engine".to_string(),
                serde_json::json!(self.kernel_engine.as_str()),
            );
            obj.insert(
                "kernel_requested".to_string(),
                serde_json::json!(self.requested_engine.as_str()),
            );
            obj.insert(
                "lean_toolchain".to_string(),
                serde_json::json!(self.lean_toolchain),
            );
            obj.insert(
                "con_leche_rev".to_string(),
                serde_json::json!(self.con_leche_rev),
            );
            if let Some(ref digest) = self.con_leche_bin_digest {
                obj.insert(
                    "con_leche_bin_digest".to_string(),
                    serde_json::json!(digest),
                );
            } else {
                obj.remove("con_leche_bin_digest");
            }
            for (k, v) in [("alien_rev", &self.alien_rev), ("alien_bin_digest", &self.alien_bin_digest)] {
                if let Some(val) = v { obj.insert(k.to_string(), serde_json::json!(val)); } else { obj.remove(k); }
            }
            if let Some(ref reason) = self.fallback_reason {
                obj.insert("fallback_reason".to_string(), serde_json::json!(reason));
            } else {
                obj.remove("fallback_reason");
            }
        }
    }

    /// Kernel-audit digest bound into theorem-shard cache keys (roadmap G1a / G1c).
    ///
    /// `None` for the standard kernel, which is the domain Lake-seeded and replayed shards are
    /// recorded under. Any other engine binds its engine name, pinned kernel revision,
    /// resolved binary digest, semantic flags (excluding `--jobs`), and toolchain under
    /// domain `"turbo-lean-kernel-audit-v2\n"`, so stock `con-leche`, `con-leche-native`, and
    /// `alien` never collide or poison each other.
    pub fn shard_cache_digest(&self) -> Option<String> {
        if self.kernel_engine == ResolvedKernelEngine::Standard {
            return None;
        }
        let (rev, digest, flags) = if matches!(self.kernel_engine, ResolvedKernelEngine::Alien | ResolvedKernelEngine::BothAlien) {
            (self.alien_rev.as_deref().unwrap_or(""), self.alien_bin_digest.as_deref().unwrap_or(""), "alien-ndjson")
        } else {
            (self.con_leche_rev.as_deref().unwrap_or(""), self.con_leche_bin_digest.as_deref().unwrap_or(""), CON_LECHE_SEMANTIC_FLAGS)
        };
        let mut h = blake3::Hasher::new();
        h.update(b"turbo-lean-kernel-audit-v2\n");
        for field in [
            self.kernel_engine.as_str(),
            rev,
            digest,
            flags,
            self.lean_toolchain.as_str(),
        ] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
        }
        if matches!(self.kernel_engine, ResolvedKernelEngine::ConLeche | ResolvedKernelEngine::Both) {
            h.update(&(CON_LECHE_ROOT_POLICY.len() as u64).to_le_bytes());
            h.update(CON_LECHE_ROOT_POLICY.as_bytes());
        }
        Some(h.finalize().to_hex().to_string())
    }

    /// CI action and receipt key tag. Only ConLeche engines bind the root policy.
    pub fn ci_action_kernel_tag(&self) -> String {
        let (rev, dig) = match self.kernel_engine {
            ResolvedKernelEngine::Standard => (None, None),
            ResolvedKernelEngine::ConLeche | ResolvedKernelEngine::Both => (self.con_leche_rev.as_deref(), self.con_leche_bin_digest.as_deref()),
            ResolvedKernelEngine::Alien | ResolvedKernelEngine::BothAlien => (self.alien_rev.as_deref(), self.alien_bin_digest.as_deref()),
        };
        let mut tag = format!(":kernel:{}:{}:{}", self.kernel_engine.as_str(), rev.unwrap_or("none"), dig.unwrap_or("none"));
        if matches!(self.kernel_engine, ResolvedKernelEngine::ConLeche | ResolvedKernelEngine::Both) {
            tag.push(':');
            tag.push_str(CON_LECHE_ROOT_POLICY);
        }
        tag
    }

    /// Downgrade provenance to `Standard` after a fail-closed `auto` fallback (e.g. `con-leche`
    /// exited 2 / unsupported), clearing all secondary-kernel fields so `shard_cache_digest() == None`.
    pub fn downgrade_to_standard(&self, reason: String) -> Self {
        Self {
            requested_engine: self.requested_engine,
            kernel_engine: ResolvedKernelEngine::Standard,
            lean_toolchain: self.lean_toolchain.clone(),
            con_leche_rev: None,
            con_leche_bin_digest: None,
            alien_rev: None,
            alien_bin_digest: None,
            fallback_reason: Some(reason),
            con_leche_bin_path: None,
            alien_bin_path: None, export: None,
        }
    }
}

pub fn normalize_lean_toolchain(raw_toolchain: &str) -> String {
    let trimmed = raw_toolchain.trim();
    if trimmed.is_empty() {
        "unknown".to_string()
    } else {
        trimmed.to_string()
    }
}

/// Resolved, capability-checked `con-leche` binary details pinned at resolution time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbedConLeche {
    pub rev: String,
    pub binary_path: PathBuf,
    pub bin_digest: String,
}

/// Stream-hash a binary file with SHA-256 and return its 64-char lowercase hex digest.
pub fn compute_file_sha256_hex(path: &Path) -> Result<String> {
    let mut file = std::fs::File::open(path).with_context(|| {
        format!(
            "Failed to open `con-leche` binary `{}` for SHA-256 verification",
            path.display()
        )
    })?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf).with_context(|| {
            format!(
                "Failed to read `con-leche` binary `{}` for SHA-256 verification",
                path.display()
            )
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut hex, "{b:02x}");
    }
    Ok(hex)
}

fn is_valid_sha256_hex(raw: &str) -> bool {
    raw.len() == 64 && raw.bytes().all(|b| b.is_ascii_hexdigit())
}

fn env_flag_enabled(val: Option<&OsStr>) -> bool {
    let Some(s) = val.and_then(OsStr::to_str) else {
        return false;
    };
    matches!(
        s.trim().to_ascii_lowercase().as_str(),
        "1" | "true" | "yes" | "on"
    )
}

/// Checkout-boundary check: reject untrusted executables inside `workspace_root` or inside any
/// `.git` checkout unless the executable is the pinned `BRIDGE_CON_LECHE_BIN_REL` of a `.git`
/// checkout root (or the workspace root itself).
fn check_con_leche_checkout_boundary(
    bin: &Path,
    workspace_root: Option<&Path>,
) -> std::result::Result<(), String> {
    let canon_bin = bin.canonicalize().unwrap_or_else(|_| bin.to_path_buf());
    let git_ancestors: Vec<&Path> = canon_bin
        .ancestors()
        .filter(|p| p.join(".git").exists())
        .collect();
    if let Some(proj) = workspace_root {
        let canon_proj = proj.canonicalize().map_err(|e| {
            format!(
                "failed to canonicalize workspace root `{}`: {e}",
                proj.display()
            )
        })?;
        let ws_checkout = canon_proj
            .ancestors()
            .find(|p| p.join(".git").exists())
            .unwrap_or(&canon_proj);
        if canon_bin.starts_with(ws_checkout) {
            let expected = ws_checkout.join(BRIDGE_CON_LECHE_BIN_REL).canonicalize().ok();
            if expected.as_ref() != Some(&canon_bin) {
                return Err(format!(
                    "con-leche binary `{}` is inside checkout `{}` outside `{BRIDGE_CON_LECHE_BIN_REL}`",
                    canon_bin.display(),
                    ws_checkout.display()
                ));
            }
            return Ok(());
        }
    }
    if !git_ancestors.is_empty() {
        let allowed_in_git = git_ancestors.iter().any(|anc| {
            anc.join(BRIDGE_CON_LECHE_BIN_REL)
                .canonicalize()
                .ok()
                .as_ref()
                == Some(&canon_bin)
        });
        if !allowed_in_git {
            return Err(format!(
                "con-leche binary `{}` is inside a `.git` checkout outside `{BRIDGE_CON_LECHE_BIN_REL}`",
                canon_bin.display()
            ));
        }
    }
    Ok(())
}

fn find_receipt_path(workspace_root: Option<&Path>) -> Option<PathBuf> {
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = workspace_root {
        let canon = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
        for anc in canon.ancestors() {
            roots.push(anc.to_path_buf());
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        for anc in cwd.ancestors() {
            roots.push(anc.to_path_buf());
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(parent) = exe.parent() {
            for anc in parent.ancestors() {
                roots.push(anc.to_path_buf());
            }
        }
    }
    for root in roots {
        let candidate = root.join(CON_LECHE_RECEIPT_REL);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn load_receipt_allowed_sha256s(
    workspace_root: Option<&Path>,
) -> std::result::Result<BTreeSet<String>, String> {
    let receipt_path = find_receipt_path(workspace_root).ok_or_else(|| {
        format!(
            "`{CON_LECHE_REQUIRE_RECEIPT_SHA256_ENV}=1` requires `{CON_LECHE_RECEIPT_REL}` but no receipt file was found"
        )
    })?;
    let raw = std::fs::read_to_string(&receipt_path).map_err(|e| {
        format!(
            "failed to read `{}` for receipt SHA-256 pin: {e}",
            receipt_path.display()
        )
    })?;
    let val: serde_json::Value = serde_json::from_str(&raw).map_err(|e| {
        format!(
            "failed to parse `{}` as JSON for receipt SHA-256 pin: {e}",
            receipt_path.display()
        )
    })?;
    for (field, expected) in [
        ("/con_leche/toolchain", PINNED_CON_LECHE_TOOLCHAIN),
        ("/con_leche/rev", PINNED_CON_LECHE_REV),
    ] {
        if val.pointer(field).and_then(|v| v.as_str()) != Some(expected) {
            return Err(format!(
                "receipt `{}` requires {field} = {expected}",
                receipt_path.display()
            ));
        }
    }
    let mut allowed = BTreeSet::new();
    for ptr in ["/con_leche/binary_sha256", "/native_build/binary_sha256"] {
        if let Some(s) = val.pointer(ptr).and_then(|v| v.as_str()) {
            let trimmed = s.trim().to_ascii_lowercase();
            if is_valid_sha256_hex(&trimmed) {
                allowed.insert(trimmed);
            }
        }
    }
    if allowed.is_empty() {
        return Err(format!(
            "receipt `{}` contained no valid 64-hex `binary_sha256` entries",
            receipt_path.display()
        ));
    }
    Ok(allowed)
}

fn parse_allowlist_sha256s_for(env_name: &str, raw: &str) -> std::result::Result<BTreeSet<String>, String> {
    let mut allowed = BTreeSet::new();
    for tok in raw.split(|c: char| c == ',' || c.is_whitespace()) {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        let lower = t.to_ascii_lowercase();
        if !is_valid_sha256_hex(&lower) {
            return Err(format!(
                "`{env_name}` contains invalid SHA-256 digest `{t}` (expected 64 hex chars)"
            ));
        }
        allowed.insert(lower);
    }
    if allowed.is_empty() {
        return Err(format!(
            "`{env_name}` is set but contains no SHA-256 digests"
        ));
    }
    Ok(allowed)
}

fn parse_allowlist_sha256s(raw: &str) -> std::result::Result<BTreeSet<String>, String> {
    parse_allowlist_sha256s_for(CON_LECHE_ALLOWLIST_SHA256_ENV, raw)
}

fn check_con_leche_digest_policy(
    digest: &str,
    workspace_root: Option<&Path>,
    require_receipt_env: Option<&OsStr>,
    allowlist_env: Option<&OsStr>,
) -> std::result::Result<(), String> {
    let mut allowed: Option<BTreeSet<String>> = None;
    if let Some(raw) = allowlist_env.and_then(OsStr::to_str) {
        if !raw.trim().is_empty() {
            allowed = Some(parse_allowlist_sha256s(raw)?);
        }
    }
    if env_flag_enabled(require_receipt_env) {
        let receipt_set = load_receipt_allowed_sha256s(workspace_root)?;
        allowed = match allowed {
            Some(existing) => Some(existing.intersection(&receipt_set).cloned().collect()),
            None => Some(receipt_set),
        };
    }
    if let Some(pin_set) = allowed {
        let lower = digest.to_ascii_lowercase();
        if !pin_set.contains(&lower) {
            return Err(format!(
                "con-leche binary SHA-256 `{lower}` is not in the active allowlist/receipt pin"
            ));
        }
    }
    Ok(())
}

/// Retry `Command::spawn` on transient Linux `ETXTBSY` (`errno 26`), which can occur when a
/// freshly written script/executable is spawned while a sibling thread concurrently forks and
/// momentarily inherits a write fd before its own `execve`.
fn is_etxtbsy(err: &std::io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(libc::ETXTBSY)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

fn spawn_with_etxtbsy_retry(cmd: &mut Command) -> std::io::Result<std::process::Child> {
    let mut last_err = None;
    for attempt in 0..12 {
        match cmd.spawn() {
            Ok(child) => return Ok(child),
            Err(e) if is_etxtbsy(&e) && attempt + 1 < 12 => {
                last_err = Some(e);
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e),
        }
    }
    Err(last_err.unwrap())
}

fn output_with_etxtbsy_retry(cmd: &mut Command) -> std::io::Result<std::process::Output> {
    let mut last_err = None;
    for attempt in 0..12 {
        match cmd.output() {
            Ok(out) => return Ok(out),
            Err(e) if is_etxtbsy(&e) && attempt + 1 < 12 => {
                last_err = Some(e);
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e),
        }
    }
    Err(last_err.unwrap())
}

/// Run a bounded `--help` capability probe (`timeout`, cleared env, null stdin) and verify
/// exit 0 plus presence of all 4 required CLI flags (`--olean`, `--search-path`, `--verified`,
/// `--jobs`).
pub fn check_con_leche_help_capabilities(
    binary_path: &Path,
    timeout: Duration,
) -> std::result::Result<(), String> {
    let mut cmd = Command::new(binary_path);
    cmd.arg("--help")
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = spawn_with_etxtbsy_retry(&mut cmd).map_err(|e| {
        format!(
            "failed to spawn `con-leche --help` at `{}`: {e}",
            binary_path.display()
        )
    })?;

    // Drain stdout & stderr concurrently on background threads so large output can never block exit.
    let stdout_handle = child.stdout.take().map(|mut pipe| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = pipe.read_to_end(&mut buf);
            buf
        })
    });
    let stderr_handle = child.stderr.take().map(|mut pipe| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = pipe.read_to_end(&mut buf);
            buf
        })
    });

    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    if let Some(h) = stdout_handle {
                        let _ = h.join();
                    }
                    if let Some(h) = stderr_handle {
                        let _ = h.join();
                    }
                    return Err(format!(
                        "`con-leche --help` probe timed out after {}ms for `{}`",
                        timeout.as_millis(),
                        binary_path.display()
                    ));
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!(
                    "failed while waiting on `con-leche --help` at `{}`: {e}",
                    binary_path.display()
                ));
            }
        }
    };

    let stdout_bytes = stdout_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    let stderr_bytes = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    if !status.success() {
        let stderr_str = String::from_utf8_lossy(&stderr_bytes);
        return Err(format!(
            "`con-leche --help` exited with non-zero status {:?} (stderr: {})",
            status.code(),
            stderr_str.trim()
        ));
    }
    let stdout_str = String::from_utf8_lossy(&stdout_bytes);
    let missing: Vec<&str> = CON_LECHE_REQUIRED_HELP_FLAGS
        .iter()
        .copied()
        .filter(|flag| !stdout_str.contains(flag))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "`con-leche --help` missing required flag(s): {}",
            missing.join(", ")
        ));
    }
    Ok(())
}

pub fn probe_con_leche_support(_lean_toolchain: &str) -> Option<String> {
    None
}

fn probe_con_leche_details_with_policy_env(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
    require_receipt_env: Option<&OsStr>,
    allowlist_env: Option<&OsStr>,
) -> std::result::Result<ProbedConLeche, String> {
    if !matches!(
        requested,
        KernelEngineSelection::Auto
            | KernelEngineSelection::ConLeche
            | KernelEngineSelection::Both
    ) {
        return Err("con-leche probing skipped for `standard` kernel selection".to_string());
    }
    let normalized_tc = normalize_lean_toolchain(lean_toolchain);
    if normalized_tc != PINNED_CON_LECHE_TOOLCHAIN {
        return Err(format!(
            "toolchain `{normalized_tc}` does not exactly match pinned `{PINNED_CON_LECHE_TOOLCHAIN}`"
        ));
    }
    let bin = discover_con_leche_binary_with_bin_env(workspace_root, con_leche_bin_env)
        .map_err(|e| e.to_string())?;
    check_con_leche_checkout_boundary(&bin, workspace_root)?;
    let bin_digest = compute_file_sha256_hex(&bin).map_err(|e| e.to_string())?;
    check_con_leche_digest_policy(&bin_digest, workspace_root, require_receipt_env, allowlist_env)?;
    check_con_leche_help_capabilities(&bin, CON_LECHE_PROBE_HELP_TIMEOUT)?;
    Ok(ProbedConLeche {
        rev: PINNED_CON_LECHE_REV.to_string(),
        binary_path: bin,
        bin_digest,
    })
}

pub fn probe_con_leche_support_for_selection(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
) -> Option<String> {
    probe_con_leche_support_for_selection_with_bin_env(
        requested,
        lean_toolchain,
        workspace_root,
        std::env::var_os(CON_LECHE_BIN_ENV).as_deref(),
    )
}

/// Same as [`probe_con_leche_support_for_selection`], but takes the `TURBO_CON_LECHE_BIN` value
/// explicitly instead of reading the process environment (so callers/tests never need to mutate
/// process-wide state).
pub fn probe_con_leche_support_for_selection_with_bin_env(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
) -> Option<String> {
    probe_con_leche_details_with_policy_env(
        requested,
        lean_toolchain,
        workspace_root,
        con_leche_bin_env,
        std::env::var_os(CON_LECHE_REQUIRE_RECEIPT_SHA256_ENV).as_deref(),
        std::env::var_os(CON_LECHE_ALLOWLIST_SHA256_ENV).as_deref(),
    )
    .ok()
    .map(|p| p.rev)
}

pub fn resolve_kernel_selection(
    cli_kernel: Option<&str>,
    caller_env_kernel: Option<&str>,
    config_kernel: Option<&str>,
) -> Result<KernelEngineSelection> {
    if let Some(cli) = cli_kernel {
        return KernelEngineSelection::parse_selection(cli);
    }
    if let Some(env_val) = caller_env_kernel.map(str::trim).filter(|s| !s.is_empty()) {
        return KernelEngineSelection::parse_selection(env_val);
    }
    if let Some(cfg_val) = config_kernel {
        return KernelEngineSelection::parse_selection(cfg_val);
    }
    Ok(KernelEngineSelection::Auto)
}

pub fn resolve_kernel_selection_from_env(
    cli_kernel: Option<&str>,
) -> Result<KernelEngineSelection> {
    if let Some(cli) = cli_kernel {
        return KernelEngineSelection::parse_selection(cli);
    }
    if let Ok(raw) = std::env::var(KERNEL_ENGINE_ENV) {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            return KernelEngineSelection::parse_selection(trimmed);
        }
    }
    Ok(KernelEngineSelection::Auto)
}

pub fn resolve_kernel_engine(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
) -> Result<KernelProvenance> {
    resolve_kernel_engine_in_workspace(requested, lean_toolchain, None)
}

pub fn resolve_kernel_engine_in_workspace(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
) -> Result<KernelProvenance> {
    resolve_kernel_engine_in_workspace_with_trust(requested, lean_toolchain, workspace_root, false)
}

pub fn resolve_kernel_engine_in_workspace_with_trust(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    trusted_path: bool,
) -> Result<KernelProvenance> {
    resolve_kernel_engine_inner(
        requested,
        lean_toolchain,
        workspace_root,
        std::env::var_os(CON_LECHE_BIN_ENV).as_deref(),
        std::env::var_os(CON_LECHE_REQUIRE_RECEIPT_SHA256_ENV).as_deref(),
        std::env::var_os(CON_LECHE_ALLOWLIST_SHA256_ENV).as_deref(),
        std::env::var_os(ALIEN_BIN_ENV).as_deref(),
        std::env::var_os(ALIEN_SHA256_ENV).as_deref(),
        trusted_path,
    )
}

/// Same as [`resolve_kernel_engine_in_workspace`], but takes the `TURBO_CON_LECHE_BIN` value
/// explicitly instead of reading the process environment.
pub fn resolve_kernel_engine_in_workspace_with_bin_env(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
) -> Result<KernelProvenance> {
    resolve_kernel_engine_in_workspace_with_policy_env(
        requested,
        lean_toolchain,
        workspace_root,
        con_leche_bin_env,
        std::env::var_os(CON_LECHE_REQUIRE_RECEIPT_SHA256_ENV).as_deref(),
        std::env::var_os(CON_LECHE_ALLOWLIST_SHA256_ENV).as_deref(),
    )
}

/// Same as [`resolve_kernel_engine_in_workspace_with_bin_env`], with explicit receipt/allowlist
/// policy env overrides so unit tests never mutate process-wide environment variables.
pub fn resolve_kernel_engine_in_workspace_with_policy_env(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
    require_receipt_env: Option<&OsStr>,
    allowlist_env: Option<&OsStr>,
) -> Result<KernelProvenance> {
    resolve_kernel_engine_inner(
        requested,
        lean_toolchain,
        workspace_root,
        con_leche_bin_env,
        require_receipt_env,
        allowlist_env,
        std::env::var_os(ALIEN_BIN_ENV).as_deref(),
        std::env::var_os(ALIEN_SHA256_ENV).as_deref(),
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn resolve_kernel_engine_inner(
    requested: KernelEngineSelection,
    lean_toolchain: &str,
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
    require_receipt_env: Option<&OsStr>,
    allowlist_env: Option<&OsStr>,
    alien_bin_env: Option<&OsStr>,
    alien_sha256_env: Option<&OsStr>,
    trusted_path: bool,
) -> Result<KernelProvenance> {
    let lean_toolchain = normalize_lean_toolchain(lean_toolchain);
    let probe_res = match workspace_root {
        Some(root) => probe_con_leche_details_with_policy_env(requested, &lean_toolchain, Some(root), con_leche_bin_env, require_receipt_env, allowlist_env),
        None => Err(format!("con-leche backend is not provisioned or supported for toolchain `{lean_toolchain}`")),
    };
    let alien_res = probe_alien_details_with_policy_env(requested, workspace_root, alien_bin_env, alien_sha256_env);
    let routed_tag = crate::c_abi::route_kernel_engine(requested.to_c_abi_tag(), probe_res.is_ok(), alien_res.is_ok(), trusted_path);
    let Some(kernel_engine) = ResolvedKernelEngine::from_c_abi_tag(routed_tag) else {
        let probe_err = match requested {
            KernelEngineSelection::Alien if trusted_path => "standalone `alien` kernel is forbidden on trusted CI / `ci-verify` / `pr-verify` paths; use `--kernel both-alien`".to_string(),
            KernelEngineSelection::Alien | KernelEngineSelection::BothAlien => alien_res.err().unwrap_or_else(|| "optional `alien` kernel is not provisioned".to_string()),
            _ => probe_res.err().unwrap_or_else(|| "verified `con-leche` export/replay backend is not provisioned".to_string()),
        };
        anyhow::bail!("Requested kernel engine `{}` cannot verify target toolchain `{}`: {} (fail-closed kernel gate)", requested.as_str(), lean_toolchain, probe_err);
    };
    let mut prov = KernelProvenance {
        requested_engine: requested, kernel_engine, lean_toolchain: lean_toolchain.clone(),
        con_leche_rev: None, con_leche_bin_digest: None, alien_rev: None, alien_bin_digest: None,
        fallback_reason: None, con_leche_bin_path: None, alien_bin_path: None, export: None,
    };
    match kernel_engine {
        ResolvedKernelEngine::Standard if requested == KernelEngineSelection::Auto => {
            let detail = probe_res.err().unwrap_or_else(|| format!("con-leche backend is not provisioned or supported for toolchain `{lean_toolchain}`"));
            prov.fallback_reason = Some(format!("{detail}; using standard Lean kernel"));
        }
        ResolvedKernelEngine::Standard => {}
        ResolvedKernelEngine::ConLeche | ResolvedKernelEngine::Both => {
            let p = probe_res.map_err(|_| anyhow::anyhow!("`{}` resolved without probed `con-leche`", kernel_engine.as_str()))?;
            (prov.con_leche_rev, prov.con_leche_bin_digest, prov.con_leche_bin_path) = (Some(p.rev), Some(p.bin_digest), Some(p.binary_path));
        }
        ResolvedKernelEngine::Alien | ResolvedKernelEngine::BothAlien => {
            let p = alien_res.map_err(|_| anyhow::anyhow!("`{}` resolved without probed `alien`", kernel_engine.as_str()))?;
            (prov.alien_rev, prov.alien_bin_digest, prov.alien_bin_path) = (Some(p.rev), Some(p.bin_digest), Some(p.binary_path));
        }
    }
    Ok(prov)
}

pub fn resolve_project_kernel_provenance(
    project_dir: &Path,
    cli_kernel: Option<&str>,
) -> Result<KernelProvenance> {
    let requested = resolve_kernel_selection_from_env(cli_kernel)?;
    let canon_dir = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let tc = crate::lake_build::detect_toolchain(&canon_dir);
    resolve_kernel_engine(requested, &tc)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConLecheVerdict {
    Accepted,
    Rejected,
    Declined,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConLecheRunReport {
    pub verdict: ConLecheVerdict,
    pub exit_code: i32,
    pub binary_path: PathBuf,
    pub con_leche_rev: String,
    pub jobs: usize,
    pub accepted_declarations: Option<u64>,
    pub stdout: String,
    pub stderr: String,
}

pub fn bounded_con_leche_jobs(requested: Option<usize>) -> usize {
    match requested {
        Some(n) => n.clamp(1, DEFAULT_MAX_CON_LECHE_JOBS),
        None => std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(2)
            .clamp(1, DEFAULT_MAX_CON_LECHE_JOBS),
    }
}

fn is_executable_file(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        path.metadata()
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub fn discover_con_leche_binary(workspace_root: Option<&Path>) -> Result<PathBuf> {
    discover_con_leche_binary_with_bin_env(
        workspace_root,
        std::env::var_os(CON_LECHE_BIN_ENV).as_deref(),
    )
}

/// Same as [`discover_con_leche_binary`], but takes the `TURBO_CON_LECHE_BIN` value explicitly
/// instead of reading the process environment. Non-UTF-8 values are ignored, matching
/// `std::env::var` semantics.
pub fn discover_con_leche_binary_with_bin_env(
    workspace_root: Option<&Path>,
    con_leche_bin_env: Option<&OsStr>,
) -> Result<PathBuf> {
    if let Some(raw) = con_leche_bin_env.and_then(OsStr::to_str) {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if is_executable_file(&p) {
                return Ok(p.canonicalize().unwrap_or(p));
            }
            anyhow::bail!(
                "`{CON_LECHE_BIN_ENV}` points to missing or non-executable `con-leche` binary: `{}`",
                p.display()
            );
        }
    }

    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(root) = workspace_root {
        roots.push(root.to_path_buf());
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur: Option<&Path> = Some(cwd.as_path());
        while let Some(dir) = cur {
            roots.push(dir.to_path_buf());
            cur = dir.parent();
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let mut cur = exe.parent();
        while let Some(dir) = cur {
            roots.push(dir.to_path_buf());
            cur = dir.parent();
        }
    }

    for root in roots {
        let candidate = root.join(BRIDGE_CON_LECHE_BIN_REL);
        if is_executable_file(&candidate) {
            return Ok(candidate.canonicalize().unwrap_or(candidate));
        }
    }

    anyhow::bail!(
        "Verified `con-leche` binary not found (expected `{CON_LECHE_BIN_ENV}` or `{BRIDGE_CON_LECHE_BIN_REL}` built at rev `{PINNED_CON_LECHE_REV}`)"
    )
}

fn parse_accepted_declarations(stdout: &str) -> Option<u64> {
    for line in stdout.lines().rev() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("con-leche: accepted ") {
            let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            if let Ok(n) = digits.parse::<u64>() {
                return Some(n);
            }
        }
    }
    None
}

fn resolve_scratch_tmpdir_with_env(
    explicit: Option<&Path>,
    env_tmpdir: Option<&OsStr>,
) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return Some(p.to_path_buf());
    }
    let os_val = env_tmpdir?;
    if let Some(s) = os_val.to_str() {
        let trimmed = s.trim();
        if !trimmed.is_empty() {
            return Some(PathBuf::from(trimmed));
        }
        return None;
    }
    if !os_val.is_empty() {
        return Some(PathBuf::from(os_val));
    }
    None
}

fn resolve_scratch_tmpdir(explicit_tmpdir: Option<&Path>) -> Option<PathBuf> {
    resolve_scratch_tmpdir_with_env(explicit_tmpdir, std::env::var_os("TMPDIR").as_deref())
}

fn classify_con_leche_status(
    status: ExitStatus,
    binary_path: PathBuf,
    jobs: usize,
    stdout: String,
    stderr: String,
) -> Result<ConLecheRunReport> {
    if !status.success() {
        crate::shm_cache::record_child_exit_status(status);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            anyhow::bail!(
                "`con-leche` terminated by signal {sig} (fail-closed kernel abort; stderr: {})",
                stderr.trim()
            );
        }
    }
    let Some(code) = status.code() else {
        anyhow::bail!(
            "`con-leche` terminated without exit code (fail-closed kernel abort; stderr: {})",
            stderr.trim()
        );
    };
    let verdict = match code {
        0 => ConLecheVerdict::Accepted,
        1 => ConLecheVerdict::Rejected,
        2 => ConLecheVerdict::Declined,
        3 => anyhow::bail!(
            "`con-leche` failed with usage/malformed/internal error (exit 3): {}",
            stderr.trim()
        ),
        other => anyhow::bail!(
            "`con-leche` exited with unexpected status {other} (fail-closed): {}",
            stderr.trim()
        ),
    };
    let accepted_declarations = if verdict == ConLecheVerdict::Accepted {
        parse_accepted_declarations(&stdout)
    } else {
        None
    };
    Ok(ConLecheRunReport {
        verdict,
        exit_code: code,
        binary_path,
        con_leche_rev: PINNED_CON_LECHE_REV.to_string(),
        jobs,
        accepted_declarations,
        stdout,
        stderr,
    })
}

pub fn verify_olean_modules_with_con_leche(
    binary_path: &Path,
    search_paths: &[PathBuf],
    root_modules: &[String],
    constants: &[String],
    requested_jobs: Option<usize>,
    scratch_tmpdir: Option<&Path>,
) -> Result<ConLecheRunReport> {
    if !is_executable_file(binary_path) {
        anyhow::bail!(
            "`con-leche` binary is missing or not executable: `{}`",
            binary_path.display()
        );
    }
    if search_paths.is_empty() {
        anyhow::bail!("`con-leche --olean` requires at least one `--search-path` directory");
    }
    if root_modules.is_empty() {
        anyhow::bail!("`con-leche --olean` requires at least one root module name");
    }
    for m in root_modules {
        let trimmed = m.trim();
        if trimmed.is_empty() || trimmed.starts_with('-') {
            anyhow::bail!("Invalid `con-leche` root module name `{m}`");
        }
    }
    let jobs = bounded_con_leche_jobs(requested_jobs);
    let joined_sp = std::env::join_paths(search_paths)
        .context("Failed to join `--search-path` entries for `con-leche`")?
        .into_string()
        .map_err(|_| anyhow::anyhow!("Non-UTF-8 `--search-path` entry passed to `con-leche`"))?;
    let tmpdir = resolve_scratch_tmpdir(scratch_tmpdir);

    let mut cmd = Command::new(binary_path);
    if let Some(ref td) = tmpdir {
        cmd.env("TMPDIR", td);
    }
    cmd.arg("--verified")
        .arg(format!("--jobs={jobs}"))
        .arg("--olean")
        .arg(format!("--search-path={joined_sp}"));
    for c in constants {
        let trimmed = c.trim();
        if trimmed.is_empty() {
            anyhow::bail!("Empty `--constant` name passed to `con-leche`");
        }
        cmd.arg(format!("--constant={trimmed}"));
    }
    cmd.arg("--");
    for m in root_modules {
        cmd.arg(m.trim());
    }

    let out = output_with_etxtbsy_retry(&mut cmd).with_context(|| {
        format!(
            "Failed to spawn `con-leche` binary `{}`",
            binary_path.display()
        )
    })?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    classify_con_leche_status(out.status, binary_path.to_path_buf(), jobs, stdout, stderr)
}

pub fn verify_ndjson_with_con_leche(
    binary_path: &Path,
    ndjson_file: &Path,
    requested_jobs: Option<usize>,
    scratch_tmpdir: Option<&Path>,
) -> Result<ConLecheRunReport> {
    if !is_executable_file(binary_path) {
        anyhow::bail!(
            "`con-leche` binary is missing or not executable: `{}`",
            binary_path.display()
        );
    }
    if !ndjson_file.is_file() {
        anyhow::bail!(
            "`con-leche` NDJSON stream file does not exist: `{}`",
            ndjson_file.display()
        );
    }
    let jobs = bounded_con_leche_jobs(requested_jobs);
    let tmpdir = resolve_scratch_tmpdir(scratch_tmpdir);

    let mut cmd = Command::new(binary_path);
    if let Some(ref td) = tmpdir {
        cmd.env("TMPDIR", td);
    }
    cmd.arg("--verified")
        .arg(format!("--jobs={jobs}"))
        .arg("--")
        .arg(ndjson_file);
    let out = output_with_etxtbsy_retry(&mut cmd).with_context(|| {
        format!(
            "Failed to spawn `con-leche` binary `{}`",
            binary_path.display()
        )
    })?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    classify_con_leche_status(out.status, binary_path.to_path_buf(), jobs, stdout, stderr)
}

/// Fail-closed execution outcome of a `con-leche` run under a resolved [`KernelProvenance`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConLecheExecutionOutcome {
    /// `con-leche` exited 0 and accepted the checked `.olean` closure.
    Accepted(ConLecheRunReport),
    /// Only possible when `requested_engine == Auto` and `con-leche` exited 2 (Declined /
    /// Unsupported). Callers MUST downgrade provenance to `downgraded` (`Standard`,
    /// `shard_cache_digest() == None`), NEVER write a `con-leche` key, and ONLY write a
    /// `standard` key after standard Lean kernel verification actually ran.
    FallbackToStandard {
        report: ConLecheRunReport,
        downgraded: KernelProvenance,
    },
}

fn verify_resolved_binary(label: &str, path: &Path, expected_sha256: &str) -> Result<()> {
    if !is_executable_file(path) {
        anyhow::bail!("Resolved `{label}` binary is no longer executable at `{}` (fail-closed TOCTOU guard)", path.display());
    }
    let actual = compute_file_sha256_hex(path)?;
    if !actual.eq_ignore_ascii_case(expected_sha256.trim()) {
        anyhow::bail!(
            "`{label}` binary digest changed between resolution and execution at `{}` (expected {expected_sha256}, got {actual}; fail-closed TOCTOU guard)",
            path.display()
        );
    }
    Ok(())
}

/// Re-verify a previously resolved `con-leche` binary's SHA-256 right before execution
/// (TOCTOU guard against swapping the executable between resolution and exec).
pub fn verify_resolved_con_leche_binary(path: &Path, expected_sha256: &str) -> Result<()> {
    verify_resolved_binary("con-leche", path, expected_sha256)
}

/// Classify a `ConLecheRunReport` under `prov`:
/// - `Accepted` (exit 0) -> `Ok(Accepted)`
/// - `Rejected` (exit 1) -> ALWAYS `Err` (never falls back, even under `auto`!)
/// - `Declined` (exit 2) -> `Ok(FallbackToStandard)` ONLY when `requested_engine == Auto`,
///   otherwise hard `Err` (never `Accepted`).
pub fn evaluate_con_leche_outcome(
    prov: &KernelProvenance,
    report: ConLecheRunReport,
    context: &str,
) -> Result<ConLecheExecutionOutcome> {
    match report.verdict {
        ConLecheVerdict::Accepted => Ok(ConLecheExecutionOutcome::Accepted(report)),
        ConLecheVerdict::Rejected => anyhow::bail!(
            "`con-leche --verified` rejected {} (exit 1): {}",
            context,
            report.stderr.trim()
        ),
        ConLecheVerdict::Declined => {
            if prov.requested_engine == KernelEngineSelection::Auto {
                let reason = format!(
                    "con-leche declined {} (exit 2 / unsupported); falling back to standard Lean kernel: {}",
                    context,
                    report.stderr.trim()
                );
                let downgraded = prov.downgrade_to_standard(reason);
                Ok(ConLecheExecutionOutcome::FallbackToStandard { report, downgraded })
            } else {
                anyhow::bail!(
                    "`con-leche --verified` declined {} (exit 2): {}",
                    context,
                    report.stderr.trim()
                )
            }
        }
    }
}

/// Execute `con-leche --olean` using the binary path & SHA-256 pinned in `prov` (never
/// re-discovering the binary at exec time), verifying the digest immediately prior to spawn.
pub fn verify_and_run_con_leche_olean(
    prov: &KernelProvenance,
    search_paths: &[PathBuf],
    root_modules: &[String],
    constants: &[String],
    requested_jobs: Option<usize>,
    scratch_tmpdir: Option<&Path>,
    context: &str,
) -> Result<ConLecheExecutionOutcome> {
    let bin_path = prov.con_leche_bin_path.as_deref().ok_or_else(|| {
        anyhow::anyhow!(
            "Kernel provenance invariant violated: `{}` resolved without `con_leche_bin_path` (fail-closed TOCTOU guard)",
            prov.kernel_engine.as_str()
        )
    })?;
    let expected_digest = prov.con_leche_bin_digest.as_deref().ok_or_else(|| {
        anyhow::anyhow!(
            "Kernel provenance invariant violated: `{}` resolved without `con_leche_bin_digest` (fail-closed TOCTOU guard)",
            prov.kernel_engine.as_str()
        )
    })?;
    verify_resolved_con_leche_binary(bin_path, expected_digest)?;
    let report = verify_olean_modules_with_con_leche(
        bin_path,
        search_paths,
        root_modules,
        constants,
        requested_jobs,
        scratch_tmpdir,
    )?;
    evaluate_con_leche_outcome(prov, report, context)
}

fn check_alien_workspace_boundary(bin: &Path, workspace_root: Option<&Path>) -> std::result::Result<(), String> {
    let canon_bin = bin.canonicalize().map_err(|e| format!("failed to canonicalize alien binary `{}`: {e}", bin.display()))?;
    if let Some(proj) = workspace_root {
        let canon_proj = proj.canonicalize().map_err(|e| format!("failed to canonicalize workspace `{}`: {e}", proj.display()))?;
        let ws = canon_proj.ancestors().find(|p| p.join(".git").exists()).unwrap_or(&canon_proj);
        if canon_bin.starts_with(ws) || canon_bin.starts_with(&canon_proj) {
            return Err(format!("alien binary `{}` is inside workspace `{}` (workspace-boundary refusal)", canon_bin.display(), ws.display()));
        }
    }
    if let Some(git_anc) = canon_bin.ancestors().find(|p| p.join(".git").exists()) {
        return Err(format!("alien binary `{}` is inside `.git` checkout `{}` (workspace-boundary refusal)", canon_bin.display(), git_anc.display()));
    }
    Ok(())
}

fn find_on_path(names: &[&str]) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .flat_map(|dir| names.iter().map(move |n| dir.join(n)))
        .find(|c| is_executable_file(c))
        .map(|c| c.canonicalize().unwrap_or(c))
}

pub fn discover_alien_binary_with_bin_env(alien_bin_env: Option<&OsStr>) -> Result<PathBuf> {
    if let Some(raw) = alien_bin_env.and_then(OsStr::to_str).map(str::trim).filter(|s| !s.is_empty()) {
        let p = PathBuf::from(raw);
        anyhow::ensure!(is_executable_file(&p), "`{ALIEN_BIN_ENV}` points to missing or non-executable `alien` binary: `{}`", p.display());
        return Ok(p.canonicalize().unwrap_or(p));
    }
    find_on_path(&["alien"]).ok_or_else(|| {
        anyhow::anyhow!("Optional `alien` kernel binary not found (set `{ALIEN_BIN_ENV}` or install `alien` at rev `{PINNED_ALIEN_REV}`)")
    })
}

fn probe_alien_details_with_policy_env(
    requested: KernelEngineSelection,
    workspace_root: Option<&Path>,
    alien_bin_env: Option<&OsStr>,
    alien_sha256_env: Option<&OsStr>,
) -> std::result::Result<ProbedConLeche, String> {
    if !matches!(requested, KernelEngineSelection::Alien | KernelEngineSelection::BothAlien) {
        return Err("alien probing skipped".to_string());
    }
    let bin = discover_alien_binary_with_bin_env(alien_bin_env).map_err(|e| e.to_string())?;
    check_alien_workspace_boundary(&bin, workspace_root)?;
    let bin_digest = compute_file_sha256_hex(&bin).map_err(|e| e.to_string())?;
    if let Some(raw_os) = alien_sha256_env {
        let raw = raw_os.to_str().ok_or_else(|| format!("`{ALIEN_SHA256_ENV}` is non-UTF-8 (fail-closed)"))?;
        let allowed = parse_allowlist_sha256s_for(ALIEN_SHA256_ENV, raw)?;
        let lower = bin_digest.to_ascii_lowercase();
        if !allowed.contains(&lower) {
            return Err(format!("alien binary SHA-256 `{lower}` is not in `{ALIEN_SHA256_ENV}` allowlist"));
        }
    }
    Ok(ProbedConLeche { rev: PINNED_ALIEN_REV.to_string(), binary_path: bin, bin_digest })
}

pub fn verify_resolved_alien_binary(path: &Path, expected_sha256: &str) -> Result<()> {
    verify_resolved_binary("alien", path, expected_sha256)
}

pub fn verify_ndjson_with_alien(binary_path: &Path, ndjson_file: &Path, scratch_tmpdir: Option<&Path>) -> Result<String> {
    anyhow::ensure!(is_executable_file(binary_path), "`alien` binary is missing or not executable: `{}`", binary_path.display());
    anyhow::ensure!(ndjson_file.is_file(), "`alien` NDJSON file does not exist: `{}`", ndjson_file.display());
    let mut cmd = Command::new(binary_path);
    if let Some(ref td) = resolve_scratch_tmpdir(scratch_tmpdir) { cmd.env("TMPDIR", td); }
    cmd.arg(ndjson_file);
    let out = output_with_etxtbsy_retry(&mut cmd).with_context(|| format!("Failed to spawn `alien` binary `{}`", binary_path.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
    if !out.status.success() { crate::shm_cache::record_child_exit_status(out.status); }
    #[cfg(unix)]
    if let Some(sig) = std::os::unix::process::ExitStatusExt::signal(&out.status) {
        anyhow::bail!("`alien` terminated by signal {sig} (fail-closed): {stderr}");
    }
    match out.status.code() {
        Some(0) => Ok(stdout),
        Some(1) => anyhow::bail!("`alien` rejected NDJSON (exit 1): {stderr}"),
        Some(2) => anyhow::bail!("`alien` declined unsupported feature (exit 2, fail-closed): {stderr}"),
        Some(3) => anyhow::bail!("`alien` fatal error (exit 3, fail-closed): {stderr}"),
        Some(64) => anyhow::bail!("`alien` usage error (exit 64, fail-closed): {stderr}"),
        c => anyhow::bail!("`alien` failed (exit {c:?}, fail-closed): {stderr}"),
    }
}

pub fn verify_and_run_alien_ndjson(prov: &KernelProvenance, ndjson_file: &Path, scratch_tmpdir: Option<&Path>, context: &str) -> Result<String> {
    let bin = prov.alien_bin_path.as_deref().ok_or_else(|| anyhow::anyhow!("`{}` resolved without `alien_bin_path`", prov.kernel_engine.as_str()))?;
    let dig = prov.alien_bin_digest.as_deref().ok_or_else(|| anyhow::anyhow!("`{}` resolved without `alien_bin_digest`", prov.kernel_engine.as_str()))?;
    verify_resolved_alien_binary(bin, dig)?;
    verify_ndjson_with_alien(bin, ndjson_file, scratch_tmpdir).with_context(|| format!("`alien` kernel verification failed for {context}"))
}

const LEAN_EXPORT_CACHE_SUBDIR: &str = "leanexport-ndjson-cache-v1";

fn resolve_leanexport_cache_dir(scratch_tmpdir: Option<&Path>) -> Option<PathBuf> {
    let base = if let Some(d) = scratch_tmpdir {
        d.join(LEAN_EXPORT_CACHE_SUBDIR)
    } else if let Some(home) = std::env::var_os("TURBO_LEAN_HOME")
        .and_then(|v| v.into_string().ok()).map(|s| s.trim().to_string()).filter(|s| !s.is_empty())
    {
        PathBuf::from(home).join(LEAN_EXPORT_CACHE_SUBDIR)
    } else {
        #[cfg(unix)]
        let tag = unsafe { libc::geteuid() };
        #[cfg(not(unix))]
        let tag = 0u32;
        resolve_scratch_tmpdir(None).unwrap_or_else(std::env::temp_dir)
            .join(format!("turbo-lean-{LEAN_EXPORT_CACHE_SUBDIR}-{tag}"))
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt};
        std::fs::DirBuilder::new().recursive(true).mode(0o700).create(&base).ok()?;
        let meta = std::fs::symlink_metadata(&base).ok()?;
        if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != unsafe { libc::geteuid() } || (meta.mode() & 0o077) != 0 {
            return None;
        }
    }
    #[cfg(not(unix))]
    std::fs::create_dir_all(&base).ok()?;
    Some(base)
}

fn open_cached_file_nofollow(path: &Path) -> Option<std::fs::File> {
    let mut opts = std::fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    { use std::os::unix::fs::OpenOptionsExt; opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK); }
    let file = opts.open(path).ok()?;
    file.metadata().ok()?.is_file().then_some(file)
}

fn hash_file_blake3(path: &Path) -> Result<blake3::Hash> {
    let mut file = std::fs::File::open(path).with_context(|| format!("Failed to open `{}`", path.display()))?;
    let mut hasher = blake3::Hasher::new();
    hasher.update_reader(&mut file).with_context(|| format!("Failed to hash `{}`", path.display()))?;
    Ok(hasher.finalize())
}

fn is_olean_artifact(name: &str) -> bool {
    name.ends_with(".olean") || name.ends_with(".olean.server") || name.ends_with(".olean.private")
}

fn collect_olean_digests(search_paths: &[PathBuf], roots: &[String]) -> Result<Vec<(String, blake3::Hash)>> {
    let mut winning: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut packages = BTreeMap::new();
    for (index, root) in search_paths.iter().enumerate() {
        anyhow::ensure!(root.to_str().is_some() && root.is_dir(), "invalid LEAN_PATH entry: {root:?}");
        let root_meta = std::fs::metadata(root)?;
        #[cfg(unix)]
        let mut visited: BTreeSet<(u64, u64)> = { use std::os::unix::fs::MetadataExt; BTreeSet::from([(root_meta.dev(), root_meta.ino())]) };
        #[cfg(not(unix))]
        let mut visited: BTreeSet<PathBuf> = { let _ = root_meta; BTreeSet::from([root.canonicalize().unwrap_or_else(|_| root.clone())]) };
        let mut stack = vec![(root.clone(), String::new())];
        while let Some((dir, prefix)) = stack.pop() {
            for entry_res in std::fs::read_dir(&dir).with_context(|| format!("Failed to read `.olean` dir `{}`", dir.display()))? {
                let entry = entry_res.with_context(|| format!("Failed to read entry in `{}`", dir.display()))?;
                let name = entry.file_name().into_string().map_err(|bad| anyhow::anyhow!("non-UTF8 LEAN_PATH child: {bad:?}"))?;
                let path = entry.path();
                let rel = if prefix.is_empty() { name.clone() } else { format!("{prefix}/{name}") };
                let ft = entry.file_type().with_context(|| format!("Failed to inspect `{}`", path.display()))?;
                let meta_opt = if ft.is_symlink() {
                    match std::fs::metadata(&path) {
                        Ok(m) => Some(m),
                        Err(e) => return Err(e).with_context(|| format!("Failed to stat symlink `{}`", path.display())),
                    }
                } else { None };
                let directory = ft.is_dir() || meta_opt.as_ref().is_some_and(|m| m.is_dir());
                if prefix.is_empty() {
                    let package = if directory { Some(name.as_str()) } else if let Some(pkg) = name.strip_suffix(".olean") {
                        Some(pkg)
                    } else if is_olean_artifact(&name) {
                        let base = name.rsplit_once('.').unwrap().0;
                        if !root.join(base).is_file() { continue; }
                        base.strip_suffix(".olean")
                    } else { None };
                    if let Some(pkg) = package {
                        if *packages.entry(pkg.to_owned()).or_insert(index) != index { continue; }
                    }
                }
                if directory {
                    let meta = match meta_opt {
                        Some(m) => m,
                        None => std::fs::metadata(&path).with_context(|| format!("Failed to stat dir `{}`", path.display()))?,
                    };
                    #[cfg(unix)]
                    let fresh = { use std::os::unix::fs::MetadataExt; visited.insert((meta.dev(), meta.ino())) };
                    #[cfg(not(unix))]
                    let fresh = { let _ = meta; visited.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) };
                    anyhow::ensure!(fresh, "ambiguous or cyclic directory alias: {path:?}");
                    stack.push((path, rel));
                } else if (ft.is_file() || meta_opt.as_ref().is_some_and(|m| m.is_file())) && is_olean_artifact(&name) {
                    winning.insert(rel, path);
                } else if is_olean_artifact(&name) {
                    anyhow::bail!("invalid olean artifact: {path:?}");
                }
            }
        }
    }
    for module in roots {
        let rel = format!("{}.olean", module.replace('.', "/"));
        anyhow::ensure!(!module.split('.').any(str::is_empty) && !module.contains(['/', '\\']) && !module.starts_with('-') && winning.contains_key(&rel),
            "unresolved alien root module {module:?}");
    }
    let items: Vec<(String, PathBuf)> = winning.into_iter().collect();
    if items.len() < 32 {
        return items.into_iter().map(|(rel, p)| Ok((rel, hash_file_blake3(&p)?))).collect();
    }
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).clamp(1, 8);
    let mut out = Vec::with_capacity(items.len());
    std::thread::scope(|s| -> Result<()> {
        let handles: Vec<_> = items.chunks(items.len().div_ceil(threads)).map(|chunk| {
            s.spawn(move || chunk.iter().map(|(rel, p)| Ok((rel.clone(), hash_file_blake3(p)?))).collect::<Result<Vec<_>>>())
        }).collect();
        for h in handles {
            out.extend(h.join().map_err(|_| anyhow::anyhow!("`.olean` BLAKE3 hashing thread panicked"))??);
        }
        Ok(())
    })?;
    Ok(out)
}

fn resolved_closure_digest(olean_digests: &[(String, blake3::Hash)]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-olean-closure-v1\n");
    h.update(&(olean_digests.len() as u64).to_le_bytes());
    for (rel, dig) in olean_digests {
        h.update(&(rel.len() as u64).to_le_bytes());
        h.update(rel.as_bytes());
        h.update(dig.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn parse_leanexport_collision(stderr: &str) -> Option<(Option<String>, Option<String>)> {
    if !stderr.contains("environment already contains") { return None; }
    let importing = stderr.find("import ").and_then(|s| {
        let rest = &stderr[s + "import ".len()..];
        let name = rest[..rest.find(" failed")?].trim();
        (!name.is_empty()).then(|| name.to_string())
    });
    let existing = stderr.find(" from ").and_then(|s| {
        let tok = stderr[s + " from ".len()..].split_whitespace().next()?
            .trim_matches(|c: char| matches!(c, '\'' | '"' | '.' | ',' | ':' | ';'));
        (!tok.is_empty()).then(|| tok.to_string())
    });
    Some((importing, existing))
}

fn split_colliding_roots(roots: &[String], importing: Option<&str>, existing: Option<&str>) -> Option<(Vec<String>, Vec<String>)> {
    if roots.len() <= 1 { return None; }
    for cand in [importing, existing].into_iter().flatten() {
        if roots.iter().any(|r| r == cand) {
            let rest: Vec<String> = roots.iter().filter(|r| r.as_str() != cand).cloned().collect();
            if !rest.is_empty() { return Some((rest, vec![cand.to_string()])); }
        }
    }
    let mid = roots.len() / 2;
    Some((roots[..mid].to_vec(), roots[mid..].to_vec()))
}

pub const ALIEN_EXPORT_FORMAT: &str = "lean4export-ndjson-v1";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportProvenance {
    pub exporter_digest: String,
    pub resolved_closure_digest: String,
    pub ndjson_digest: String,
    pub partition_count: usize,
}

struct ExportedNdjson { path: PathBuf }
impl Drop for ExportedNdjson {
    fn drop(&mut self) { let _ = std::fs::remove_file(&self.path); }
}

enum LeanExportFailure {
    Collision { importing: Option<String>, existing: Option<String>, stderr: String },
    Fatal(anyhow::Error),
}

struct AlienExportCtx<'a> {
    prov: &'a KernelProvenance,
    exporter: &'a Path,
    exporter_sha256: &'a str,
    joined_sp: &'a OsStr,
    closure_digest: &'a str,
    paths_digest: blake3::Hash,
    auth_key: Option<[u8; 32]>,
    cache_dir: Option<&'a Path>,
    tmp_dir: &'a Path,
    scratch_tmpdir: Option<&'a Path>,
    context: &'a str,
}

fn next_export_tmp_path(dir: &Path, suffix: &str) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    dir.join(format!(".turbo_alien_{}_{}_{}.{suffix}", std::process::id(), nanos, SEQ.fetch_add(1, Ordering::Relaxed)))
}

fn open_private_tmp_file(path: &Path) -> std::io::Result<std::fs::File> {
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    { use std::os::unix::fs::OpenOptionsExt; opts.mode(0o600); }
    opts.open(path)
}

fn stream_leanexport_to_file(ctx: &AlienExportCtx<'_>, roots: &[String]) -> std::result::Result<ExportedNdjson, LeanExportFailure> {
    let tmp_path = next_export_tmp_path(ctx.tmp_dir, "ndjson.tmp");
    let tmp_file = open_private_tmp_file(&tmp_path)
        .map_err(|e| LeanExportFailure::Fatal(anyhow::anyhow!("Failed to create temp NDJSON `{}`: {e}", tmp_path.display())))?;
    let mut cmd = Command::new(ctx.exporter);
    cmd.env("LEAN_PATH", ctx.joined_sp).args(roots.iter().map(|m| m.trim()))
        .stdin(Stdio::null()).stdout(Stdio::from(tmp_file)).stderr(Stdio::piped());
    let out = spawn_with_etxtbsy_retry(&mut cmd)
        .and_then(|c| c.wait_with_output())
        .map_err(|e| { let _ = std::fs::remove_file(&tmp_path); LeanExportFailure::Fatal(anyhow::anyhow!("Failed running `{}`: {e}", ctx.exporter.display())) })?;
    if !out.status.success() {
        let _ = std::fs::remove_file(&tmp_path);
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        return Err(match parse_leanexport_collision(&stderr) {
            Some((importing, existing)) => LeanExportFailure::Collision { importing, existing, stderr },
            None => LeanExportFailure::Fatal(anyhow::anyhow!("`leanexport` failed for {}: {stderr}", ctx.context)),
        });
    }
    Ok(ExportedNdjson { path: tmp_path })
}

fn load_cached_partitions(path: &Path, expected_roots: &[String], secret: &[u8; 32], key: &str) -> Option<Vec<Vec<String>>> {
    use hmac::Mac;
    let file = open_cached_file_nofollow(path)?;
    let (parts, tag): (Vec<Vec<String>>, [u8; 32]) = serde_json::from_reader(file.take(16 << 20)).ok()?;
    let mut mac = export_mac(secret, key, "partitions:");
    mac.update(&serde_json::to_vec(&parts).ok()?);
    mac.verify_slice(&tag).ok()?;
    if parts.len() <= 1 || parts.iter().any(|g| g.is_empty() || g.len() >= expected_roots.len()) {
        return None;
    }
    let mut flat: Vec<String> = Vec::with_capacity(expected_roots.len());
    for g in &parts {
        let mut uniq = g.clone();
        uniq.sort();
        uniq.dedup();
        if uniq.len() != g.len() { return None; }
        flat.extend(g.iter().cloned());
    }
    if flat.len() != expected_roots.len() { return None; }
    flat.sort();
    (flat == expected_roots).then_some(parts)
}

fn persist_cached_partitions(cache_dir: &Path, key: &str, parts: &[Vec<String>], secret: &[u8; 32]) {
    use hmac::Mac;
    let mut mac = export_mac(secret, key, "partitions:");
    mac.update(&serde_json::to_vec(parts).unwrap());
    let tag: [u8; 32] = mac.finalize().into_bytes().into();
    let Ok(bytes) = serde_json::to_vec(&(parts, tag)) else { return };
    let tmp = next_export_tmp_path(cache_dir, "partitions.tmp");
    if let Ok(mut f) = open_private_tmp_file(&tmp) {
        use std::io::Write;
        if f.write_all(&bytes).is_ok() {
            drop(f);
            if std::fs::rename(&tmp, cache_dir.join(format!("{key}.partitions.json"))).is_ok() { return; }
        }
    }
    let _ = std::fs::remove_file(&tmp);
}

type AlienResult = (String, Vec<Vec<String>>, Vec<String>);

fn export_mac(secret: &[u8; 32], key: &str, digest: &str) -> hmac::Hmac<Sha256> {
    use hmac::Mac;
    let mut mac = hmac::Hmac::<Sha256>::new_from_slice(secret).unwrap();
    mac.update(b"turbo-lean/alien-export/v2\0");
    mac.update(key.as_bytes());
    mac.update(digest.as_bytes());
    mac
}

/// A missing entry is a miss. An existing entry without a valid sidecar is a hard error.
fn authenticated_copy(cached: &Path, tmp_dir: &Path, secret: &[u8; 32], key: &str) -> Result<(ExportedNdjson, String)> {
    use hmac::Mac;
    let manifest = open_cached_file_nofollow(&cached.with_extension("manifest")).context("missing manifest")?;
    anyhow::ensure!(manifest.metadata()?.len() <= 4096, "oversized export manifest");
    let (signed_key, digest, tag): (String, String, [u8; 32]) = serde_json::from_reader(manifest.take(4096))?;
    anyhow::ensure!(signed_key == key, "wrong export key");
    export_mac(secret, key, &digest).verify_slice(&tag).map_err(|_| anyhow::anyhow!("bad export MAC"))?;
    let mut source = open_cached_file_nofollow(cached).context("invalid export file")?;
    let path = next_export_tmp_path(tmp_dir, "ndjson");
    let mut file = open_private_tmp_file(&path)?;
    let snapshot = ExportedNdjson { path };
    anyhow::ensure!(std::io::copy(&mut source, &mut file)? > 0, "empty export");
    anyhow::ensure!(hash_file_blake3(&snapshot.path)?.to_hex().as_str() == digest, "export digest mismatch");
    Ok((snapshot, digest))
}

fn publish_export(cached: &Path, source: &Path, secret: &[u8; 32], key: &str, digest: &str) -> Result<()> {
    use hmac::Mac;
    let tag: [u8; 32] = export_mac(secret, key, digest).finalize().into_bytes().into();
    let dir = cached.parent().unwrap();
    let path = next_export_tmp_path(dir, "manifest");
    let file = open_private_tmp_file(&path)?;
    let manifest = ExportedNdjson { path };
    serde_json::to_writer(file, &(key, digest, tag))?;
    let path = next_export_tmp_path(dir, "ndjson.tmp");
    let mut file = open_private_tmp_file(&path)?;
    let data = ExportedNdjson { path };
    std::io::copy(&mut std::fs::File::open(source)?, &mut file)?;
    std::fs::rename(&manifest.path, cached.with_extension("manifest"))?;
    std::fs::rename(&data.path, cached)?;
    Ok(())
}

fn export_and_verify_roots_with_alien(ctx: &AlienExportCtx<'_>, roots: &[String]) -> Result<AlienResult> {
    let key = blake3::hash(&serde_json::to_vec(&(ALIEN_EXPORT_FORMAT, ctx.exporter_sha256, roots,
        ctx.paths_digest.as_bytes(), ctx.closure_digest))?).to_hex().to_string();
    let cache_ndjson = ctx.cache_dir.map(|d| d.join(format!("{key}.ndjson")));
    let cache = cache_ndjson.as_deref().zip(ctx.auth_key.as_ref());
    if let Some((cached, secret)) = cache {
        if cached.try_exists()? {
            let (snapshot, digest) = authenticated_copy(cached, ctx.tmp_dir, secret, &key).context("alien cache authentication failed")?;
            return Ok((verify_and_run_alien_ndjson(ctx.prov, &snapshot.path, ctx.scratch_tmpdir, ctx.context)?, vec![roots.to_vec()], vec![digest]));
        }
        if roots.len() > 1 {
            let plan = cached.with_extension("partitions.json");
            if let Some(parts) = load_cached_partitions(&plan, roots, secret, &key) {
                return run_partitioned_alien_groups(ctx, &parts);
            }
        }
    }
    match stream_leanexport_to_file(ctx, roots) {
        Ok(ndjson) => {
            anyhow::ensure!(ndjson.path.metadata()?.len() > 0, "empty alien export");
            let digest = hash_file_blake3(&ndjson.path)?.to_hex().to_string();
            let out = verify_and_run_alien_ndjson(ctx.prov, &ndjson.path, ctx.scratch_tmpdir, ctx.context)?;
            if let Some((cached, secret)) = cache { publish_export(cached, &ndjson.path, secret, &key, &digest)?; }
            Ok((out, vec![roots.to_vec()], vec![digest]))
        }
        Err(LeanExportFailure::Collision { importing, existing, stderr }) => {
            let Some((left, right)) = split_colliding_roots(roots, importing.as_deref(), existing.as_deref()) else {
                anyhow::bail!("`leanexport` failed for {}: {stderr}", ctx.context);
            };
            let (out, leaf_parts, digests) = run_partitioned_alien_groups(ctx, &[left, right])?;
            if let Some((dir, secret)) = ctx.cache_dir.zip(ctx.auth_key.as_ref()) {
                persist_cached_partitions(dir, &key, &leaf_parts, secret);
            }
            Ok((out, leaf_parts, digests))
        }
        Err(LeanExportFailure::Fatal(e)) => Err(e),
    }
}

fn run_partitioned_alien_groups(ctx: &AlienExportCtx<'_>, groups: &[Vec<String>]) -> Result<AlienResult> {
    let mut digests = Vec::new();
    let mut outputs = Vec::with_capacity(groups.len());
    let mut leaf_parts = Vec::new();
    std::thread::scope(|s| -> Result<()> {
        let handles: Vec<_> = groups.iter().map(|g| s.spawn(move || export_and_verify_roots_with_alien(ctx, g))).collect();
        for h in handles {
            let (out, parts, hashes) = h.join().map_err(|_| anyhow::anyhow!("`alien` partition verification thread panicked"))??;
            digests.extend(hashes);
            if !out.is_empty() { outputs.push(out); }
            leaf_parts.extend(parts);
        }
        Ok(())
    })?;
    Ok((outputs.join("\n"), leaf_parts, digests))
}

pub fn verify_and_run_alien_olean(
    prov: &mut KernelProvenance,
    workspace_root: Option<&Path>,
    search_paths: &[PathBuf],
    root_modules: &[String],
    scratch_tmpdir: Option<&Path>,
    context: &str,
) -> Result<String> {
    prov.export = None;
    let mut roots: Vec<String> = root_modules.iter().map(|m| m.trim().to_string()).collect();
    roots.sort();
    roots.dedup();
    anyhow::ensure!(!roots.is_empty(), "`alien` verification requires at least one root module");
    let exporter = std::env::var_os(LEAN_EXPORT_BIN_ENV)
        .and_then(|v| v.into_string().ok()).map(|s| s.trim().to_string()).filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .map(|p| { anyhow::ensure!(is_executable_file(&p), "`{LEAN_EXPORT_BIN_ENV}` not executable: `{}`", p.display()); Ok(p.canonicalize().unwrap_or(p)) })
        .transpose()?
        .or_else(|| find_on_path(&["lean4export", "leanexport"]))
        .ok_or_else(|| anyhow::anyhow!("`leanexport` (`lean4export`) binary not found (set `{LEAN_EXPORT_BIN_ENV}` or install on PATH)"))?;
    check_alien_workspace_boundary(&exporter, workspace_root).map_err(|e| anyhow::anyhow!("`leanexport` refused: {e}"))?;
    let exporter_sha256 = compute_file_sha256_hex(&exporter)?;
    let joined_sp = std::env::join_paths(search_paths).context("Failed to join `LEAN_PATH` for `leanexport`")?;
    let closure_digest = resolved_closure_digest(&collect_olean_digests(search_paths, &roots)?);
    let auth_key = crate::db::export_auth_key(workspace_root);
    let cache_dir = auth_key.and_then(|_| resolve_leanexport_cache_dir(scratch_tmpdir));
    let tmp_dir = resolve_scratch_tmpdir(scratch_tmpdir).unwrap_or_else(std::env::temp_dir);
    let ctx = AlienExportCtx {
        prov, exporter: &exporter, exporter_sha256: &exporter_sha256, joined_sp: &joined_sp,
        closure_digest: &closure_digest, paths_digest: blake3::hash(joined_sp.as_encoded_bytes()), auth_key,
        cache_dir: cache_dir.as_deref(), tmp_dir: &tmp_dir,
        scratch_tmpdir, context,
    };
    let (output, parts, digests) = export_and_verify_roots_with_alien(&ctx, &roots)?;
    let ndjson_digest = if digests.len() == 1 { digests[0].clone() } else {
        blake3::hash(&serde_json::to_vec(&(&parts, digests))?).to_hex().to_string()
    };
    prov.export = Some(ExportProvenance { exporter_digest: exporter_sha256,
        resolved_closure_digest: closure_digest, ndjson_digest, partition_count: parts.len() });
    Ok(output)
}


/// A single compiled-import compiler-simplification (`@[csimp]` / `local csimp`) observation,
/// read from a module's public signature extension entries.
///
/// `scope` is `None` for a global `@[csimp]` entry and `Some(namespace)` for a `local csimp`
/// replacement scoped to a namespace, so a scoped replacement that leaks into the compiled cone is
/// never confused with its global twin.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CompiledCsimpObservation {
    pub theorem: String,
    pub from: String,
    pub to: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<String>,
}

/// The `csimp` posture of one compiled module: the modules it imports (as observed in its public
/// signature) plus the replacement entries its own module data exports.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledModuleCsimpObservation {
    #[serde(default)]
    pub imports: Vec<String>,
    #[serde(default)]
    pub entries: Vec<CompiledCsimpObservation>,
}

/// Deterministic transitive compiled-import `csimp` posture for one root module.
///
/// `modules` is the root plus every module reachable through the transitively exported import
/// closure, keyed by canonical module name, in `BTreeMap` order. `digest` is the canonical BLAKE3
/// posture digest produced by [`compute_transitive_csimp_posture_digest`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TransitiveCsimpPosture {
    pub root: String,
    pub modules: BTreeMap<String, Vec<CompiledCsimpObservation>>,
    pub digest: String,
}

impl TransitiveCsimpPosture {
    /// Number of `@[csimp]` / `local csimp` replacement entries anywhere in the reachable closure.
    pub fn entry_count(&self) -> usize {
        self.modules.values().map(|e| e.len()).sum()
    }

    /// Every observation in the closure, as `(module, observation)`, in canonical order.
    pub fn flattened(&self) -> Vec<(String, CompiledCsimpObservation)> {
        self.modules
            .iter()
            .flat_map(|(m, entries)| entries.iter().map(move |e| (m.clone(), e.clone())))
            .collect()
    }
}

/// Walk the transitively exported compiled-import closure of `root_module` and collect each
/// module's `@[csimp]` / `local csimp` entries.
///
/// `read` resolves one module name to its public-signature observation, returning `Ok(None)` when
/// the module cannot be resolved. Resolution never trusts the caller's iteration order: modules are
/// visited in sorted order and the result is independent of the order `read` answers them in, so
/// two scanners over the same graph always produce the same posture and digest. Any unresolvable
/// module in the closure, including the root, fails closed.
pub fn scan_transitive_csimp_posture<F>(
    root_module: &str,
    mut read: F,
) -> Result<TransitiveCsimpPosture>
where
    F: FnMut(&str) -> Result<Option<CompiledModuleCsimpObservation>>,
{
    let root = root_module.trim();
    anyhow::ensure!(
        !root.is_empty(),
        "Cannot scan the transitive compiled-import csimp posture of an empty root module name"
    );
    let mut modules: BTreeMap<String, Vec<CompiledCsimpObservation>> = BTreeMap::new();
    let mut frontier: BTreeSet<String> = BTreeSet::new();
    frontier.insert(root.to_string());
    while let Some(module) = frontier.pop_first() {
        if modules.contains_key(&module) {
            continue;
        }
        let observation = read(&module).with_context(|| {
            format!("Failed to read the compiled csimp posture of module `{module}`")
        })?;
        let Some(observation) = observation else {
            anyhow::bail!(
                "[TurboLean.KernelGate] transitive compiled-import csimp scan of `{root}` \
                 could not resolve module `{module}`: fail-closed"
            );
        };
        let mut entries = observation.entries;
        entries.sort();
        entries.dedup();
        for import in &observation.imports {
            let import = canonical_exported_import_module(import).with_context(|| {
                format!(
                    "[TurboLean.KernelGate] transitive compiled-import csimp scan of `{root}` \
                     rejected import `{import}` recorded by module `{module}`"
                )
            })?;
            if !modules.contains_key(import) {
                frontier.insert(import.to_string());
            }
        }
        modules.insert(module, entries);
    }
    let digest = compute_transitive_csimp_posture_digest(root, &modules);
    Ok(TransitiveCsimpPosture {
        root: root.to_string(),
        modules,
        digest,
    })
}

/// Canonical BLAKE3 digest of a root module's transitive `csimp` posture.
///
/// The digest is length-prefixed and content-bound: it covers the root module name and, for every
/// reachable module in sorted order, the module name and its sorted, de-duplicated
/// `(theorem, from, to, scope)` observations. Insertion order and duplicate observations therefore
/// never move the digest, while any change of name, scope, or replacement pair does.
pub fn compute_transitive_csimp_posture_digest(
    root_module: &str,
    modules: &BTreeMap<String, Vec<CompiledCsimpObservation>>,
) -> String {
    fn field(h: &mut blake3::Hasher, s: &str) {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-transitive-csimp-posture-v1\n");
    field(&mut h, "root");
    field(&mut h, root_module.trim());
    for (module, entries) in modules {
        field(&mut h, "module");
        field(&mut h, module);
        let unique: BTreeSet<&CompiledCsimpObservation> = entries.iter().collect();
        h.update(&(unique.len() as u64).to_le_bytes());
        for entry in unique {
            field(&mut h, "entry");
            field(&mut h, &entry.theorem);
            field(&mut h, &entry.from);
            field(&mut h, &entry.to);
            match entry.scope.as_deref() {
                None => field(&mut h, "global"),
                Some(scope) => {
                    field(&mut h, "scoped");
                    field(&mut h, scope);
                }
            }
        }
    }
    h.finalize().to_hex().to_string()
}

/// The zero-config `csimp` import-policy decision over one transitive compiled-import posture,
/// resolved before any expensive audit/build work (`#411`/`#412`, roadmap P9).
///
/// Lean and Lake trust proven `@[csimp]` theorems from imported modules (they only redirect
/// compiled code, and the kernel audit still covers the compiled result), so entries owned by a
/// dependency module are auto-allowed without any manual flag. Entries owned by the project
/// itself keep the manual gate: they must be covered by the configured `[csimp] allow`
/// allowlist or the policy fails closed before expensive work.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CsimpImportPolicyDecision {
    /// `@[csimp]` theorems auto-allowed because their owner module is an imported dependency
    /// module (not project-owned), sorted and de-duplicated.
    pub imported_allow: Vec<String>,
    /// `(owner module, theorem)` pairs owned by project modules that the configured allowlist
    /// does not cover, sorted and de-duplicated.
    pub requires_explicit_allow: Vec<(String, String)>,
}

impl CsimpImportPolicyDecision {
    /// Whether the zero-config default plus the configured allowlist already satisfy the policy,
    /// so the run can proceed without a manual `[csimp] allow` entry.
    pub fn is_zero_config_satisfied(&self) -> bool {
        self.requires_explicit_allow.is_empty()
    }
}

/// Strip Lean's `_private.<module>.<idx>.` prefix to obtain the user-facing declaration name,
/// mirroring `Lean.privateToUserName` in `ZygoteWorker.lean`.
fn private_csimp_user_name(name: &str) -> Option<&str> {
    let rest = name.strip_prefix("_private.")?;
    let mut offset = 0usize;
    for seg in rest.split('.') {
        let next_offset = offset + seg.len();
        if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
            if next_offset < rest.len() {
                return Some(&rest[next_offset + 1..]);
            }
            return None;
        }
        offset = next_offset + 1;
    }
    None
}

/// Whether a configured `[csimp] allow` pattern admits `theorem`, with the same `*`-glob
/// semantics as the zygote worker's `nameMatchesPolicy` (matching either the raw kernel name or
/// `Lean.privateToUserName`).
pub fn csimp_pattern_allows(configured_allow: &[String], theorem: &str) -> bool {
    let user_name = private_csimp_user_name(theorem);
    configured_allow.iter().any(|p| {
        let pat = p.trim();
        crate::splitter::glob_match(pat, theorem)
            || user_name.is_some_and(|u| crate::splitter::glob_match(pat, u))
    })
}

/// Decide the zero-config `csimp` import policy for `entries` — `(owner module, theorem name)`
/// pairs observed in a module's transitive compiled-import cone.
///
/// An entry whose owner module is not in `owned_modules` (the project's own module names) is
/// auto-allowed; an entry owned by a project module must already be admitted by
/// `configured_allow` to keep the manual gate for the project's own replacements.
pub fn decide_csimp_import_policy(
    owned_modules: &BTreeSet<String>,
    entries: &[(String, String)],
    configured_allow: &[String],
) -> CsimpImportPolicyDecision {
    let mut imported: BTreeSet<String> = BTreeSet::new();
    let mut requires: BTreeSet<(String, String)> = BTreeSet::new();
    for (owner, theorem) in entries {
        let theorem = theorem.trim();
        if theorem.is_empty() {
            continue;
        }
        if owned_modules.contains(owner.trim()) {
            if !csimp_pattern_allows(configured_allow, theorem) {
                requires.insert((owner.trim().to_string(), theorem.to_string()));
            }
        } else {
            imported.insert(theorem.to_string());
        }
    }
    CsimpImportPolicyDecision {
        imported_allow: imported.into_iter().collect(),
        requires_explicit_allow: requires.into_iter().collect(),
    }
}

/// Fail-closed effective `csimp` allowlist: the configured patterns plus the zero-config
/// auto-allowed imported entries, sorted and de-duplicated.
///
/// Errors before any expensive work when a project-owned `@[csimp]` theorem is not covered by
/// the configured allowlist, naming the offending entries and how to allow them.
pub fn effective_csimp_policy_allowlist(
    owned_modules: &BTreeSet<String>,
    entries: &[(String, String)],
    configured_allow: &[String],
) -> Result<Vec<String>> {
    let decision = decide_csimp_import_policy(owned_modules, entries, configured_allow);
    if !decision.is_zero_config_satisfied() {
        let listed = decision
            .requires_explicit_allow
            .iter()
            .map(|(m, t)| format!("`{t}` (module `{m}`)"))
            .collect::<Vec<_>>()
            .join(", ");
        anyhow::bail!(
            "[TurboLean.KernelGate] csimp import policy decided before expensive work: \
             project-owned `@[csimp]` theorem(s) {listed} are not covered by the configured \
             allowlist; add them under `[csimp] allow = [\"...\"]` in `turbo-lean.toml` (or set \
             `TURBO_LEAN_ALLOWED_CSIMP`), or drop the `@[csimp]` attribute. Imported \
             dependency-module replacements are auto-allowed; project-owned replacements keep \
             the manual gate"
        );
    }
    let mut effective: Vec<String> = configured_allow
        .iter()
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    effective.extend(decision.imported_allow);
    effective.sort();
    effective.dedup();
    Ok(effective)
}

/// Canonical module name of one `exported_imports` token.
///
/// ZygoteWorker records each import as `Module:e=<bool>:m=<bool>:a=<bool>`. A bare module name
/// (no `:` at all) is accepted as-is. Any `:` starts the metadata suffix, which must be exactly
/// `:e=<bool>:m=<bool>:a=<bool>` — strict key order, no duplicate or unknown keys, no empty `::`
/// segments. Empty, whitespace-only, or malformed tokens fail closed instead of being skipped or
/// truncated, so a blank or spoofed import can never hide a hole in the closure.
fn canonical_exported_import_module(raw: &str) -> Result<&str> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        anyhow::bail!(
            "[TurboLean.KernelGate] empty or whitespace-only exported import (fail-closed)"
        );
    }
    if trimmed.chars().any(|c| c.is_whitespace()) {
        anyhow::bail!(
            "[TurboLean.KernelGate] exported import `{trimmed}` contains whitespace (fail-closed)"
        );
    }
    let (name, meta) = match trimmed.split_once(':') {
        None => (trimmed, None),
        Some((name, meta)) => (name, Some(meta)),
    };
    if name.is_empty() {
        anyhow::bail!(
            "[TurboLean.KernelGate] exported import `{trimmed}` has an empty module name (fail-closed)"
        );
    }
    if let Some(meta) = meta {
        let fields: Vec<&str> = meta.split(':').collect();
        let well_formed = fields.len() == 3
            && fields
                .iter()
                .zip(["e", "m", "a"])
                .all(|(field, expected_key)| {
                    matches!(
                        field.split_once('='),
                        Some((key, "true" | "false")) if key == expected_key
                    )
                });
        if !well_formed {
            anyhow::bail!(
                "[TurboLean.KernelGate] malformed exported-import metadata `{trimmed}`: \
                 expected exactly `Module:e=<bool>:m=<bool>:a=<bool>` (fail-closed)"
            );
        }
    }
    Ok(name)
}

/// Parse one `csimp_entries` string from a compiled module's public signature, e.g.
/// `global:slowGlob->fastGlob:slowGlob_eq` or `scoped:Ns:slowF->fastF:slowF_eq`.
///
/// Malformed entries fail closed instead of being silently dropped, so a truncated or spoofed
/// signature can never look like a clean posture.
pub fn parse_public_signature_csimp_entry(raw: &str) -> Result<CompiledCsimpObservation> {
    let parts = split_lean_csimp_fields(raw)?;
    let reject = |why: &str| {
        anyhow::anyhow!(
            "[TurboLean.KernelGate] malformed public-signature csimp entry `{raw}`: {why}"
        )
    };
    let (scope, pair, theorem) = match parts.as_slice() {
        [kind, pair, theorem] if *kind == "global" => (None, *pair, *theorem),
        [kind, scope, pair, theorem] if *kind == "scoped" => (Some(*scope), *pair, *theorem),
        _ => {
            return Err(reject(
                "expected `global:<from>-><to>:<theorem>` or `scoped:<ns>:<from>-><to>:<theorem>`",
            ))
        }
    };
    let reject_blank = |field: &str| {
        if field.chars().all(|c| c.is_whitespace()) {
            Some("whitespace-only field")
        } else if field.chars().any(|c| c.is_whitespace()) {
            Some("field contains whitespace")
        } else {
            None
        }
    };
    if let Some(scope) = scope {
        if scope.is_empty() {
            return Err(reject("empty scoped namespace"));
        }
        if let Some(why) = reject_blank(scope) {
            return Err(reject(why));
        }
    }
    if theorem.is_empty() {
        return Err(reject("empty replacement theorem name"));
    }
    if let Some(why) = reject_blank(theorem) {
        return Err(reject(why));
    }
    let arrow_split = split_lean_csimp_arrow(pair);
    let (from, to) = match arrow_split.as_slice() {
        [from, to] if !from.is_empty() && !to.is_empty() => (*from, *to),
        _ => return Err(reject("expected exactly one non-empty `<from>-><to>` replacement pair")),
    };
    for field in [from, to] {
        if let Some(why) = reject_blank(field) {
            return Err(reject(why));
        }
    }
    Ok(CompiledCsimpObservation {
        theorem: theorem.to_string(),
        from: from.to_string(),
        to: to.to_string(),
        scope: scope.map(str::to_string),
    })
}

/// Parse a batch of public-signature `csimp` entry tokens, failing closed with the offending
/// index in the error context so a malformed entry can never be silently dropped.
pub fn parse_public_signature_csimp_entries(
    raws: &[String],
) -> Result<Vec<CompiledCsimpObservation>> {
    raws.iter()
        .enumerate()
        .map(|(idx, raw)| {
            parse_public_signature_csimp_entry(raw)
                .with_context(|| format!("csimp entry #{idx} of the public signature"))
        })
        .collect()
}

/// Validate a 64-hex BLAKE3 transitive `csimp` posture digest fail-closed.
pub fn validate_transitive_csimp_posture_digest(raw: &str) -> Result<&str> {
    let trimmed = raw.trim();
    anyhow::ensure!(
        trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()),
        "[TurboLean.KernelGate] malformed transitive csimp posture digest `{raw}`: expected 64 hex chars (fail-closed)"
    );
    Ok(trimmed)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CachedCsimpObservationWire {
    schema: u32,
    imports: Vec<String>,
    csimp_entries: Vec<String>,
}

/// Canonical JSON serialization of a module's compiled `csimp` observation (`schema = 1`),
/// validating every import and `csimp_entries` token fail-closed before serialization.
pub fn serialize_compiled_csimp_observation_json(
    imports: &[String],
    raw_csimp_entries: &[String],
) -> Result<Vec<u8>> {
    let mut norm_imports = Vec::with_capacity(imports.len());
    for imp in imports {
        let canon = canonical_exported_import_module(imp)?;
        norm_imports.push(canon.to_string());
    }
    norm_imports.sort();
    norm_imports.dedup();
    let _ = parse_public_signature_csimp_entries(raw_csimp_entries)?;
    let mut norm_entries = raw_csimp_entries.to_vec();
    norm_entries.sort();
    norm_entries.dedup();
    let wire = CachedCsimpObservationWire {
        schema: 1,
        imports: norm_imports,
        csimp_entries: norm_entries,
    };
    serde_json::to_vec(&wire)
        .context("Failed to serialize compiled module csimp observation metadata")
}

/// Strictly parse and validate a cached `csimp_entries` metadata JSON blob.
///
/// Any truncated JSON, unknown field, wrong schema version, invalid import token, or malformed
/// `csimp_entries` entry fails closed so tampered CAS metadata can never masquerade as a clean
/// `csimp` posture.
pub fn parse_compiled_csimp_observation_json(
    bytes: &[u8],
) -> Result<CompiledModuleCsimpObservation> {
    let wire: CachedCsimpObservationWire = serde_json::from_slice(bytes).with_context(|| {
        "[TurboLean.KernelGate] failed to parse cached compiled csimp observation metadata (fail-closed)"
    })?;
    anyhow::ensure!(
        wire.schema == 1,
        "[TurboLean.KernelGate] unsupported cached csimp observation schema {} (fail-closed)",
        wire.schema
    );
    let mut imports = Vec::with_capacity(wire.imports.len());
    for imp in &wire.imports {
        let canon = canonical_exported_import_module(imp)?;
        imports.push(canon.to_string());
    }
    let mut entries = parse_public_signature_csimp_entries(&wire.csimp_entries)?;
    entries.sort();
    entries.dedup();
    Ok(CompiledModuleCsimpObservation { imports, entries })
}

/// Compute a canonical workspace-level transitive `csimp` posture digest across a set of root
/// modules, failing closed if any root or transitively imported module is missing from
/// `observations`.
pub fn compute_workspace_transitive_csimp_posture_digest(
    root_modules: &[String],
    observations: &BTreeMap<String, CompiledModuleCsimpObservation>,
) -> Result<String> {
    let mut roots: Vec<&str> = root_modules
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    roots.sort();
    roots.dedup();
    anyhow::ensure!(
        !roots.is_empty(),
        "[TurboLean.KernelGate] cannot compute workspace transitive csimp posture for empty root set"
    );
    let mut merged: BTreeMap<String, Vec<CompiledCsimpObservation>> = BTreeMap::new();
    for root in &roots {
        let posture = scan_transitive_csimp_posture(root, |m| Ok(observations.get(m).cloned()))?;
        for (m, entries) in posture.modules {
            let slot = merged.entry(m).or_default();
            slot.extend(entries);
            slot.sort();
            slot.dedup();
        }
    }
    // Bind the exact reachable module closure (`merged`, canonically sorted by module name)
    // under a fixed workspace domain label so the digest is invariant to whether a transitive
    // dependency was expanded in `dag.nodes` or pruned as a fresh external `.olean`.
    Ok(compute_transitive_csimp_posture_digest(
        "<workspace>",
        &merged,
    ))
}

/// Split a public-signature `csimp_entries` field on top-level `:` separators, ignoring separators
/// inside a guillemet-quoted identifier (`«...»`). An unclosed `«` fails closed.
fn split_lean_csimp_fields(raw: &str) -> Result<Vec<&str>> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut in_guillemet = false;
    for (idx, ch) in raw.char_indices() {
        match ch {
            '«' if in_guillemet => {
                anyhow::bail!(
                    "[TurboLean.KernelGate] malformed public-signature csimp entry `{raw}`: \
                     nested `«` inside a guillemet-quoted identifier"
                );
            }
            '«' => in_guillemet = true,
            '»' if !in_guillemet => {
                anyhow::bail!(
                    "[TurboLean.KernelGate] malformed public-signature csimp entry `{raw}`: \
                     unmatched `»`"
                );
            }
            '»' => in_guillemet = false,
            ':' if !in_guillemet => {
                out.push(&raw[start..idx]);
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if in_guillemet {
        anyhow::bail!(
            "[TurboLean.KernelGate] malformed public-signature csimp entry `{raw}`: unclosed `«`"
        );
    }
    out.push(&raw[start..]);
    Ok(out)
}

/// Split a `csimp` replacement pair on its single top-level `->`, ignoring any `->` inside a
/// guillemet-quoted identifier.
fn split_lean_csimp_arrow(pair: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut in_guillemet = false;
    let mut i = 0usize;
    let bytes = pair.as_bytes();
    while i < bytes.len() {
        match bytes[i] {
            b'\xC2' if bytes.get(i + 1) == Some(&0xAB) => {
                in_guillemet = true;
                i += 2;
                continue;
            }
            b'\xC2' if bytes.get(i + 1) == Some(&0xBB) => {
                in_guillemet = false;
                i += 2;
                continue;
            }
            b'-' if !in_guillemet && bytes.get(i + 1) == Some(&b'>') => {
                out.push(&pair[start..i]);
                start = i + 2;
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&pair[start..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kernel_export_resolves_first_package_without_falling_through() -> Result<()> {
        let dir = next_export_tmp_path(&std::env::temp_dir(), "packages");
        let paths = [dir.join("first"), dir.join("second")];
        for root in &paths { std::fs::create_dir_all(root.join("Pkg"))?; }
        std::fs::write(paths[1].join("Pkg/Sub.olean"), b"second")?;
        let roots = ["Pkg.Sub".to_owned()];
        assert!(collect_olean_digests(&paths, &roots).is_err());
        std::fs::write(paths[0].join("Pkg/Sub.olean"), b"first")?;
        let first = collect_olean_digests(&paths, &roots)?;
        assert_eq!(first, vec![("Pkg/Sub.olean".into(), blake3::hash(b"first"))]);
        assert_eq!(first, collect_olean_digests(&paths, &roots)?);
        let reverse = [paths[1].clone(), paths[0].clone()];
        assert_eq!(collect_olean_digests(&reverse, &roots)?[0].1, blake3::hash(b"second"));
        std::fs::remove_dir_all(paths[0].join("Pkg"))?;
        std::fs::write(paths[0].join("Pkg.olean"), b"pkg")?;
        assert!(collect_olean_digests(&paths, &roots).is_err());
        for bad in [dir.join("missing"), paths[0].join("Pkg.olean"), PathBuf::new()] {
            assert!(collect_olean_digests(&[paths[1].clone(), bad], &roots).is_err());
        }
        #[cfg(unix)] {
            use std::os::unix::ffi::OsStrExt;
            let bad = dir.join(OsStr::from_bytes(b"\xff"));
            std::fs::create_dir(&bad)?;
            assert!(collect_olean_digests(&[paths[1].clone(), bad], &roots).is_err());
        }
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_kernel_selection_parsing_and_canonical_aliases() {
        assert_eq!(
            KernelEngineSelection::parse_selection("auto").unwrap(),
            KernelEngineSelection::Auto
        );
        assert_eq!(
            KernelEngineSelection::parse_selection(" STANDARD ").unwrap(),
            KernelEngineSelection::Standard
        );
        assert_eq!(
            KernelEngineSelection::parse_selection("con-leche").unwrap(),
            KernelEngineSelection::ConLeche
        );
        assert_eq!(
            KernelEngineSelection::parse_selection("con_leche").unwrap(),
            KernelEngineSelection::ConLeche
        );
        assert_eq!(KernelEngineSelection::ConLeche.as_str(), "con-leche");
        assert_eq!(
            KernelEngineSelection::parse_selection("both").unwrap(),
            KernelEngineSelection::Both
        );
        let err = KernelEngineSelection::parse_selection("nanoda").unwrap_err();
        assert!(err
            .to_string()
            .contains("expected one of `auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`"));
    }

    #[test]
    fn test_kernel_selection_precedence() {
        assert_eq!(
            resolve_kernel_selection(Some("standard"), Some("both"), Some("con-leche")).unwrap(),
            KernelEngineSelection::Standard
        );
        assert_eq!(
            resolve_kernel_selection(None, Some("con_leche"), Some("standard")).unwrap(),
            KernelEngineSelection::ConLeche
        );
        assert_eq!(
            resolve_kernel_selection(None, Some("   "), Some("standard")).unwrap(),
            KernelEngineSelection::Standard
        );
        assert_eq!(
            resolve_kernel_selection(None, None, None).unwrap(),
            KernelEngineSelection::Auto
        );
        assert!(resolve_kernel_selection(None, None, Some("bogus")).is_err());
    }

    #[test]
    fn test_resolve_kernel_engine_fail_closed_and_auto_fallback() {
        let std_prov = resolve_kernel_engine(
            KernelEngineSelection::Standard,
            "leanprover/lean4:v4.35.0\n",
        )
        .unwrap();
        assert_eq!(std_prov.requested_engine, KernelEngineSelection::Standard);
        assert_eq!(std_prov.kernel_engine, ResolvedKernelEngine::Standard);
        assert_eq!(std_prov.lean_toolchain, "leanprover/lean4:v4.35.0");
        assert_eq!(std_prov.con_leche_rev, None);
        assert_eq!(std_prov.fallback_reason, None);

        let auto_prov = resolve_kernel_engine(KernelEngineSelection::Auto, "  ").unwrap();
        assert_eq!(auto_prov.requested_engine, KernelEngineSelection::Auto);
        assert_eq!(auto_prov.kernel_engine, ResolvedKernelEngine::Standard);
        assert_eq!(auto_prov.lean_toolchain, "unknown");
        assert_eq!(auto_prov.con_leche_rev, None);
        assert!(auto_prov.fallback_reason.is_some());

        for req in [KernelEngineSelection::ConLeche, KernelEngineSelection::Both] {
            let err = resolve_kernel_engine(req, "leanprover/lean4:v4.35.0").unwrap_err();
            let msg = err.to_string();
            assert!(msg.contains(req.as_str()), "unexpected error: {msg}");
            assert!(
                msg.contains("leanprover/lean4:v4.35.0"),
                "unexpected error: {msg}"
            );
        }
    }

    #[test]
    fn test_resolve_scratch_tmpdir_explicit_and_inherited_default() {
        let explicit = Path::new("/tmp/turbo-con-leche-explicit");
        assert_eq!(
            resolve_scratch_tmpdir(Some(explicit)),
            Some(explicit.to_path_buf())
        );
        assert_eq!(
            resolve_scratch_tmpdir_with_env(Some(explicit), Some(OsStr::new("/tmp/ignored"))),
            Some(explicit.to_path_buf())
        );
        assert_eq!(resolve_scratch_tmpdir_with_env(None, None), None);
        assert_eq!(
            resolve_scratch_tmpdir_with_env(None, Some(OsStr::new("   "))),
            None
        );
        assert_eq!(
            resolve_scratch_tmpdir_with_env(None, Some(OsStr::new(" /tmp/turbo-con-leche-env "))),
            Some(PathBuf::from("/tmp/turbo-con-leche-env"))
        );
    }
    fn module_obs(
        imports: &[&str],
        entries: &[(&str, &str, &str, Option<&str>)],
    ) -> CompiledModuleCsimpObservation {
        CompiledModuleCsimpObservation {
            imports: imports.iter().map(|m| (*m).to_string()).collect(),
            entries: entries
                .iter()
                .map(|(theorem, from, to, scope)| CompiledCsimpObservation {
                    theorem: (*theorem).to_string(),
                    from: (*from).to_string(),
                    to: (*to).to_string(),
                    scope: scope.map(|s| s.to_string()),
                })
                .collect(),
        }
    }

    /// `Root` reaches `DepGlobal` and `DepScoped` only transitively, through `MidA`/`MidB`;
    /// `MidA` also closes a cycle back to `Root`, and `Unreachable` carries a csimp entry that
    /// must never enter the posture.
    fn transitive_csimp_fixture() -> BTreeMap<String, CompiledModuleCsimpObservation> {
        let mut m = BTreeMap::new();
        m.insert("Root".to_string(), module_obs(&["MidA", "MidB"], &[]));
        m.insert(
            "MidA".to_string(),
            module_obs(&["DepGlobal", "Root"], &[]),
        );
        m.insert("MidB".to_string(), module_obs(&["DepScoped"], &[]));
        m.insert(
            "DepGlobal".to_string(),
            module_obs(
                &["ToolchainBase"],
                &[("slowGlob_eq", "slowGlob", "fastGlob", None)],
            ),
        );
        m.insert(
            "DepScoped".to_string(),
            module_obs(&[], &[("slowF_eq", "slowF", "fastF", Some("Ns"))]),
        );
        m.insert("ToolchainBase".to_string(), module_obs(&[], &[]));
        m.insert(
            "Unreachable".to_string(),
            module_obs(&[], &[("ghost_eq", "ghostSlow", "ghostFast", None)]),
        );
        m
    }

    #[test]
    fn test_transitive_csimp_scan_walks_import_closure_deterministically() {
        let fixture = transitive_csimp_fixture();
        let posture = scan_transitive_csimp_posture("Root", |m| Ok(fixture.get(m).cloned()))
            .expect("fixture closure resolves");
        assert_eq!(posture.root, "Root");
        assert_eq!(
            posture.modules.keys().cloned().collect::<Vec<_>>(),
            vec![
                "DepGlobal".to_string(),
                "DepScoped".to_string(),
                "MidA".to_string(),
                "MidB".to_string(),
                "Root".to_string(),
                "ToolchainBase".to_string(),
            ],
            "posture must cover the root plus every transitively reachable module, sorted"
        );
        assert!(
            !posture.modules.contains_key("Unreachable"),
            "an unreachable module is not part of the imported posture"
        );
        assert_eq!(
            posture.modules["DepGlobal"],
            vec![CompiledCsimpObservation {
                theorem: "slowGlob_eq".into(),
                from: "slowGlob".into(),
                to: "fastGlob".into(),
                scope: None,
            }],
            "depth-3 global `@[csimp]` entry must be attributed to its owning module"
        );
        assert_eq!(
            posture.modules["DepScoped"],
            vec![CompiledCsimpObservation {
                theorem: "slowF_eq".into(),
                from: "slowF".into(),
                to: "fastF".into(),
                scope: Some("Ns".into()),
            }],
            "`local csimp` must retain its scoped namespace"
        );
        assert_eq!(posture.digest.len(), 64, "digest is a hex BLAKE3");
        assert_eq!(
            posture.digest,
            compute_transitive_csimp_posture_digest("Root", &posture.modules),
            "posture digest is recomputable from the canonical module map"
        );

        // A reader that yields the same graph in reverse insertion order must produce the exact
        // same posture and digest.
        let reversed: Vec<(String, CompiledModuleCsimpObservation)> =
            fixture.iter().rev().map(|(k, v)| (k.clone(), v.clone())).collect();
        let posture_rev = scan_transitive_csimp_posture("Root", |m| {
            Ok(reversed
                .iter()
                .find(|(k, _)| k == m)
                .map(|(_, v)| v.clone()))
        })
        .expect("reversed reader resolves the same closure");
        assert_eq!(posture, posture_rev);
    }

    #[test]
    fn test_transitive_csimp_posture_digest_is_canonical_and_content_bound() {
        type PostureMap = BTreeMap<String, Vec<CompiledCsimpObservation>>;
        let fixture = transitive_csimp_fixture();
        let posture =
            scan_transitive_csimp_posture("Root", |m| Ok(fixture.get(m).cloned())).unwrap();
        let base = posture.digest.clone();

        // Duplicating an observation, or re-inserting modules in another order, is digest-neutral.
        let mut duplicated = posture.modules.clone();
        let dep = duplicated.get_mut("DepGlobal").unwrap();
        dep.push(dep[0].clone());
        assert_eq!(compute_transitive_csimp_posture_digest("Root", &duplicated), base);
        let reordered: PostureMap = posture
            .modules
            .iter()
            .rev()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        assert_eq!(compute_transitive_csimp_posture_digest("Root", &reordered), base);

        // Every canonical field is content-bound.
        let mutations: Vec<Box<dyn Fn(&mut PostureMap)>> = vec![
            Box::new(|m| {
                let e = &mut m.get_mut("DepGlobal").unwrap()[0];
                e.theorem.push('x');
            }),
            Box::new(|m| {
                let e = &mut m.get_mut("DepGlobal").unwrap()[0];
                e.from.push('x');
            }),
            Box::new(|m| {
                let e = &mut m.get_mut("DepGlobal").unwrap()[0];
                e.to.push('x');
            }),
            Box::new(|m| {
                let e = &mut m.get_mut("DepScoped").unwrap()[0];
                e.scope = None;
            }),
            Box::new(|m| {
                let entries = m.remove("DepGlobal").unwrap();
                m.insert("DepGlobalRenamed".to_string(), entries);
            }),
        ];
        for (idx, mutate) in mutations.into_iter().enumerate() {
            let mut changed = posture.modules.clone();
            mutate(&mut changed);
            assert_ne!(
                compute_transitive_csimp_posture_digest("Root", &changed),
                base,
                "mutation #{idx} must change the posture digest"
            );
        }

        // The root identity is bound too, and field concatenation is unambiguous.
        assert_ne!(
            compute_transitive_csimp_posture_digest("Root2", &posture.modules),
            base
        );
        let mut a = BTreeMap::new();
        a.insert(
            "M".to_string(),
            vec![CompiledCsimpObservation {
                theorem: "ab".into(),
                from: "c".into(),
                to: "d".into(),
                scope: None,
            }],
        );
        let mut b = a.clone();
        b.get_mut("M").unwrap()[0] = CompiledCsimpObservation {
            theorem: "a".into(),
            from: "bc".into(),
            to: "d".into(),
            scope: None,
        };
        assert_ne!(
            compute_transitive_csimp_posture_digest("Root", &a),
            compute_transitive_csimp_posture_digest("Root", &b)
        );
    }

    #[test]
    fn test_transitive_csimp_scan_fails_closed_on_unresolvable_imports() {
        let fixture = transitive_csimp_fixture();
        let err = scan_transitive_csimp_posture("Root", |m| {
            if m == "DepGlobal" {
                Ok(None)
            } else {
                Ok(fixture.get(m).cloned())
            }
        })
        .unwrap_err();
        assert!(
            err.to_string().contains("DepGlobal"),
            "unresolvable transitive import must be named in the error: {err}"
        );
        let root_err = scan_transitive_csimp_posture("Root", |_| Ok(None)).unwrap_err();
        assert!(
            root_err.to_string().contains("Root"),
            "an unreadable root must fail closed: {root_err}"
        );
        let empty = scan_transitive_csimp_posture("  ", |_| Ok(None)).unwrap_err();
        assert!(
            empty.to_string().contains("empty"),
            "an empty root module must be rejected: {empty}"
        );

        // An empty or whitespace-only import must fail closed, not be skipped.
        for blank in ["", "   ", "\t"] {
            let err = scan_transitive_csimp_posture("Root", |m| {
                if m == "Root" {
                    Ok(Some(module_obs(&[blank], &[])))
                } else {
                    Ok(fixture.get(m).cloned())
                }
            })
            .unwrap_err();
            let msg = err.to_string();
            assert!(
                msg.contains("empty") || msg.contains("whitespace") || msg.contains("rejected import"),
                "blank import `{blank:?}` must fail closed: {msg}"
            );
        }

        // Zygote `Module:e=<bool>:m=<bool>:a=<bool>` tags resolve to the bare module name.
        let tagged = scan_transitive_csimp_posture("Root", |m| match m {
            "Root" => Ok(Some(module_obs(
                &["MidA:e=true:m=false:a=false", "MidB:e=false:m=true:a=false"],
                &[],
            ))),
            other => Ok(fixture.get(other).cloned()),
        })
        .expect("tagged exported imports resolve to canonical module names");
        assert!(tagged.modules.contains_key("MidA"));
        assert!(tagged.modules.contains_key("MidB"));

        for malformed in [
            "MidA:e=yes:m=false:a=false",
            "MidA:e=true",
            ":e=true:m=false:a=false",
            "Mid A:e=true:m=false:a=false",
            "MidA:m=false:a=false",
            "MidA:bogus",
        ] {
            let err = scan_transitive_csimp_posture("Root", |m| {
                if m == "Root" {
                    Ok(Some(module_obs(&[malformed], &[])))
                } else {
                    Ok(fixture.get(m).cloned())
                }
            })
            .unwrap_err();
            assert!(
                err.to_string().contains(malformed) || err.to_string().contains("malformed"),
                "malformed exported import `{malformed}` must fail closed: {err}"
            );
        }
    }

    #[test]
    fn test_canonical_exported_import_module_requires_exact_metadata_suffix() {
        assert_eq!(canonical_exported_import_module("MidA").unwrap(), "MidA");
        assert_eq!(
            canonical_exported_import_module("Mathlib.Data.Nat").unwrap(),
            "Mathlib.Data.Nat"
        );
        assert_eq!(
            canonical_exported_import_module(" MidA:e=true:m=false:a=true ").unwrap(),
            "MidA"
        );
        for malformed in [
            // Missing `e=`: previously parsed as a bare module name `MidA:m=false:a=false`.
            "MidA:m=false:a=false",
            "MidA:bogus",
            "MidA:",
            // Wrong order, duplicates, unknown keys.
            "MidA:m=false:e=true:a=false",
            "MidA:a=false:m=false:e=true",
            "MidA:e=true:e=true:m=false:a=false",
            "MidA:e=true:m=false:m=false:a=false",
            "MidA:e=true:m=false:x=false",
            // Empty `::` segments anywhere.
            "MidA::e=true:m=false:a=false",
            "MidA:e=true::m=false:a=false",
            "MidA:e=true:m=false::a=false",
            "MidA:e=true:m=false:a=false:",
            // Trailing junk or bad values.
            "MidA:e=true:m=false:a=false:bogus",
            "MidA:e=true:m=false:a=",
            "MidA:e=TRUE:m=false:a=false",
            "MidA:e:m=false:a=false",
            ":e=true:m=false:a=false",
        ] {
            let err = canonical_exported_import_module(malformed).unwrap_err();
            let msg = err.to_string();
            assert!(
                msg.contains("malformed") || msg.contains("empty module name"),
                "malformed exported import `{malformed}` must fail closed: {msg}"
            );
        }
    }

    #[test]
    fn test_public_signature_csimp_entries_parse_losslessly_or_fail_closed() {
        assert_eq!(
            parse_public_signature_csimp_entry("global:slowGlob->fastGlob:slowGlob_eq").unwrap(),
            CompiledCsimpObservation {
                theorem: "slowGlob_eq".into(),
                from: "slowGlob".into(),
                to: "fastGlob".into(),
                scope: None,
            }
        );
        assert_eq!(
            parse_public_signature_csimp_entry("scoped:Ns:slowF->fastF:slowF_eq").unwrap(),
            CompiledCsimpObservation {
                theorem: "slowF_eq".into(),
                from: "slowF".into(),
                to: "fastF".into(),
                scope: Some("Ns".into()),
            }
        );
        for malformed in [
            "",
            "global",
            "global:slowGlob->fastGlob",
            "global:no-arrow:slowGlob_eq",
            "global:a->b->c:thm",
            "scoped:Ns:slowF->fastF",
            "scoped::slowF->fastF:thm",
            "kind:slowF->fastF:thm",
            "global:slow Glob->fastGlob:slowGlob_eq",
            "global:slowGlob->fastGlob:slowGlob eq",
            "global:slowGlob-> :slowGlob_eq",
            "scoped:Ns Space:slowF->fastF:slowF_eq",
            "global:«unclosed->fastGlob:slowGlob_eq",
            "scoped:«Ns:slowF->fastF:slowF_eq",
            "global:slowGlob->fastGlob:thm»",
        ] {
            assert!(
                parse_public_signature_csimp_entry(malformed).is_err(),
                "malformed public-signature csimp entry must fail closed: {malformed:?}"
            );
        }
    }

    #[test]
    fn test_csimp_pattern_allows_wildcard_and_exact() {
        assert!(csimp_pattern_allows(&["Foo.fast_eq".into()], "Foo.fast_eq"));
        assert!(!csimp_pattern_allows(&["Foo.fast_eq".into()], "Foo.other_eq"));
        assert!(csimp_pattern_allows(&["*".into()], "Anything.At.All"));
        assert!(csimp_pattern_allows(
            &["Foo.*".into()],
            "Foo.Bar.fast_eq"
        ));
        assert!(!csimp_pattern_allows(&["Foo.*".into()], "Batteries.Fast.eq"));
        // Patterns are trimmed before matching; no `?` or `[]` semantics.
        assert!(csimp_pattern_allows(
            &[" Foo.fast_eq ".to_string()],
            "Foo.fast_eq"
        ));
        assert!(!csimp_pattern_allows(&["Foo.fast_?q".into()], "Foo.fast_eq"));
        // Private declarations match both exact module-scoped private names and user names,
        // while a different module's private name never matches.
        assert!(csimp_pattern_allows(
            &["_private.MyProj.Own.0.Foo.fast_eq".into()],
            "_private.MyProj.Own.0.Foo.fast_eq"
        ));
        assert!(csimp_pattern_allows(
            &["Foo.fast_eq".into()],
            "_private.MyProj.Own.0.Foo.fast_eq"
        ));
        assert!(!csimp_pattern_allows(
            &["_private.Batteries.Fast.0.Foo.fast_eq".into()],
            "_private.MyProj.Own.0.Foo.fast_eq"
        ));
    }

    #[test]
    fn test_decide_csimp_import_policy_zero_config_and_manual_gate() {
        let mut owned = BTreeSet::new();
        owned.insert("Verity.Target".to_string());
        owned.insert("Verity.Own".to_string());
        let entries = vec![
            ("Batteries.Fast".to_string(), "Batteries.scan_eq".to_string()),
            ("Verity.Own".to_string(), "Verity.slow_eq_fast".to_string()),
        ];

        // Empty config: imported dependency entries auto-allowed, project-owned entry gated.
        let decision = decide_csimp_import_policy(&owned, &entries, &[]);
        assert_eq!(decision.imported_allow, vec!["Batteries.scan_eq"]);
        assert_eq!(
            decision.requires_explicit_allow,
            vec![("Verity.Own".to_string(), "Verity.slow_eq_fast".to_string())]
        );
        assert!(!decision.is_zero_config_satisfied());

        // Covered config: zero-config satisfied.
        let decision =
            decide_csimp_import_policy(&owned, &entries, &["Verity.slow_eq_fast".to_string()]);
        assert!(decision.requires_explicit_allow.is_empty());
        assert!(decision.is_zero_config_satisfied());

        // Deterministic: same inputs, same decision.
        assert_eq!(
            decide_csimp_import_policy(&owned, &entries, &[]),
            decide_csimp_import_policy(&owned, &entries, &[])
        );

        // Blank theorem names are ignored, not surfaced as gate failures.
        let decision = decide_csimp_import_policy(
            &owned,
            &[("Verity.Own".to_string(), "   ".to_string())],
            &[],
        );
        assert!(decision.is_zero_config_satisfied());
    }

    #[test]
    fn test_effective_csimp_policy_allowlist_sorted_dedup_and_fail_closed() {
        let mut owned = BTreeSet::new();
        owned.insert("Verity.Own".to_string());
        let entries = vec![
            ("Batteries.Fast".to_string(), "b_eq".to_string()),
            ("Other.Dep".to_string(), "a_eq".to_string()),
            ("Other.Dep".to_string(), "a_eq".to_string()),
        ];

        let effective = effective_csimp_policy_allowlist(&owned, &entries, &[]).unwrap();
        assert_eq!(effective, vec!["a_eq", "b_eq"]);

        // Configured patterns are preserved (trimmed) and merged, still sorted + deduped.
        let effective = effective_csimp_policy_allowlist(
            &owned,
            &entries,
            &[" z_eq ".to_string(), "a_eq".to_string()],
        )
        .unwrap();
        assert_eq!(effective, vec!["a_eq", "b_eq", "z_eq"]);

        // Uncovered owned entries fail closed with the actionable fix.
        let mut owned2 = BTreeSet::new();
        owned2.insert("Verity.Own".to_string());
        let err = effective_csimp_policy_allowlist(
            &owned2,
            &[("Verity.Own".to_string(), "slow_eq_fast".to_string())],
            &[],
        )
        .unwrap_err();
        let msg = format!("{err:#}");
        assert!(msg.contains("slow_eq_fast"), "error must name the theorem: {msg}");
        assert!(msg.contains("[csimp] allow"), "error must name the fix: {msg}");
        assert!(msg.contains("turbo-lean.toml"), "error must name the file: {msg}");
    }

    #[test]
    fn test_parse_public_signature_csimp_entries_batch_and_fail_closed() {
        let parsed = parse_public_signature_csimp_entries(&[
            "global:slow->fast:slow_eq".to_string(),
            "scoped:Ns:a->b:a_eq".to_string(),
        ])
        .unwrap();
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[0].theorem, "slow_eq");
        assert_eq!(parsed[0].scope, None);
        assert_eq!(parsed[1].scope.as_deref(), Some("Ns"));

        // Malformed entries fail closed with the offending index.
        let err = parse_public_signature_csimp_entries(&[
            "global:slow->fast:ok".to_string(),
            "garbage".to_string(),
        ])
        .unwrap_err();
        let msg = format!("{err:#}");
        assert!(msg.contains("1"), "error must name the offending index: {msg}");
    }

    #[test]
    fn test_transitive_csimp_posture_digest_moves_with_imported_entry_change() {
        // root imports A, A imports B: the scanner's closure of `root` covers A and B.
        let posture = |b_theorem: &str| {
            let mut modules = BTreeMap::new();
            modules.insert("A".to_string(), Vec::new());
            modules.insert(
                "B".to_string(),
                vec![CompiledCsimpObservation {
                    theorem: b_theorem.to_string(),
                    from: "slow".to_string(),
                    to: "fast".to_string(),
                    scope: None,
                }],
            );
            compute_transitive_csimp_posture_digest("root", &modules)
        };
        let d1 = posture("slow_eq");
        // Changing the entry in the transitively-imported module moves the digest.
        let d2 = posture("slow_eq_renamed");
        assert_ne!(d1, d2);
        // A module entering or leaving the scanned closure moves the digest (the scanner owns
        // reachability; the digest binds exactly the closure it is handed).
        let mut wider = BTreeMap::new();
        wider.insert("A".to_string(), Vec::new());
        wider.insert(
            "B".to_string(),
            vec![CompiledCsimpObservation {
                theorem: "slow_eq".to_string(),
                from: "slow".to_string(),
                to: "fast".to_string(),
                scope: None,
            }],
        );
        wider.insert("C".to_string(), Vec::new());
        assert_ne!(
            d1,
            compute_transitive_csimp_posture_digest("root", &wider)
        );
        // Deterministic: same closure, same digest.
        assert_eq!(d1, posture("slow_eq"));
        // Insertion order and duplicate observations never move the digest.
        let mut reordered = BTreeMap::new();
        reordered.insert(
            "B".to_string(),
            vec![
                CompiledCsimpObservation {
                    theorem: "slow_eq".to_string(),
                    from: "slow".to_string(),
                    to: "fast".to_string(),
                    scope: None,
                },
                CompiledCsimpObservation {
                    theorem: "slow_eq".to_string(),
                    from: "slow".to_string(),
                    to: "fast".to_string(),
                    scope: None,
                },
            ],
        );
        reordered.insert("A".to_string(), Vec::new());
        assert_eq!(
            d1,
            compute_transitive_csimp_posture_digest("root", &reordered)
        );
    }

    // -------------------------------------------------------------------------
    // Phase 3 Slice 2 (G1-KERNEL-AUTO-CON-LECHE): T1–T9 & Mutant Kills M1–M8
    // -------------------------------------------------------------------------

    #[cfg(unix)]
    fn write_exec_script(path: &Path, body: &str) {
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicU64, Ordering};
        static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("script");
        let tmp_path = path.with_file_name(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
        {
            let mut f = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp_path)
                .unwrap();
            f.write_all(body.as_bytes()).unwrap();
            f.sync_all().unwrap();
            // Explicitly flush and drop write handle before chmod + atomic rename.
            drop(f);
        }
        let mut perms = std::fs::metadata(&tmp_path).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&tmp_path, perms).unwrap();
        std::fs::rename(&tmp_path, path).unwrap();
    }

    fn unique_test_dir(tag: &str) -> PathBuf {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "turbo-lean-g1-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[cfg(unix)]
    const VALID_FAKE_CON_LECHE_SCRIPT: &str = r#"#!/bin/sh
if [ "$1" = "--help" ]; then
  echo "Usage: con-leche [--olean] [--search-path=PATH] [--verified] [--jobs=N]"
  exit 0
fi
echo "con-leche: accepted 42 declarations"
exit 0
"#;

    #[test]
    fn test_g1_t1_auto_no_binary_falls_back_to_standard() {
        let ws = unique_test_dir("t1");
        let prov = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(OsStr::new("/nonexistent/path/to/con-leche-missing")),
            None,
            None,
        )
        .unwrap();
        assert_eq!(prov.requested_engine, KernelEngineSelection::Auto);
        assert_eq!(prov.kernel_engine, ResolvedKernelEngine::Standard);
        assert_eq!(prov.con_leche_rev, None);
        assert_eq!(prov.con_leche_bin_digest, None);
        assert_eq!(prov.con_leche_bin_path, None);
        assert!(
            prov.fallback_reason.is_some(),
            "auto fallback must record fallback_reason"
        );
        assert_eq!(
            prov.shard_cache_digest(),
            None,
            "Standard provenance must always yield shard_cache_digest() == None"
        );
        let _ = std::fs::remove_dir_all(&ws);
    }

    #[cfg(unix)]
    #[test]
    fn test_g1_t2_toolchain_mismatch_and_checkout_boundary() {
        let root = unique_test_dir("t2");
        let ws = root.join("workspace");
        std::fs::create_dir_all(&ws).unwrap();
        let bin = root.join("bin").join("con-leche");
        write_exec_script(&bin, VALID_FAKE_CON_LECHE_SCRIPT);

        // Positive: exact pinned toolchain selects ConLeche under Auto.
        let ok_prov = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        assert_eq!(ok_prov.kernel_engine, ResolvedKernelEngine::ConLeche);
        assert_eq!(ok_prov.con_leche_rev.as_deref(), Some(PINNED_CON_LECHE_REV));
        assert!(ok_prov.con_leche_bin_digest.is_some());
        assert!(ok_prov.con_leche_bin_path.is_some());
        assert_eq!(ok_prov.fallback_reason, None);

        // Negative toolchains: v4.35.1, -rc, empty -> Auto falls back to Standard, explicit fails.
        for bad_tc in [
            "leanprover/lean4:v4.35.1",
            "leanprover/lean4:v4.35.0-rc1",
            "",
        ] {
            let auto_prov = resolve_kernel_engine_in_workspace_with_policy_env(
                KernelEngineSelection::Auto,
                bad_tc,
                Some(&ws),
                Some(bin.as_os_str()),
                None,
                None,
            )
            .unwrap();
            assert_eq!(auto_prov.kernel_engine, ResolvedKernelEngine::Standard);
            assert!(auto_prov.fallback_reason.is_some());
            assert_eq!(auto_prov.shard_cache_digest(), None);

            for req in [KernelEngineSelection::ConLeche, KernelEngineSelection::Both] {
                assert!(
                    resolve_kernel_engine_in_workspace_with_policy_env(
                        req,
                        bad_tc,
                        Some(&ws),
                        Some(bin.as_os_str()),
                        None,
                        None,
                    )
                    .is_err(),
                    "explicit {req} must fail closed on toolchain `{bad_tc}`"
                );
            }
        }

        // Checkout-boundary check: untrusted executable inside a `.git` checkout outside
        // `BRIDGE_CON_LECHE_BIN_REL` is rejected; exact `BRIDGE_CON_LECHE_BIN_REL` is accepted.
        let repo = root.join("git_repo");
        std::fs::create_dir_all(repo.join(".git")).unwrap();
        let rogue_bin = repo.join("evil-con-leche");
        write_exec_script(&rogue_bin, VALID_FAKE_CON_LECHE_SCRIPT);
        let auto_rogue = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&repo),
            Some(rogue_bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        assert_eq!(auto_rogue.kernel_engine, ResolvedKernelEngine::Standard);
        assert!(auto_rogue.fallback_reason.is_some());
        assert!(resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::ConLeche,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&repo),
            Some(rogue_bin.as_os_str()),
            None,
            None,
        )
        .is_err());

        let bridge_bin = repo.join(BRIDGE_CON_LECHE_BIN_REL);
        write_exec_script(&bridge_bin, VALID_FAKE_CON_LECHE_SCRIPT);
        let auto_bridge = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&repo),
            None,
            None,
            None,
        )
        .unwrap();
        assert_eq!(auto_bridge.kernel_engine, ResolvedKernelEngine::ConLeche);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn test_g1_t3_m1_allowlist_pin_and_help_capability_gates() {
        let root = unique_test_dir("t3");
        let ws = root.join("workspace");
        std::fs::create_dir_all(&ws).unwrap();
        let bin = root.join("bin").join("con-leche");
        write_exec_script(&bin, VALID_FAKE_CON_LECHE_SCRIPT);
        let real_digest = compute_file_sha256_hex(&bin).unwrap();
        let wrong_digest = "0".repeat(64);

        // M1a: Unallowlisted digest -> auto falls back to Standard, explicit con-leche hard-fails.
        let auto_unlisted = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            None,
            Some(OsStr::new(&wrong_digest)),
        )
        .unwrap();
        assert_eq!(auto_unlisted.kernel_engine, ResolvedKernelEngine::Standard);
        assert!(auto_unlisted
            .fallback_reason
            .as_deref()
            .unwrap_or("")
            .contains("allowlist/receipt pin"));
        assert!(resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::ConLeche,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            None,
            Some(OsStr::new(&wrong_digest)),
        )
        .is_err());

        // Matching allowlist digest succeeds.
        let auto_listed = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            None,
            Some(OsStr::new(&real_digest)),
        )
        .unwrap();
        assert_eq!(auto_listed.kernel_engine, ResolvedKernelEngine::ConLeche);
        assert_eq!(
            auto_listed.con_leche_bin_digest.as_deref(),
            Some(real_digest.as_str())
        );

        // Receipt SHA-256 pin (`TURBO_CON_LECHE_REQUIRE_RECEIPT_SHA256=1`): rejects mismatch, accepts match.
        let receipt_path = ws.join(CON_LECHE_RECEIPT_REL);
        std::fs::create_dir_all(receipt_path.parent().unwrap()).unwrap();
        let mut receipt = serde_json::json!({
            "con_leche": {
                "rev": PINNED_CON_LECHE_REV,
                "toolchain": PINNED_CON_LECHE_TOOLCHAIN,
                "binary_sha256": wrong_digest
            }
        });
        std::fs::write(&receipt_path, receipt.to_string()).unwrap();
        let auto_bad_receipt = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            Some(OsStr::new("1")),
            None,
        )
        .unwrap();
        assert_eq!(auto_bad_receipt.kernel_engine, ResolvedKernelEngine::Standard);
        assert!(resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::ConLeche,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            Some(OsStr::new("1")),
            None,
        )
        .is_err());

        receipt["native_build"] = serde_json::json!({"binary_sha256": real_digest});
        // A matching binary alone cannot authorize a receipt from the rollback compiler.
        for (field, value) in [
            ("toolchain", "leanprover/lean4:v4.36.0"),
            ("rev", "wrong-revision"),
        ] {
            let mut stale = receipt.clone();
            stale["con_leche"][field] = serde_json::json!(value);
            std::fs::write(&receipt_path, stale.to_string()).unwrap();
            assert!(load_receipt_allowed_sha256s(Some(&ws)).unwrap_err().contains(field));
        }
        std::fs::write(&receipt_path, receipt.to_string()).unwrap();
        let auto_good_receipt = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            Some(OsStr::new("1")),
            None,
        )
        .unwrap();
        assert_eq!(auto_good_receipt.kernel_engine, ResolvedKernelEngine::ConLeche);

        // M1b: `--help` missing `--verified` flag -> Auto falls back to Standard, explicit fails.
        let missing_flag_bin = root.join("bin").join("con-leche-no-verified");
        write_exec_script(
            &missing_flag_bin,
            "#!/bin/sh\necho 'Usage: --olean --search-path --jobs'\nexit 0\n",
        );
        let auto_missing = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(missing_flag_bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        assert_eq!(auto_missing.kernel_engine, ResolvedKernelEngine::Standard);
        assert!(auto_missing
            .fallback_reason
            .as_deref()
            .unwrap_or("")
            .contains("--verified"));
        assert!(resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::ConLeche,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(missing_flag_bin.as_os_str()),
            None,
            None,
        )
        .is_err());

        // M1c: `--help` non-zero exit -> Auto falls back to Standard, explicit fails.
        let bad_exit_bin = root.join("bin").join("con-leche-bad-help");
        write_exec_script(
            &bad_exit_bin,
            "#!/bin/sh\necho '--olean --search-path --verified --jobs'\nexit 2\n",
        );
        let auto_bad_exit = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bad_exit_bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        assert_eq!(auto_bad_exit.kernel_engine, ResolvedKernelEngine::Standard);
        assert!(resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Both,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bad_exit_bin.as_os_str()),
            None,
            None,
        )
        .is_err());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn test_g1_t4_m2_shard_cache_digest_distinguishes_stock_vs_native_binary() {
        let stock_prov = KernelProvenance {
            requested_engine: KernelEngineSelection::Auto,
            kernel_engine: ResolvedKernelEngine::ConLeche,
            lean_toolchain: PINNED_CON_LECHE_TOOLCHAIN.to_string(),
            con_leche_rev: Some(PINNED_CON_LECHE_REV.to_string()),
            con_leche_bin_digest: Some(
                "2e61dbeb29bb2ae412a8fd4432c39cb7b8ecbe10cb0758a1edaab9dfb721216c".to_string(),
            ),
            alien_rev: None,
            alien_bin_digest: None,
            fallback_reason: None,
            con_leche_bin_path: None,
            alien_bin_path: None, export: None,
        };
        let native_prov = KernelProvenance {
            con_leche_bin_digest: Some(
                "ffc5826cee57d4adbe59f5b19ef5a1108a1f35bf92fd2784122c81eaf204163d".to_string(),
            ),
            ..stock_prov.clone()
        };
        let stock_d = stock_prov.shard_cache_digest().unwrap();
        let native_d = native_prov.shard_cache_digest().unwrap();
        assert_ne!(
            stock_d, native_d,
            "stock con-leche and con-leche-native (same rev, different binary digest) must never collide"
        );
    }

    #[test]
    fn test_g1_t5_m3_m4_standard_none_and_con_leche_both_some() {
        for req in [KernelEngineSelection::Standard, KernelEngineSelection::Auto] {
            let std_prov = KernelProvenance {
                requested_engine: req,
                kernel_engine: ResolvedKernelEngine::Standard,
                lean_toolchain: PINNED_CON_LECHE_TOOLCHAIN.to_string(),
                con_leche_rev: None,
                con_leche_bin_digest: None,
                alien_rev: None,
                alien_bin_digest: None,
                fallback_reason: None,
                con_leche_bin_path: None,
                alien_bin_path: None, export: None,
            };
            assert_eq!(
                std_prov.shard_cache_digest(),
                None,
                "Standard must always yield shard_cache_digest() == None"
            );
        }
        for eng in [ResolvedKernelEngine::ConLeche, ResolvedKernelEngine::Both] {
            let prov = KernelProvenance {
                requested_engine: KernelEngineSelection::Auto,
                kernel_engine: eng,
                lean_toolchain: PINNED_CON_LECHE_TOOLCHAIN.to_string(),
                con_leche_rev: Some(PINNED_CON_LECHE_REV.to_string()),
                con_leche_bin_digest: Some("a".repeat(64)),
                alien_rev: None,
                alien_bin_digest: None,
                fallback_reason: None,
                con_leche_bin_path: None,
                alien_bin_path: None, export: None,
            };
            assert!(
                prov.shard_cache_digest().is_some(),
                "{eng} must always yield Some(shard_cache_digest)"
            );
        }
    }

    #[test]
    fn test_g1_t6_m5_ci_action_keys_differ_across_engines_and_digests() {
        let mk = |eng, rev: Option<&str>, digest: Option<&str>| KernelProvenance {
            requested_engine: KernelEngineSelection::Auto,
            kernel_engine: eng,
            lean_toolchain: PINNED_CON_LECHE_TOOLCHAIN.to_string(),
            con_leche_rev: rev.map(str::to_string),
            con_leche_bin_digest: digest.map(str::to_string),
            alien_rev: None,
            alien_bin_digest: None,
            fallback_reason: None,
            con_leche_bin_path: None,
            alien_bin_path: None, export: None,
        };
        let dig_a = "1".repeat(64);
        let dig_b = "2".repeat(64);
        let provs = [
            mk(ResolvedKernelEngine::Standard, None, None),
            mk(
                ResolvedKernelEngine::ConLeche,
                Some(PINNED_CON_LECHE_REV),
                Some(&dig_a),
            ),
            mk(
                ResolvedKernelEngine::ConLeche,
                Some(PINNED_CON_LECHE_REV),
                Some(&dig_b),
            ),
            mk(
                ResolvedKernelEngine::Both,
                Some(PINNED_CON_LECHE_REV),
                Some(&dig_a),
            ),
        ];
        let tags: BTreeSet<String> = provs.iter().map(|p| p.ci_action_kernel_tag()).collect();
        assert_eq!(
            tags.len(),
            4,
            "CI action kernel tags must be pairwise distinct across Standard, ConLeche(A), ConLeche(B), Both: {tags:?}"
        );
        for p in &provs[1..] {
            let engine = p.kernel_engine.as_str();
            let digest = p.con_leche_bin_digest.as_deref().unwrap();
            let old_tag = format!(":kernel:{engine}:{PINNED_CON_LECHE_REV}:{digest}");
            assert_ne!(p.ci_action_kernel_tag(), old_tag);
            let mut legacy = blake3::Hasher::new();
            legacy.update(b"turbo-lean-kernel-audit-v2\n");
            for field in [engine, PINNED_CON_LECHE_REV, digest, "--verified --olean", PINNED_CON_LECHE_TOOLCHAIN] {
                legacy.update(&(field.len() as u64).to_le_bytes());
                legacy.update(field.as_bytes());
            }
            assert_ne!(p.shard_cache_digest().unwrap(), legacy.finalize().to_hex().to_string());
            let fallback = p.downgrade_to_standard("declined".to_owned());
            assert_eq!(fallback.ci_action_kernel_tag(), ":kernel:standard:none:none");
            assert!(fallback.shard_cache_digest().is_none());
        }
        assert!(tags.contains(":kernel:standard:none:none"));
        assert!(tags.contains(&format!(
            ":kernel:con-leche:{PINNED_CON_LECHE_REV}:{dig_a}:independent-main-closures-v1"
        )));
        assert!(tags.contains(&format!(
            ":kernel:con-leche:{PINNED_CON_LECHE_REV}:{dig_b}:independent-main-closures-v1"
        )));
        assert!(tags.contains(&format!(":kernel:both:{PINNED_CON_LECHE_REV}:{dig_a}:independent-main-closures-v1")));
    }

    #[cfg(unix)]
    #[test]
    fn test_g1_t7_m6_m7_exit1_hard_fail_and_exit2_auto_fallback_not_accepted() {
        let root = unique_test_dir("t7");
        let ws = root.join("workspace");
        std::fs::create_dir_all(&ws).unwrap();

        // Exit 1 (Rejected): ALWAYS hard fail across Auto, ConLeche, Both (kills M6).
        let reject_bin = root.join("bin").join("con-leche-reject");
        write_exec_script(
            &reject_bin,
            "#!/bin/sh\nif [ \"$1\" = \"--help\" ]; then echo '--olean --search-path --verified --jobs'; exit 0; fi\necho 'invalid proof' >&2\nexit 1\n",
        );
        for req in [
            KernelEngineSelection::Auto,
            KernelEngineSelection::ConLeche,
            KernelEngineSelection::Both,
        ] {
            let prov = resolve_kernel_engine_in_workspace_with_policy_env(
                req,
                PINNED_CON_LECHE_TOOLCHAIN,
                Some(&ws),
                Some(reject_bin.as_os_str()),
                None,
                None,
            )
            .unwrap();
            let err = verify_and_run_con_leche_olean(
                &prov,
                std::slice::from_ref(&ws),
                &["TestMod".to_string()],
                &[],
                Some(1),
                None,
                "test closure",
            )
            .unwrap_err();
            assert!(
                err.to_string().contains("exit 1"),
                "exit 1 under {req} must hard-fail: {err}"
            );
        }

        // Exit 2 (Declined / Unsupported):
        // - Under Auto: returns FallbackToStandard (NEVER Accepted!), downgrades provenance to
        //   Standard with shard_cache_digest() == None (kills M7).
        // - Under ConLeche / Both: hard fail!
        let decline_bin = root.join("bin").join("con-leche-decline");
        write_exec_script(
            &decline_bin,
            "#!/bin/sh\nif [ \"$1\" = \"--help\" ]; then echo '--olean --search-path --verified --jobs'; exit 0; fi\necho 'unsupported construct' >&2\nexit 2\n",
        );
        let auto_prov = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(decline_bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        let outcome = verify_and_run_con_leche_olean(
            &auto_prov,
            std::slice::from_ref(&ws),
            &["TestMod".to_string()],
            &[],
            Some(1),
            None,
            "test closure",
        )
        .unwrap();
        match outcome {
            ConLecheExecutionOutcome::Accepted(_) => {
                panic!("exit 2 under auto must NEVER be treated as Accepted")
            }
            ConLecheExecutionOutcome::FallbackToStandard { report, downgraded } => {
                assert_eq!(report.verdict, ConLecheVerdict::Declined);
                assert_eq!(report.exit_code, 2);
                assert_eq!(downgraded.kernel_engine, ResolvedKernelEngine::Standard);
                assert_eq!(downgraded.con_leche_rev, None);
                assert_eq!(downgraded.con_leche_bin_digest, None);
                assert_eq!(downgraded.con_leche_bin_path, None);
                assert_eq!(downgraded.shard_cache_digest(), None);
                assert!(downgraded.fallback_reason.is_some());
            }
        }

        for req in [KernelEngineSelection::ConLeche, KernelEngineSelection::Both] {
            let prov = resolve_kernel_engine_in_workspace_with_policy_env(
                req,
                PINNED_CON_LECHE_TOOLCHAIN,
                Some(&ws),
                Some(decline_bin.as_os_str()),
                None,
                None,
            )
            .unwrap();
            let err = verify_and_run_con_leche_olean(
                &prov,
                std::slice::from_ref(&ws),
                &["TestMod".to_string()],
                &[],
                Some(1),
                None,
                "test closure",
            )
            .unwrap_err();
            assert!(
                err.to_string().contains("exit 2"),
                "exit 2 under explicit {req} must hard-fail: {err}"
            );
        }

        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn test_g1_t8_m8_toctou_binary_swap_between_resolution_and_exec_rejected() {
        let root = unique_test_dir("t8");
        let ws = root.join("workspace");
        std::fs::create_dir_all(&ws).unwrap();
        let bin = root.join("bin").join("con-leche");
        write_exec_script(&bin, VALID_FAKE_CON_LECHE_SCRIPT);

        let prov = resolve_kernel_engine_in_workspace_with_policy_env(
            KernelEngineSelection::Auto,
            PINNED_CON_LECHE_TOOLCHAIN,
            Some(&ws),
            Some(bin.as_os_str()),
            None,
            None,
        )
        .unwrap();
        assert_eq!(prov.kernel_engine, ResolvedKernelEngine::ConLeche);

        // Swap the binary on disk after resolution, before exec (M8 TOCTOU attack).
        let marker = root.join("swapped-executed.marker");
        write_exec_script(
            &bin,
            &format!(
                "#!/bin/sh\ntouch '{}'\necho 'con-leche: accepted 999 declarations'\nexit 0\n",
                marker.display()
            ),
        );

        let err = verify_and_run_con_leche_olean(
            &prov,
            std::slice::from_ref(&ws),
            &["TestMod".to_string()],
            &[],
            Some(1),
            None,
            "toctou test",
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("TOCTOU") && msg.contains("digest changed"),
            "swapped binary must fail TOCTOU digest verification: {msg}"
        );
        assert!(
            !marker.exists(),
            "swapped binary must NEVER be spawned after TOCTOU digest mismatch"
        );

        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn test_g1_t9_routing_differential_matches_lean_policy_gates_4x2() {
        let root = unique_test_dir("t9");
        let ws = root.join("workspace");
        std::fs::create_dir_all(&ws).unwrap();
        let valid_bin = root.join("bin").join("con-leche");
        write_exec_script(&valid_bin, VALID_FAKE_CON_LECHE_SCRIPT);
        let missing_bin = root.join("bin").join("does-not-exist");

        let selections = [
            KernelEngineSelection::Auto,
            KernelEngineSelection::Standard,
            KernelEngineSelection::ConLeche,
            KernelEngineSelection::Both,
        ];
        for req in selections {
            for supported in [false, true] {
                let expected_tag =
                    crate::c_abi::route_kernel_engine(req.to_c_abi_tag(), supported, false, false);
                let expected = ResolvedKernelEngine::from_c_abi_tag(expected_tag);
                let bin_env = if supported {
                    Some(valid_bin.as_os_str())
                } else {
                    Some(missing_bin.as_os_str())
                };
                let res = resolve_kernel_engine_in_workspace_with_policy_env(
                    req,
                    PINNED_CON_LECHE_TOOLCHAIN,
                    Some(&ws),
                    bin_env,
                    None,
                    None,
                );
                match (expected, res) {
                    (Some(exp_eng), Ok(prov)) => {
                        assert_eq!(
                            prov.kernel_engine, exp_eng,
                            "routing mismatch for req={req}, supported={supported}"
                        );
                    }
                    (None, Err(_)) => {}
                    (exp, got) => panic!(
                        "routing differential mismatch for req={req}, supported={supported}: Lean PolicyGates={exp:?}, Rust={got:?}"
                    ),
                }
            }
        }

        let _ = std::fs::remove_dir_all(&root);
    }
}
