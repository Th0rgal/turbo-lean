use crate::db::{BlobEntry, SingleflightOutcome, TurboStore};
use crate::pack::{export_pack_with_filter_and_signing_key, ExportInclusionFilter};
use anyhow::{Context, Result};
use clap::Args;
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

/// Host-arch-aware default superopt target: aarch64 hosts default to the
/// `arm64` cost model, every other host to `x86_64`.
const DEFAULT_TARGET: &str = if cfg!(target_arch = "aarch64") {
    "arm64"
} else {
    "x86_64"
};
const DEFAULT_INPUT: &str = "canonical";
const SUPPORTED_TARGETS: [&str; 4] = ["x86_64", "arm64", "cuda_ptx", "apple_metal"];

#[derive(Debug, Clone, Args)]
pub struct SuperoptEvolveArgs {
    #[arg(long, default_value = DEFAULT_TARGET)]
    pub target: String,

    #[arg(long)]
    pub generations: Option<usize>,

    #[arg(long)]
    pub seed: Option<u64>,

    #[arg(long)]
    pub bundle_out: Option<PathBuf>,

    #[arg(long)]
    pub pack_out: Option<PathBuf>,

    #[arg(long, default_value = DEFAULT_INPUT)]
    pub input: PathBuf,
}

#[derive(Debug, Clone)]
pub struct PackExportSummary {
    pub action_key: String,
    pub exported_actions: usize,
    pub exported_blobs: usize,
    pub raw_bytes: u64,
    pub archive: PathBuf,
    pub lean_native_core_bin_digest: String,
}

struct TempBundleGuard(PathBuf);

impl TempBundleGuard {
    fn new(store: &TurboStore) -> Result<Self> {
        let dir = store.root.join("staging").join(format!(
            "superopt_evolve_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)
            .with_context(|| format!("Failed to create temporary bundle dir {}", dir.display()))?;
        Ok(Self(dir))
    }

    fn bundle_path(&self) -> PathBuf {
        self.0.join("bundle.json")
    }
}

impl Drop for TempBundleGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn normalize_superopt_target(raw: &str) -> Result<&'static str> {
    match raw.trim() {
        // `aarch64` / `amd64` are accepted as aliases for the canonical
        // `arm64` / `x86_64` target names this function normalizes to.
        "x86_64" | "amd64" => Ok("x86_64"),
        "arm64" | "aarch64" => Ok("arm64"),
        "cuda_ptx" => Ok("cuda_ptx"),
        "apple_metal" => Ok("apple_metal"),
        other => anyhow::bail!(
            "Unsupported superopt-evolve target '{}' (expected one of: {})",
            other,
            SUPPORTED_TARGETS.join(", ")
        ),
    }
}

pub fn build_helper_args(
    args: &SuperoptEvolveArgs,
    effective_bundle_out: Option<&Path>,
    json: bool,
) -> Result<Vec<String>> {
    let target = normalize_superopt_target(&args.target)?;
    let mut cmd_args = vec![
        "superopt-evolve".to_string(),
        "--target".to_string(),
        target.to_string(),
    ];
    if let Some(generations) = args.generations {
        cmd_args.push("--generations".to_string());
        cmd_args.push(generations.to_string());
    }
    if let Some(seed) = args.seed {
        cmd_args.push("--seed".to_string());
        cmd_args.push(seed.to_string());
    }
    if let Some(bundle_path) = effective_bundle_out.or(args.bundle_out.as_deref()) {
        cmd_args.push("--bundle-out".to_string());
        cmd_args.push(bundle_path.to_string_lossy().into_owned());
    }
    let input_str = args.input.to_string_lossy();
    let effective_input = if input_str.trim().is_empty() {
        DEFAULT_INPUT.to_string()
    } else {
        input_str.into_owned()
    };
    cmd_args.push("--input".to_string());
    cmd_args.push(effective_input);
    if json {
        cmd_args.push("--json".to_string());
    }
    Ok(cmd_args)
}

/// Check whether `path` is a readable, executable regular file (`0o111` on Unix),
/// using `fstat` on the opened descriptor so unreadable `0000`-mode files or
/// non-executable regular files never shadow later `PATH` entries or pass validation.
pub fn is_executable_regular_file(path: &Path) -> bool {
    let Ok(file) = fs::File::open(path) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o111) == 0 {
            return false;
        }
    }
    true
}

/// Compute the BLAKE3 hex digest of an external executable binary file unconditionally
/// from a single opened file descriptor (`File::open` + `fstat` + `read_to_end`), with
/// zero pathname re-resolution (`canonicalize`) and zero stat-cache lookup.
/// Use this for every pre/post-exec tamper check.
pub(crate) fn hash_binary_file_uncached(path: &Path) -> Result<String> {
    use std::io::Read;

    let mut file = fs::File::open(path)
        .with_context(|| format!("Failed to open external verifier binary {}", path.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("Failed to fstat external verifier binary {}", path.display()))?;
    anyhow::ensure!(
        meta.is_file(),
        "External verifier binary is not a regular file: {}",
        path.display()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        anyhow::ensure!(
            (meta.permissions().mode() & 0o111) != 0,
            "External verifier binary is not executable (missing 0o111 mode): {}",
            path.display()
        );
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.read_to_end(&mut bytes)
        .with_context(|| format!("Failed to read external verifier binary {}", path.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

/// Compute the BLAKE3 hex digest of an external executable binary file (e.g. `LEAN_NATIVE_CORE_BIN`)
/// so cached certificate bundles bind the exact verifier binary bytes.
/// Opens the file once (`File::open`), uses `fstat` (`file.metadata()`) keyed strictly by
/// `(dev, ino, len, mtime, ctime)` with zero post-open `canonicalize`, and enforces a 2-second
/// `racy-git` guard: any file modified within the last 2 seconds bypasses the cache and hashes
/// unconditionally from the open descriptor (eliminating Linux coarse-jiffy equal-length `pwrite`
/// cache collisions).
pub fn hash_binary_file(path: &Path) -> Result<String> {
    use std::collections::HashMap;
    use std::io::Read;
    use std::sync::{Mutex, OnceLock};
    use std::time::{SystemTime, UNIX_EPOCH};

    const RACY_GUARD_SECS: i64 = 2;

    #[derive(Hash, PartialEq, Eq)]
    struct BinStatKey {
        len: u64,
        mtime_secs: i64,
        mtime_nanos: i64,
        ctime_secs: i64,
        ctime_nanos: i64,
        dev: u64,
        ino: u64,
    }

    static CACHE: OnceLock<Mutex<HashMap<BinStatKey, String>>> = OnceLock::new();

    let mut file = fs::File::open(path)
        .with_context(|| format!("Failed to open external verifier binary {}", path.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("Failed to fstat external verifier binary {}", path.display()))?;
    anyhow::ensure!(
        meta.is_file(),
        "External verifier binary is not a regular file: {}",
        path.display()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        anyhow::ensure!(
            (meta.permissions().mode() & 0o111) != 0,
            "External verifier binary is not executable (missing 0o111 mode): {}",
            path.display()
        );
    }
    #[cfg(unix)]
    let (dev, ino, mtime_secs, mtime_nanos, ctime_secs, ctime_nanos) = {
        use std::os::unix::fs::MetadataExt;
        (
            meta.dev(),
            meta.ino(),
            meta.mtime(),
            meta.mtime_nsec(),
            meta.ctime(),
            meta.ctime_nsec(),
        )
    };
    #[cfg(not(unix))]
    let (dev, ino, mtime_secs, mtime_nanos, ctime_secs, ctime_nanos) = {
        let (ms, mn) = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| (d.as_secs() as i64, d.subsec_nanos() as i64))
            .unwrap_or((0, 0));
        (0u64, 0u64, ms, mn, ms, mn)
    };

    let now_secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .map(|d| d.as_secs() as i64);
    let cache_eligible = cfg!(unix)
        && now_secs.is_some_and(|now| {
            now >= mtime_secs.saturating_add(RACY_GUARD_SECS)
                && now >= ctime_secs.saturating_add(RACY_GUARD_SECS)
        });

    let key = BinStatKey {
        len: meta.len(),
        mtime_secs,
        mtime_nanos,
        ctime_secs,
        ctime_nanos,
        dev,
        ino,
    };
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if cache_eligible {
        if let Some(hit) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
            return Ok(hit.clone());
        }
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.read_to_end(&mut bytes)
        .with_context(|| format!("Failed to read external verifier binary {}", path.display()))?;
    let digest = blake3::hash(&bytes).to_hex().to_string();
    if cache_eligible {
        cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(key, digest.clone());
    }
    Ok(digest)
}

/// Pure path-resolution helper taking explicit `LEAN_NATIVE_CORE_BIN` and `PATH` values so callers
/// and unit tests never have to mutate process-wide `PATH`.
pub(crate) fn resolve_optional_lean_native_core_bin_from(
    explicit_bin: Option<&std::ffi::OsStr>,
    search_path: Option<&std::ffi::OsStr>,
) -> Option<PathBuf> {
    if let Some(raw_os) = explicit_bin {
        let trimmed = raw_os.to_string_lossy();
        let trimmed = trimmed.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            return is_executable_regular_file(&candidate).then_some(candidate);
        }
    }

    if let Some(path_os) = search_path {
        for dir in std::env::split_paths(path_os) {
            let candidate = dir.join("lean-native-core");
            if is_executable_regular_file(&candidate) {
                return Some(candidate);
            }
        }
    }

    None
}

pub(crate) fn resolve_lean_native_core_bin_from(
    explicit_bin: Option<&std::ffi::OsStr>,
    search_path: Option<&std::ffi::OsStr>,
) -> Result<PathBuf> {
    if let Some(raw_os) = explicit_bin {
        let trimmed = raw_os.to_string_lossy();
        let trimmed = trimmed.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            anyhow::ensure!(
                is_executable_regular_file(&candidate),
                "lean_native_unavailable: LEAN_NATIVE_CORE_BIN points to missing or non-executable file: {}",
                candidate.display()
            );
            return Ok(candidate);
        }
    }

    if let Some(path_os) = search_path {
        for dir in std::env::split_paths(path_os) {
            let candidate = dir.join("lean-native-core");
            if is_executable_regular_file(&candidate) {
                return Ok(candidate);
            }
        }
    }

    anyhow::bail!(
        "lean_native_unavailable: unable to locate executable lean-native-core binary (set LEAN_NATIVE_CORE_BIN or add it to PATH)"
    )
}

/// Optionally locate an external `lean-native-core` binary via `LEAN_NATIVE_CORE_BIN` or `PATH`.
/// Returns `None` (never probing repo-relative build paths) when unavailable or when an explicit
/// `LEAN_NATIVE_CORE_BIN` points to a missing, unreadable, or non-executable file.
pub fn resolve_optional_lean_native_core_bin() -> Option<PathBuf> {
    resolve_optional_lean_native_core_bin_from(
        std::env::var_os("LEAN_NATIVE_CORE_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
    )
}

pub fn resolve_lean_native_core_bin() -> Result<PathBuf> {
    resolve_lean_native_core_bin_from(
        std::env::var_os("LEAN_NATIVE_CORE_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
    )
}

// Check the scalar wrapper emitted by StochasticJson.scalarValue. Lean remains
// authoritative for decoding the expression and checking its certificate.
fn is_scalar_wire(wire: &str) -> bool {
    let tokens: Vec<_> = wire.split('|').collect();
    let mut expr = tokens.get(13..).unwrap_or_default().iter().copied();
    let mut pending = 1usize;
    while pending > 0 {
        pending -= 1;
        match expr.next() {
            Some("S_u64" | "S_var") => {
                if !expr
                    .next()
                    .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
                {
                    return false;
                }
            }
            Some("S_bool") if matches!(expr.next(), Some("0" | "1")) => {}
            Some("S_un") if matches!(expr.next(), Some("U_not" | "U_neg" | "U_clz256")) => {
                pending += 1
            }
            Some("S_bin")
                if matches!(
                    expr.next(),
                    Some(
                        "B_add"
                            | "B_sub"
                            | "B_mul"
                            | "B_div"
                            | "B_mod"
                            | "B_bitAnd"
                            | "B_bitOr"
                            | "B_bitXor"
                            | "B_shl"
                            | "B_shr"
                            | "B_sar"
                            | "B_eq"
                            | "B_lt"
                            | "B_le"
                            | "B_addChecked256"
                            | "B_subChecked256"
                            | "B_mulChecked256"
                            | "B_clmul64"
                            | "B_clmul64Hi"
                            | "B_gf2Affine"
                            | "B_eor3"
                    )
                ) =>
            {
                pending += 2
            }
            Some("S_sel" | "S_fma") => pending += 3,
            _ => return false,
        }
    }
    let suffix: Vec<_> = expr.collect();
    tokens.len() >= 17
        && tokens[..5]
            == [
                "LNIR_WIRE_V1",
                "7363616c6172",
                "1",
                "D_decl",
                "7363616c6172",
            ]
        && matches!(
            tokens[5],
            "A_L0" | "A_L1" | "A_L2" | "A_L3" | "A_L4" | "A_TEST"
        )
        && tokens[6..13] == ["0", "0", "T_i64", "C_let", "0", "T_i64", "E_scalar"]
        && (suffix == ["C_ret", "0"] || suffix == ["C_ret", "0", "F_facts", "0"])
}

fn verify_bundle_with_lean_core(lean_core_bin: &Path, bundle_path: &Path) -> Result<()> {
    let output = Command::new(lean_core_bin)
        .arg("superopt-evolve")
        .arg("--verify-bundle")
        .arg(bundle_path)
        .env("LEAN_NATIVE_TELEMETRY", "off")
        .output()
        .context("Failed to execute Lean bundle verifier")?;
    anyhow::ensure!(
        output.status.success(),
        "Lean bundle verification failed: {}",
        String::from_utf8_lossy(&output.stderr).trim()
    );
    Ok(())
}

fn validate_stochastic_cert_bundle(value: &serde_json::Value) -> Result<()> {
    use serde_json::Value;
    let string = |v: &Value, key: &str| -> Result<()> {
        anyhow::ensure!(
            v.get(key).and_then(Value::as_str).is_some(),
            "Missing string {key}"
        );
        Ok(())
    };
    anyhow::ensure!(
        value["schema"] == "lean-native.stochastic-cert.v1",
        "Invalid bundle schema"
    );
    for key in ["seed", "generations"] {
        anyhow::ensure!(value[key].as_u64().is_some(), "Invalid bundle {key}");
    }
    // These are the wire names emitted by StochasticJson.profileValue.
    let profile = &value["profile"];
    for key in ["id", "target", "cpu", "sm"] {
        string(profile, key)?;
    }
    anyhow::ensure!(
        SUPPORTED_TARGETS.contains(&profile["target"].as_str().unwrap()),
        "Invalid profile target"
    );
    let costs = profile["costs"]
        .as_array()
        .context("Missing profile costs")?;
    anyhow::ensure!(
        costs.len() == 14 && costs.iter().all(|c| c.as_u64().is_some_and(|n| n > 0)),
        "Invalid profile costs"
    );
    let certificates = value["certificates"]
        .as_array()
        .context("Missing certificates")?;
    for cert in certificates {
        string(cert, "theoremRef")?;
        anyhow::ensure!(
            !cert["theoremRef"].as_str().unwrap().is_empty(),
            "Empty theoremRef"
        );
        let before = cert["costBefore"].as_u64().context("Invalid costBefore")?;
        let after = cert["costAfter"].as_u64().context("Invalid costAfter")?;
        anyhow::ensure!(after < before, "Certificate must improve cost");
        anyhow::ensure!(
            cert.get("verified").is_none_or(|v| v == true),
            "Invalid verified flag"
        );
        for key in ["lhs", "rhs"] {
            string(&cert["candidate"], key)?;
            anyhow::ensure!(
                is_scalar_wire(cert["candidate"][key].as_str().unwrap()),
                "Invalid candidate {key}"
            );
        }
    }
    Ok(())
}

fn collect_bundle_artifacts(bundle_path: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    anyhow::ensure!(
        bundle_path.is_file(),
        "lean-native-core superopt-evolve did not materialize bundle output at {}",
        bundle_path.display()
    );
    let bytes = fs::read(bundle_path)
        .with_context(|| format!("Failed to read bundle {}", bundle_path.display()))?;
    let value: serde_json::Value = serde_json::from_slice(&bytes).context("Invalid bundle JSON")?;
    validate_stochastic_cert_bundle(&value)?;
    let name = bundle_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("bundle.json");
    Ok(vec![(format!("superopt_evolve/{name}"), bytes)])
}

pub fn export_bundle_to_pack(
    store: &mut TurboStore,
    args: &SuperoptEvolveArgs,
    artifacts: &[(String, Vec<u8>)],
    duration_ms: i64,
    pack_out: &Path,
) -> Result<PackExportSummary> {
    anyhow::ensure!(
        !artifacts.is_empty(),
        "Cannot export empty superopt-evolve bundle to {}",
        pack_out.display()
    );
    let target = normalize_superopt_target(&args.target)?;
    // Verify the exact bytes that will be published, including callers that
    // bypass collect_bundle_artifacts. Missing Lean verification fails closed.
    let verifier = resolve_lean_native_core_bin()?;
    let verifier_digest = hash_binary_file_uncached(&verifier)?;
    let staging = TempBundleGuard::new(store)?;
    for (_, bytes) in artifacts {
        validate_stochastic_cert_bundle(&serde_json::from_slice(bytes)?)?;
        fs::write(staging.bundle_path(), bytes)?;
        verify_bundle_with_lean_core(&verifier, &staging.bundle_path())?;
    }
    let post_verifier_digest = hash_binary_file_uncached(&verifier)?;
    anyhow::ensure!(
        post_verifier_digest == verifier_digest,
        "lean-native-core verifier binary digest changed during verification ({verifier_digest} != {post_verifier_digest})"
    );
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"turbo-lean:superopt-evolve:v3\0");
    hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    hasher.update(b"\0");
    hasher.update(b"lean-native-core-bin:");
    hasher.update(verifier_digest.as_bytes());
    hasher.update(b"\0");
    hasher.update(target.as_bytes());
    hasher.update(b"\0");
    if let Some(g) = args.generations {
        hasher.update(g.to_string().as_bytes());
    }
    hasher.update(b"\0");
    if let Some(s) = args.seed {
        hasher.update(s.to_string().as_bytes());
    }
    hasher.update(b"\0");
    hasher.update(args.input.to_string_lossy().as_bytes());
    hasher.update(b"\0");

    let mut staged_items = Vec::with_capacity(artifacts.len());
    for (rel_path, bytes) in artifacts {
        let bh = blake3::hash(bytes).to_hex().to_string();
        hasher.update(rel_path.as_bytes());
        hasher.update(b":");
        hasher.update(bh.as_bytes());
        hasher.update(b"\n");
        staged_items.push((
            bh,
            bytes.clone(),
            "receipt".to_string(),
            rel_path.clone(),
            bytes.len() as u64,
        ));
    }
    let action_key = format!("superopt_evolve_{}", hasher.finalize().to_hex());
    let blob_entries: Vec<BlobEntry> =
        store.batch_store_immutable_blobs(&staged_items, "trusted", 0)?;

    match store.acquire_singleflight(
        &action_key,
        "lean-native-core",
        "superopt_evolve",
        "trusted",
    )? {
        SingleflightOutcome::Leader(lease) => {
            store.publish_action(&lease, &blob_entries, duration_ms, 0, 0, "trusted")?;
        }
        SingleflightOutcome::CacheHit { .. } => {}
    }

    if let Some(parent) = pack_out.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).with_context(|| {
                format!(
                    "Failed to create parent directory for pack output {}",
                    pack_out.display()
                )
            })?;
        }
    }

    let mut allowed_actions = HashSet::new();
    allowed_actions.insert(action_key.clone());
    let filter = ExportInclusionFilter {
        allowed_actions: Some(allowed_actions),
        allowed_replay_modules: Some(HashSet::new()),
        allowed_replay_artifact_digests: Some(HashSet::new()),
    };

    let (exported_actions, exported_blobs, raw_bytes) = export_pack_with_filter_and_signing_key(
        store,
        pack_out,
        true,
        &HashSet::new(),
        &HashSet::new(),
        Some(&filter),
        None,
    )?;

    Ok(PackExportSummary {
        action_key,
        exported_actions,
        exported_blobs,
        raw_bytes,
        archive: pack_out.to_path_buf(),
        lean_native_core_bin_digest: verifier_digest,
    })
}

pub fn run_superopt_evolve_command(
    store: &mut TurboStore,
    json: bool,
    args: SuperoptEvolveArgs,
) -> Result<()> {
    let target = normalize_superopt_target(&args.target)?;
    let helper_bin = resolve_lean_native_core_bin()?;
    let helper_bin_digest = hash_binary_file_uncached(&helper_bin)?;

    if let Some(ref bundle_out) = args.bundle_out {
        if let Some(parent) = bundle_out.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).with_context(|| {
                    format!(
                        "Failed to create parent directory for bundle output {}",
                        bundle_out.display()
                    )
                })?;
            }
        }
    }

    let temp_bundle = if args.pack_out.is_some() && args.bundle_out.is_none() {
        Some(TempBundleGuard::new(store)?)
    } else {
        None
    };
    let effective_bundle_path = args
        .bundle_out
        .clone()
        .or_else(|| temp_bundle.as_ref().map(TempBundleGuard::bundle_path));

    let helper_json = json || args.pack_out.is_some();
    let helper_args = build_helper_args(&args, effective_bundle_path.as_deref(), helper_json)?;

    let t0 = Instant::now();
    let mut command = Command::new(&helper_bin);
    command.args(&helper_args);
    if matches!(
        std::env::var("TURBO_LEAN_TELEMETRY")
            .unwrap_or_default()
            .trim()
            .to_ascii_lowercase()
            .as_str(),
        "0" | "off" | "false" | "no" | "none" | "disable" | "disabled"
    ) {
        command.env("LEAN_NATIVE_TELEMETRY", "off");
    }

    let output = command.output().with_context(|| {
        format!(
            "Failed to execute {} {}",
            helper_bin.display(),
            helper_args.join(" ")
        )
    })?;
    let duration_ms = t0.elapsed().as_millis() as i64;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let detail = if !stderr.trim().is_empty() {
            stderr.trim()
        } else {
            stdout.trim()
        };
        anyhow::bail!(
            "lean-native-core superopt-evolve failed (exit {:?}): {}",
            output.status.code(),
            detail
        );
    }

    let post_helper_digest = hash_binary_file_uncached(&helper_bin)?;
    anyhow::ensure!(
        post_helper_digest == helper_bin_digest,
        "lean-native-core helper binary digest changed during execution ({helper_bin_digest} != {post_helper_digest})"
    );

    let pack_summary = if let Some(ref pack_out) = args.pack_out {
        let bundle_path = effective_bundle_path
            .as_deref()
            .context("Internal error: missing bundle path for --pack-out")?;
        let artifacts = collect_bundle_artifacts(bundle_path)?;
        let summary = export_bundle_to_pack(
            store,
            &args,
            &artifacts,
            duration_ms,
            pack_out,
        )?;
        anyhow::ensure!(
            summary.lean_native_core_bin_digest == helper_bin_digest,
            "lean-native-core verifier digest mismatch against helper ({} != {})",
            summary.lean_native_core_bin_digest,
            helper_bin_digest
        );
        Some(summary)
    } else {
        None
    };

    let stdout_str = String::from_utf8_lossy(&output.stdout);
    if json {
        let mut payload = match serde_json::from_str::<serde_json::Value>(stdout_str.trim()) {
            Ok(serde_json::Value::Object(map)) => serde_json::Value::Object(map),
            Ok(other) => serde_json::json!({
                "status": "ok",
                "target": target,
                "result": other,
            }),
            Err(_) => serde_json::json!({
                "status": "ok",
                "target": target,
                "stdout": stdout_str.trim(),
            }),
        };
        if let Some(obj) = payload.as_object_mut() {
            if let Some(ref bundle_out) = args.bundle_out {
                obj.entry("bundle_out".to_string())
                    .or_insert_with(|| serde_json::Value::String(bundle_out.display().to_string()));
            }
            if let Some(ref summary) = pack_summary {
                obj.insert(
                    "pack_out".to_string(),
                    serde_json::Value::String(summary.archive.display().to_string()),
                );
                obj.insert(
                    "pack_export".to_string(),
                    serde_json::json!({
                        "action_key": summary.action_key,
                        "exported_actions": summary.exported_actions,
                        "exported_blobs": summary.exported_blobs,
                        "raw_bytes": summary.raw_bytes,
                        "archive": summary.archive.display().to_string(),
                        "lean_native_core_bin_digest": summary.lean_native_core_bin_digest,
                    }),
                );
            }
        }
        println!("{}", serde_json::to_string_pretty(&payload)?);
    } else {
        let trimmed = stdout_str.trim_end();
        if !trimmed.is_empty() {
            println!("{}", trimmed);
        }
        if let Some(ref summary) = pack_summary {
            println!(
                "[turbo-lean] Exported superopt-evolve bundle ({} actions, {} blobs, {} bytes) to {}",
                summary.exported_actions,
                summary.exported_blobs,
                summary.raw_bytes,
                summary.archive.display()
            );
        }
    }

    Ok(())
}

/// Acquire the unified crate-wide lock hierarchy (`env_test_lock` -> `BWRAP_TEST_ENV_LOCK`
/// -> `LNC_TEST_LOCK`) before mutating or reading `LEAN_NATIVE_CORE_BIN` or `PATH` in tests.
#[cfg(test)]
pub(crate) fn lock_lean_native_test_env() -> (
    std::sync::MutexGuard<'static, ()>,
    std::sync::MutexGuard<'static, ()>,
    std::sync::MutexGuard<'static, ()>,
) {
    let g1 = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let g2 = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let g3 = crate::zygote::tests::LNC_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    (g1, g2, g3)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pack::import_pack_with_policy;

    #[test]
    fn test_superopt_evolve_bundle_validation() {
        let good: serde_json::Value = serde_json::from_str(include_str!(
            "../tests/fixtures/empty_stochastic_bundle.json"
        ))
        .unwrap();
        validate_stochastic_cert_bundle(&good).unwrap();
        for key in ["profile", "seed", "generations", "certificates"] {
            let mut bad = good.clone();
            bad.as_object_mut().unwrap().remove(key);
            assert!(validate_stochastic_cert_bundle(&bad).is_err(), "{key}");
        }
        for cert in [
            serde_json::json!({}),
            serde_json::json!({
                "theoremRef": "test", "costBefore": 1, "costAfter": 1,
                "candidate": {"lhs": "LNIR_WIRE_V1|", "rhs": "LNIR_WIRE_V1|"}
            }),
            serde_json::json!({
                "theoremRef": "test", "costBefore": 2, "costAfter": 1,
                "candidate": {"lhs": "LNIR_WIRE_V1|malformed", "rhs": "LNIR_WIRE_V1|garbage"}
            }),
        ] {
            let mut bad = good.clone();
            bad["certificates"] = serde_json::json!([cert]);
            assert!(validate_stochastic_cert_bundle(&bad).is_err());
        }
        assert!(validate_stochastic_cert_bundle(&serde_json::json!({
            "schema": "lean-native.stochastic-cert.v1"
        }))
        .is_err());
    }

    #[test]
    fn test_superopt_target_aarch64_alias_and_host_default() {
        assert_eq!(normalize_superopt_target("aarch64").unwrap(), "arm64");
        assert_eq!(normalize_superopt_target(" aarch64 ").unwrap(), "arm64");
        assert_eq!(normalize_superopt_target("amd64").unwrap(), "x86_64");
        // DEFAULT_TARGET tracks the build host architecture and is always a
        // canonical supported target.
        if cfg!(target_arch = "aarch64") {
            assert_eq!(DEFAULT_TARGET, "arm64");
        } else {
            assert_eq!(DEFAULT_TARGET, "x86_64");
        }
        assert_eq!(
            normalize_superopt_target(DEFAULT_TARGET).unwrap(),
            DEFAULT_TARGET
        );
        let args = SuperoptEvolveArgs {
            target: "aarch64".to_string(),
            generations: None,
            seed: None,
            bundle_out: None,
            pack_out: None,
            input: PathBuf::from(DEFAULT_INPUT),
        };
        let built = build_helper_args(&args, None, false).unwrap();
        assert_eq!(&built[..3], ["superopt-evolve", "--target", "arm64"]);
    }

    fn unique_test_dir(label: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "turbo_superopt_evolve_{}_{}_{}",
            label,
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[cfg(unix)]
    fn write_mock_helper(dir: &Path, body: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join("mock-lean-native-core");
        fs::write(
            &path,
            body.replacen(
                "#!/bin/sh\n",
                "#!/bin/sh\nif [ \"$2\" = \"--verify-bundle\" ]; then exit 0; fi\n",
                1,
            ),
        )
        .unwrap();
        let mut perms = fs::metadata(&path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&path, perms).unwrap();
        path
    }

    #[test]
    fn test_normalize_superopt_target_and_helper_args_defaults() {
        for valid in SUPPORTED_TARGETS {
            assert_eq!(normalize_superopt_target(valid).unwrap(), valid);
        }
        assert!(normalize_superopt_target("riscv64").is_err());

        let args = SuperoptEvolveArgs {
            target: "cuda_ptx".to_string(),
            generations: None,
            seed: None,
            bundle_out: None,
            pack_out: Some(PathBuf::from("/tmp/ignored_by_helper.tlpack")),
            input: PathBuf::from("canonical"),
        };
        let built = build_helper_args(&args, None, false).unwrap();
        assert_eq!(
            built,
            vec![
                "superopt-evolve",
                "--target",
                "cuda_ptx",
                "--input",
                "canonical"
            ]
        );

        let with_all = SuperoptEvolveArgs {
            target: "apple_metal".to_string(),
            generations: Some(12),
            seed: Some(42),
            bundle_out: Some(PathBuf::from("/tmp/out_bundle.json")),
            pack_out: Some(PathBuf::from("/tmp/out.tlpack")),
            input: PathBuf::from("/tmp/sample.lnir"),
        };
        let built_all = build_helper_args(&with_all, None, true).unwrap();
        assert_eq!(
            built_all,
            vec![
                "superopt-evolve",
                "--target",
                "apple_metal",
                "--generations",
                "12",
                "--seed",
                "42",
                "--bundle-out",
                "/tmp/out_bundle.json",
                "--input",
                "/tmp/sample.lnir",
                "--json"
            ]
        );
        assert!(!built_all.iter().any(|a| a == "--pack-out"));
    }

    #[cfg(unix)]
    #[test]
    fn test_run_superopt_evolve_pack_export_and_import_roundtrip() {
        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("roundtrip");
        let args_log = dir.join("args.txt");
        let script = format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > \"{}\"\nbundle=\"\"\nprev=\"\"\nfor a in \"$@\"; do\n  if [ \"$prev\" = \"--bundle-out\" ]; then bundle=\"$a\"; fi\n  prev=\"$a\"\ndone\nif [ -n \"$bundle\" ]; then\n  printf '{{\"schema\":\"lean-native.superopt-evolve.v1\",\"rules\":[{{\"name\":\"xor_self_zero\",\"verified\":true}}]}}' > \"$bundle\"\nfi\nprintf '{{\"status\":\"evolved\",\"acceptedRules\":1,\"rejectedCandidates\":3}}\\n'\n",
            args_log.display()
        );
        let mock_bin = write_mock_helper(
            &dir,
            &script.replace(
                r#"{"schema":"lean-native.superopt-evolve.v1","rules":[{"name":"xor_self_zero","verified":true}]}"#,
                include_str!("../tests/fixtures/empty_stochastic_bundle.json").trim(),
            ),
        );
        let prev_bin = std::env::var_os("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mock_bin);

        let src_store_dir = dir.join("store_src");
        let dst_store_dir = dir.join("store_dst");
        let bundle_out = dir.join("certs").join("evolved_bundle.json");
        let pack_out = dir.join("packs").join("evolved.tlpack");

        let mut src_store = TurboStore::open(Some(&src_store_dir)).unwrap();
        let run_res = run_superopt_evolve_command(
            &mut src_store,
            true,
            SuperoptEvolveArgs {
                target: "arm64".to_string(),
                generations: Some(8),
                seed: Some(1337),
                bundle_out: Some(bundle_out.clone()),
                pack_out: Some(pack_out.clone()),
                input: PathBuf::from("canonical"),
            },
        );

        match prev_bin {
            Some(v) => std::env::set_var("LEAN_NATIVE_CORE_BIN", v),
            None => std::env::remove_var("LEAN_NATIVE_CORE_BIN"),
        }

        run_res.unwrap();
        assert!(bundle_out.is_file());
        assert!(pack_out.is_file());

        let logged: Vec<String> = fs::read_to_string(&args_log)
            .unwrap()
            .lines()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(
            logged,
            vec![
                "superopt-evolve".to_string(),
                "--target".to_string(),
                "arm64".to_string(),
                "--generations".to_string(),
                "8".to_string(),
                "--seed".to_string(),
                "1337".to_string(),
                "--bundle-out".to_string(),
                bundle_out.display().to_string(),
                "--input".to_string(),
                "canonical".to_string(),
                "--json".to_string(),
            ]
        );

        let pack_bytes = fs::read(&pack_out).unwrap();
        assert!(pack_bytes.starts_with(b"TLPK\x00\x00\x00\x02"));

        let mut dst_store = TurboStore::open(Some(&dst_store_dir)).unwrap();
        let (imported_actions, imported_blobs) =
            import_pack_with_policy(&mut dst_store, &pack_out, Some("trusted"), None, true)
                .unwrap();
        assert_eq!(imported_actions, 1);
        assert_eq!(imported_blobs, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_run_superopt_evolve_pack_only_uses_temp_bundle_and_cleans_up() {
        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("pack_only");
        let bundle_seen = dir.join("bundle_seen.txt");
        let script = format!(
            "#!/bin/sh\nbundle=\"\"\nprev=\"\"\nfor a in \"$@\"; do\n  if [ \"$prev\" = \"--bundle-out\" ]; then bundle=\"$a\"; fi\n  prev=\"$a\"\ndone\nprintf '%s' \"$bundle\" > \"{}\"\nprintf '{{\"schema\":\"lean-native.superopt-evolve.v1\",\"certified\":true}}' > \"$bundle\"\nprintf '{{\"status\":\"evolved\",\"acceptedRules\":2}}\\n'\n",
            bundle_seen.display()
        );
        let mock_bin = write_mock_helper(
            &dir,
            &script.replace(
                r#"{"schema":"lean-native.superopt-evolve.v1","certified":true}"#,
                include_str!("../tests/fixtures/empty_stochastic_bundle.json").trim(),
            ),
        );
        let prev_bin = std::env::var_os("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mock_bin);

        let store_dir = dir.join("store");
        let pack_out = dir.join("only_pack.tlpack");
        let mut store = TurboStore::open(Some(&store_dir)).unwrap();
        let res = run_superopt_evolve_command(
            &mut store,
            false,
            SuperoptEvolveArgs {
                target: "x86_64".to_string(),
                generations: None,
                seed: None,
                bundle_out: None,
                pack_out: Some(pack_out.clone()),
                input: PathBuf::from("canonical"),
            },
        );

        match prev_bin {
            Some(v) => std::env::set_var("LEAN_NATIVE_CORE_BIN", v),
            None => std::env::remove_var("LEAN_NATIVE_CORE_BIN"),
        }

        res.unwrap();
        assert!(pack_out.is_file());
        let seen_temp_bundle = PathBuf::from(fs::read_to_string(&bundle_seen).unwrap());
        assert!(!seen_temp_bundle.exists());

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_superopt_evolve_binds_lean_native_core_bin_digest_in_action_key() {
        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("digest_bind");
        let dir_a = dir.join("a");
        let dir_b = dir.join("b");
        fs::create_dir_all(&dir_a).unwrap();
        fs::create_dir_all(&dir_b).unwrap();
        let bin_a = write_mock_helper(&dir_a, "#!/bin/sh\n# variant A\nexit 0\n");
        let bin_b = write_mock_helper(&dir_b, "#!/bin/sh\n# variant B\nexit 0\n");
        let bundle_bytes = include_bytes!("../tests/fixtures/empty_stochastic_bundle.json").to_vec();
        let artifacts = vec![("superopt_evolve/bundle.json".to_string(), bundle_bytes)];
        let args = SuperoptEvolveArgs {
            target: "x86_64".to_string(),
            generations: Some(1),
            seed: Some(7),
            bundle_out: None,
            pack_out: None,
            input: PathBuf::from("canonical"),
        };

        let prev_bin = std::env::var_os("LEAN_NATIVE_CORE_BIN");
        let mut store_a = TurboStore::open(Some(&dir.join("store_a"))).unwrap();
        let mut store_b = TurboStore::open(Some(&dir.join("store_b"))).unwrap();

        std::env::set_var("LEAN_NATIVE_CORE_BIN", &bin_a);
        let sum_a = export_bundle_to_pack(&mut store_a, &args, &artifacts, 1, &dir.join("a.tlpack"));
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &bin_b);
        let sum_b = export_bundle_to_pack(&mut store_b, &args, &artifacts, 1, &dir.join("b.tlpack"));

        match prev_bin {
            Some(v) => std::env::set_var("LEAN_NATIVE_CORE_BIN", v),
            None => std::env::remove_var("LEAN_NATIVE_CORE_BIN"),
        }

        let sum_a = sum_a.unwrap();
        let sum_b = sum_b.unwrap();
        assert_ne!(
            sum_a.lean_native_core_bin_digest,
            sum_b.lean_native_core_bin_digest
        );
        assert_ne!(sum_a.action_key, sum_b.action_key);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_resolve_lean_native_core_bin_requires_exec_mode_and_does_not_shadow_path() {
        use std::os::unix::fs::PermissionsExt;

        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("exec_mode_path");
        let dir_nonexec = dir.join("p1_nonexec");
        let dir_mode0000 = dir.join("p2_mode0000");
        let dir_real = dir.join("p3_exec");
        fs::create_dir_all(&dir_nonexec).unwrap();
        fs::create_dir_all(&dir_mode0000).unwrap();
        fs::create_dir_all(&dir_real).unwrap();

        let nonexec_bin = dir_nonexec.join("lean-native-core");
        fs::write(&nonexec_bin, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(&nonexec_bin, fs::Permissions::from_mode(0o644)).unwrap();

        let mode0000_bin = dir_mode0000.join("lean-native-core");
        fs::write(&mode0000_bin, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(&mode0000_bin, fs::Permissions::from_mode(0o000)).unwrap();

        let real_bin = dir_real.join("lean-native-core");
        fs::write(&real_bin, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(&real_bin, fs::Permissions::from_mode(0o755)).unwrap();

        assert!(!is_executable_regular_file(&nonexec_bin));
        assert!(!is_executable_regular_file(&mode0000_bin));
        assert!(is_executable_regular_file(&real_bin));
        assert!(hash_binary_file(&nonexec_bin).is_err());
        assert!(hash_binary_file(&mode0000_bin).is_err());
        assert!(hash_binary_file(&real_bin).is_ok());

        // Non-executable earlier PATH entries must NOT shadow a later executable entry.
        // Uses pure `*_from` helpers so we never mutate process-wide `PATH` in parallel tests.
        let joined = std::env::join_paths([&dir_nonexec, &dir_mode0000, &dir_real]).unwrap();
        let resolved_opt = resolve_optional_lean_native_core_bin_from(None, Some(&joined));
        let resolved_res = resolve_lean_native_core_bin_from(None, Some(&joined));

        // Explicit non-executable / 0000 LEAN_NATIVE_CORE_BIN must fail closed (never fall back to PATH).
        let nonexec_opt = resolve_optional_lean_native_core_bin_from(
            Some(nonexec_bin.as_os_str()),
            Some(&joined),
        );
        let nonexec_res =
            resolve_lean_native_core_bin_from(Some(nonexec_bin.as_os_str()), Some(&joined));

        let m0_opt = resolve_optional_lean_native_core_bin_from(
            Some(mode0000_bin.as_os_str()),
            Some(&joined),
        );
        let m0_res =
            resolve_lean_native_core_bin_from(Some(mode0000_bin.as_os_str()), Some(&joined));

        // Empty search path with no explicit bin must fail closed (`None` / `Err`).
        let empty_dir = dir.join("p4_empty");
        fs::create_dir_all(&empty_dir).unwrap();
        assert!(resolve_optional_lean_native_core_bin_from(None, Some(empty_dir.as_os_str())).is_none());
        assert!(resolve_lean_native_core_bin_from(None, Some(empty_dir.as_os_str())).is_err());

        assert_eq!(resolved_opt.as_deref(), Some(real_bin.as_path()));
        assert_eq!(resolved_res.unwrap(), real_bin);
        assert!(nonexec_opt.is_none());
        assert!(nonexec_res.is_err());
        assert!(m0_opt.is_none());
        assert!(m0_res.is_err());

        let _ = fs::set_permissions(&mode0000_bin, fs::Permissions::from_mode(0o600));
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_export_bundle_rejects_post_exec_binary_digest_mutation() {
        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("post_exec_mutate");
        let mutating_bin = dir.join("mutating-core");
        // Rewrite self during `--verify-bundle` to simulate binary tampering mid-verification.
        let script = format!(
            "#!/bin/sh\nif [ \"$2\" = \"--verify-bundle\" ]; then\n  printf '# mutated\\n' >> \"{}\"\n  exit 0\nfi\nexit 0\n",
            mutating_bin.display()
        );
        fs::write(&mutating_bin, script).unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&mutating_bin, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let bundle_bytes = include_bytes!("../tests/fixtures/empty_stochastic_bundle.json").to_vec();
        let artifacts = vec![("superopt_evolve/bundle.json".to_string(), bundle_bytes)];
        let args = SuperoptEvolveArgs {
            target: "x86_64".to_string(),
            generations: Some(1),
            seed: Some(9),
            bundle_out: None,
            pack_out: None,
            input: PathBuf::from("canonical"),
        };

        let prev_bin = std::env::var_os("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mutating_bin);
        let mut store = TurboStore::open(Some(&dir.join("store"))).unwrap();
        let res = export_bundle_to_pack(&mut store, &args, &artifacts, 1, &dir.join("out.tlpack"));
        match prev_bin {
            Some(v) => std::env::set_var("LEAN_NATIVE_CORE_BIN", v),
            None => std::env::remove_var("LEAN_NATIVE_CORE_BIN"),
        }

        let err = res.expect_err("must reject verifier binary mutation during execution");
        assert!(
            err.to_string().contains("digest changed"),
            "unexpected error: {err}"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_hash_binary_file_detects_same_jiffy_equal_length_pwrite_tamper() {
        use std::io::{Seek, SeekFrom, Write};
        use std::os::unix::fs::PermissionsExt;

        let _guards = lock_lean_native_test_env();
        let dir = unique_test_dir("equal_len_pwrite");
        let bin = dir.join("tamper-core");
        let payload_a = b"#!/bin/sh\n# payload AAAA\nexit 0\n";
        let payload_b = b"#!/bin/sh\n# payload BBBB\nexit 0\n";
        assert_eq!(payload_a.len(), payload_b.len());

        fs::write(&bin, payload_a).unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();

        let digest_cached_a = hash_binary_file(&bin).unwrap();
        let digest_uncached_a = hash_binary_file_uncached(&bin).unwrap();
        assert_eq!(digest_cached_a, digest_uncached_a);

        // Equal-length in-place overwrite within the same kernel jiffy (no truncate, no size change).
        {
            let mut f = fs::OpenOptions::new().write(true).open(&bin).unwrap();
            f.seek(SeekFrom::Start(0)).unwrap();
            f.write_all(payload_b).unwrap();
            f.flush().unwrap();
        }
        assert_eq!(fs::metadata(&bin).unwrap().len(), payload_a.len() as u64);

        let digest_cached_b = hash_binary_file(&bin).unwrap();
        let digest_uncached_b = hash_binary_file_uncached(&bin).unwrap();
        assert_eq!(digest_cached_b, digest_uncached_b);
        assert_ne!(
            digest_cached_a, digest_cached_b,
            "racy-git 2s guard must prevent coarse-jiffy equal-length pwrite cache collisions"
        );

        // Also verify equal-length mid-exec self-tamper in export_bundle_to_pack fails closed.
        let mutating_bin = dir.join("equal-len-mutator");
        let script = format!(
            "#!/bin/sh\n# tag=AAAA\nif [ \"$2\" = \"--verify-bundle\" ]; then\n  printf 'BBBB' | dd of=\"{}\" bs=1 seek=16 conv=notrunc 2>/dev/null\n  exit 0\nfi\nexit 0\n",
            mutating_bin.display()
        );
        fs::write(&mutating_bin, &script).unwrap();
        fs::set_permissions(&mutating_bin, fs::Permissions::from_mode(0o755)).unwrap();
        let orig_len = fs::metadata(&mutating_bin).unwrap().len();

        let bundle_bytes = include_bytes!("../tests/fixtures/empty_stochastic_bundle.json").to_vec();
        let artifacts = vec![("superopt_evolve/bundle.json".to_string(), bundle_bytes)];
        let args = SuperoptEvolveArgs {
            target: "x86_64".to_string(),
            generations: Some(1),
            seed: Some(11),
            bundle_out: None,
            pack_out: None,
            input: PathBuf::from("canonical"),
        };
        let prev_bin = std::env::var_os("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mutating_bin);
        let mut store = TurboStore::open(Some(&dir.join("store"))).unwrap();
        let res = export_bundle_to_pack(&mut store, &args, &artifacts, 1, &dir.join("out.tlpack"));
        match prev_bin {
            Some(v) => std::env::set_var("LEAN_NATIVE_CORE_BIN", v),
            None => std::env::remove_var("LEAN_NATIVE_CORE_BIN"),
        }
        assert_eq!(
            fs::metadata(&mutating_bin).unwrap().len(),
            orig_len,
            "in-place tamper must preserve exact file length"
        );
        let err = res.expect_err("must reject equal-length in-place binary tamper during exec");
        assert!(
            err.to_string().contains("digest changed"),
            "unexpected error: {err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
