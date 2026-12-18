//! Dependency cones: the `.olean`s of a pinned dependency package that a trusted producer (a
//! default-branch build) kernel-replayed and published, so no later build replays or rebuilds
//! them. See `docs/dependency-cones.md`.
//!
//! A cone is keyed by [`dep_cone_keys`]: the Lean toolchain, the package's manifest name and
//! pinned revision, its Lake config bytes, the names of the packages its own manifest requires
//! with *their* keys, `[host_effects] trust`, and [`DEP_CONE_KEY_SCHEMA`]. Producer and
//! consumers compute it the same way in both trust domains.
//!
//! Installed cones live in the store (`<store>/dep-cones/<key>/`), outside the workspace. When a
//! DAG reaches a module an installed cone holds, it copies the cone's files into the dependency's
//! build directory (where Lean's `findOLean` looks for every module of that package) unless they
//! are already byte-identical there, and takes the module as an external `.olean`: no file a
//! pull request controls is trusted for what it claims to be. A cone module is never compiled,
//! nor taken from Lake's build directory with other bytes.
use super::*;
use std::io::Write;
use std::sync::{Arc, RwLock};

/// Bumped whenever what a key binds, or what a published cone means, changes.
pub(crate) const DEP_CONE_KEY_SCHEMA: &str = "turbo-lean-dep-cone-key-v1";
const DEP_CONE_ENTRY_SCHEMA: &str = "turbo-lean-dep-cone-entry-v1";
const DEP_CONE_PACK_ENTRY_SCHEMA: &str = "turbo-lean-dep-cone-pack-entry-v1";
const DEP_CONE_PACK_MAGIC: &[u8; 8] = b"TLCP\x00\x00\x00\x01";
/// Target uncompressed byte cap per cone pack shard (~8-10 MiB zstd, well under 100 MiB proxy limits).
pub(crate) const DEP_CONE_PACK_TARGET_BYTES: usize = 32 * 1024 * 1024;
const DEP_CONE_INDEX_SCHEMA: u32 = 1;
/// The files a cone module may carry, as suffixes of `<Module/Path>` under `lib/lean`: what Lean
/// loads, and the Lake trace and hash sidecars an importer's Lake trace is computed from.
pub(crate) const DEP_CONE_SUFFIXES: [&str; 13] = [
    "olean",
    "ilean",
    "olean.server",
    "olean.private",
    "ir",
    "ir.sig",
    "trace",
    "olean.hash",
    "ilean.hash",
    "olean.server.hash",
    "olean.private.hash",
    "ir.hash",
    "ir.sig.hash",
];

/// The manifest `kind` a cone file is published under.
pub(crate) fn dep_cone_file_kind(suffix: &str) -> &'static str {
    match suffix {
        "ilean" => "ilean",
        "trace" => "trace_log",
        s if s.ends_with(".hash") => "trace_log",
        _ => "olean",
    }
}

static DEP_CONE_STORE_ROOT: RwLock<Option<PathBuf>> = RwLock::new(None);

/// Enable dependency cones for this process, reading and installing them under `store_root`.
/// Without a root (library callers, most tests), no cone is ever consulted.
pub fn set_dep_cone_store_root(store_root: Option<&Path>) {
    if let Some(sr) = store_root { crate::shm_cache::register_store_root(sr); }
    if let Ok(mut g) = DEP_CONE_STORE_ROOT.write() { *g = store_root.map(Path::to_path_buf); }
}
fn dep_cone_store_root() -> Option<PathBuf> { DEP_CONE_STORE_ROOT.read().ok().and_then(|g| g.clone()) }
pub(crate) fn dep_cone_dir() -> Option<PathBuf> { dep_cone_store_root().map(|r| r.join("dep-cones")) }

fn cone_store_root_for(path: &Path) -> Option<PathBuf> {
    for sr in [
        dep_cone_store_root(),
        crate::shm_cache::configured_cache_root_env(),
        crate::shm_cache::persistent_cache_root(),
        Some(crate::shm_cache::cache_root()),
    ].into_iter().flatten() {
        let dc = sr.join("dep-cones");
        if path == dc || crate::db::rel_inside_store(&dc, path).is_ok() { return Some(sr); }
    }
    None
}

fn open_dep_cone_dir_fd(store_root: &Path, dir: &Path, create: bool) -> std::io::Result<fs::File> {
    let rel = crate::db::rel_inside_store(&store_root.join("dep-cones"), dir)?;
    let mut cur = crate::db::open_store_subdir_fd(store_root, "dep-cones", create)?;
    for comp in rel.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::Normal(seg) => cur = crate::db::child_directory(&cur, seg, create)?,
            _ => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal cone subdir")),
        }
    }
    Ok(cur)
}

fn open_dep_cone_or_regular_nofollow(path: &Path) -> std::io::Result<(fs::File, fs::Metadata)> {
    use std::os::unix::io::AsRawFd;
    if let Some(sr) = cone_store_root_for(path) {
        let parent = path.parent().ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "no parent"))?;
        let leaf = path.file_name().and_then(|s| s.to_str()).ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid cone leaf"))?;
        let (dfd, c) = (open_dep_cone_dir_fd(&sr, parent, false)?, crate::db::c_store_leaf(leaf)?);
        match crate::db::stat_in_dir_nofollow(&dfd, &c) {
            Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
            Err(e) => return Err(e),
            _ => {}
        }
        return crate::db::open_regular_at_nofollow(dfd.as_raw_fd(), &c);
    }
    crate::db::open_regular_nofollow(path)
}

/// Where an installed cone came from. An untrusted build uses only [`DepConeSource::Pinned`]
/// cones: those pulled with a source the pull request cannot choose (`[cache]` at a pinned
/// `--base`, or an explicit repository and endpoint). A trusted pull configured by the working
/// tree installs [`DepConeSource::Local`] cones, which only trusted builds use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepConeSource {
    Pinned,
    Local,
}

impl DepConeSource {
    fn dir_name(self) -> &'static str {
        match self {
            DepConeSource::Pinned => "pinned",
            DepConeSource::Local => "local",
        }
    }
}

/// `<store>/dep-cones/<source>`: the cones installed from `source`.
pub(crate) fn dep_cone_source_dir(source: DepConeSource) -> Option<PathBuf> {
    dep_cone_dir().map(|d| d.join(source.dir_name()))
}

/// The cone roots `cfg`'s builds may use, most trusted first.
fn usable_cone_roots(untrusted: bool) -> Vec<PathBuf> {
    let sources: &[DepConeSource] = if untrusted {
        &[DepConeSource::Pinned]
    } else {
        &[DepConeSource::Pinned, DepConeSource::Local]
    };
    sources
        .iter()
        .filter_map(|s| dep_cone_source_dir(*s))
        .collect()
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_git_rev(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// A dotted Lean module name made only of `[A-Za-z0-9_']` segments (no path traversal).
pub(crate) fn is_plain_module_name(m: &str) -> bool {
    !m.is_empty()
        && m.len() <= 512
        && m.split('.').all(|seg| {
            !seg.is_empty()
                && seg
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
        })
}

/// The manifest entry key of `module` in the cone `key`: what a producer publishes as the
/// module's `action_key` (with `key` as its `output_manifest_hash`).
pub(crate) fn dep_cone_entry_key(key: &str, module: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(DEP_CONE_ENTRY_SCHEMA.as_bytes());
    update_lp(&mut h, b"key", key.as_bytes());
    update_lp(&mut h, b"module", module.as_bytes());
    h.finalize().to_hex().to_string()
}

/// Whether a manifest entry is a dependency-cone module of `key`.
pub(crate) fn is_dep_cone_entry(action_key: &str, key: &str, module: &str) -> bool {
    is_hex64(key) && is_plain_module_name(module) && dep_cone_entry_key(key, module) == action_key
}

pub(crate) fn dep_cone_pack_module_name(shard_idx: usize) -> String {
    format!("DepConePack.s{shard_idx}")
}

pub(crate) fn dep_cone_pack_rel_path(shard_idx: usize) -> String {
    format!("thm:dep_cone_pack_v1/{shard_idx}")
}

pub(crate) fn dep_cone_pack_entry_key(key: &str, shard_idx: usize) -> String {
    let mut h = blake3::Hasher::new();
    h.update(DEP_CONE_PACK_ENTRY_SCHEMA.as_bytes());
    update_lp(&mut h, b"key", key.as_bytes());
    update_lp(&mut h, b"shard", &(shard_idx as u64).to_le_bytes());
    h.finalize().to_hex().to_string()
}

/// Returns `Some(shard_idx)` when `(action_key, key, module)` is a `dep-cone-pack-v1` manifest entry.
pub(crate) fn parse_dep_cone_pack_entry(
    action_key: &str,
    key: &str,
    module: &str,
) -> Option<usize> {
    if !is_hex64(key) {
        return None;
    }
    let idx: usize = module.strip_prefix("DepConePack.s")?.parse().ok()?;
    (dep_cone_pack_entry_key(key, idx) == action_key).then_some(idx)
}

/// The package's cone key and the manifest names of the packages it requires.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DepConeKey {
    pub key: String,
    pub package: String,
    pub requires: Vec<String>,
}

fn package_manifest_name(pkg: &PackageConfig) -> &str {
    if pkg.base_name.is_empty() {
        &pkg.name
    } else {
        &pkg.base_name
    }
}

/// Names of the packages `pkg_root/lake-manifest.json` lists (`Some(empty)` without a manifest,
/// `None` when it cannot be parsed).
fn own_manifest_requires(pkg_root: &Path) -> Option<(Vec<String>, Vec<u8>)> {
    let path = pkg_root.join("lake-manifest.json");
    let Ok(bytes) = fs::read(&path) else {
        return Some((Vec::new(), Vec::new()));
    };
    let v: serde_json::Value = serde_json::from_slice(&bytes).ok()?;
    let mut names = Vec::new();
    for p in v.get("packages")?.as_array()? {
        names.push(p.get("name")?.as_str()?.to_string());
    }
    names.sort();
    names.dedup();
    Some((names, bytes))
}

/// The cone key of every dependency package of `cfg` that can have one, by `pkg_root`.
///
/// A package qualifies when the root manifest pins it to a git revision and every package its
/// own manifest lists qualifies too (a package's `.olean`s are only meaningful against the exact
/// dependencies they were compiled with).
pub(crate) fn dep_cone_keys(cfg: &ProjectConfig) -> BTreeMap<PathBuf, DepConeKey> {
    let mut host_effects = splitter::normalized_policy_env_vec(splitter::TRUSTED_HOST_EFFECTS_ENV);
    // Verdicts reached under the built-in audit table (H-B11a' Mechanism B) are keyed by it too.
    host_effects.push(format!("audits:{}", splitter::audited_pinned_modules_policy()));
    let by_name: HashMap<&str, &PackageConfig> = cfg
        .dep_pkgs
        .iter()
        .map(|p| (package_manifest_name(p), p))
        .collect();
    let mut memo: HashMap<String, Option<DepConeKey>> = HashMap::new();
    fn key_of(
        cfg: &ProjectConfig,
        by_name: &HashMap<&str, &PackageConfig>,
        host_effects: &[String],
        name: &str,
        memo: &mut HashMap<String, Option<DepConeKey>>,
        visiting: &mut HashSet<String>,
    ) -> Option<DepConeKey> {
        if let Some(k) = memo.get(name) {
            return k.clone();
        }
        if !visiting.insert(name.to_string()) {
            return None;
        }
        let res = (|| {
            let pkg = *by_name.get(name)?;
            let rev =
                manifest_pinned_git_rev_for_pkg(cfg, &pkg.name, &pkg.base_name, &pkg.pkg_root)?;
            if !is_git_rev(rev) || cfg.lean_githash.trim().is_empty() {
                return None;
            }
            let (requires, manifest_bytes) = own_manifest_requires(&pkg.pkg_root)?;
            let mut h = blake3::Hasher::new();
            h.update(DEP_CONE_KEY_SCHEMA.as_bytes());
            update_lp(&mut h, b"lean_githash", cfg.lean_githash.trim().as_bytes());
            update_lp(
                &mut h,
                b"replay_version",
                &crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes(),
            );
            update_lp(&mut h, b"package", name.as_bytes());
            update_lp(&mut h, b"rev", rev.to_ascii_lowercase().as_bytes());
            for cfg_file in ["lakefile.lean", "lakefile.toml"] {
                match fs::read(pkg.pkg_root.join(cfg_file)) {
                    Ok(bytes) => update_lp(&mut h, cfg_file.as_bytes(), &bytes),
                    Err(_) => update_lp(&mut h, cfg_file.as_bytes(), b"\0absent"),
                }
            }
            update_lp(&mut h, b"lake-manifest.json", &manifest_bytes);
            for pat in host_effects {
                update_lp(&mut h, b"host_effects_trust", pat.as_bytes());
            }
            for req in &requires {
                if req == name {
                    return None;
                }
                let dep = key_of(cfg, by_name, host_effects, req, memo, visiting)?;
                update_lp(&mut h, b"requires", req.as_bytes());
                update_lp(&mut h, b"requires_key", dep.key.as_bytes());
            }
            Some(DepConeKey {
                key: h.finalize().to_hex().to_string(),
                package: name.to_string(),
                requires,
            })
        })();
        visiting.remove(name);
        memo.insert(name.to_string(), res.clone());
        res
    }
    let mut out = BTreeMap::new();
    for pkg in &cfg.dep_pkgs {
        let mut visiting = HashSet::new();
        if let Some(k) = key_of(
            cfg,
            &by_name,
            &host_effects,
            package_manifest_name(pkg),
            &mut memo,
            &mut visiting,
        ) {
            out.insert(pkg.pkg_root.clone(), k);
        }
    }
    out
}

/// One file of a cone module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct DepConeFile {
    pub blake3: String,
    pub size: u64,
}

/// `<store>/dep-cones/<key>/index.json`: what turbo-lean installed under `lib/lean/`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct DepConeIndex {
    pub schema: u32,
    pub key: String,
    pub package: String,
    /// Module -> suffix (`olean`, `ilean`, ...) -> file.
    pub modules: BTreeMap<String, BTreeMap<String, DepConeFile>>,
}

pub(crate) fn dep_cone_key_dir(root: &Path, key: &str) -> PathBuf {
    root.join(key)
}

pub(crate) fn dep_cone_lib_dir(root: &Path, key: &str) -> PathBuf {
    dep_cone_key_dir(root, key).join("lib").join("lean")
}

pub(crate) fn dep_cone_file_path(lib_dir: &Path, module: &str, suffix: &str) -> PathBuf {
    lib_dir.join(format!("{}.{suffix}", module_name_to_rel_slash(module)))
}

fn read_index_strict(store_root: &Path, root: &Path, key: &str) -> std::io::Result<Option<DepConeIndex>> {
    use std::os::unix::io::AsRawFd;
    if !is_hex64(key) { return Ok(None); }
    let key_fd = match open_dep_cone_dir_fd(store_root, &dep_cone_key_dir(root, key), false) {
        Ok(fd) => fd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let idx_c = crate::db::c_store_leaf("index.json")?;
    match crate::db::stat_in_dir_nofollow(&key_fd, &idx_c) {
        Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
        _ => {}
    }
    let (mut f, _) = match crate::db::open_regular_at_nofollow(key_fd.as_raw_fd(), &idx_c) {
        Ok(p) => p,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut f, &mut bytes)?;
    let Ok(idx) = serde_json::from_slice::<DepConeIndex>(&bytes) else { return Ok(None); };
    Ok((idx.schema == DEP_CONE_INDEX_SCHEMA
        && idx.key == key
        && idx.modules.keys().all(|m| is_plain_module_name(m))
        && idx.modules.values().all(|files| {
            files.contains_key("olean")
                && files.iter().all(|(s, f)| DEP_CONE_SUFFIXES.contains(&s.as_str()) && is_hex64(&f.blake3))
        }))
    .then_some(idx))
}

fn read_index(root: &Path, key: &str) -> Option<DepConeIndex> {
    let sr = cone_store_root_for(root)?;
    read_index_strict(&sr, root, key).ok().flatten()
}

/// `(len, mtime_ns, ino)` of a regular, non-symlink file.
/// `(len, mtime_ns, ino, ctime_ns)` of a regular, non-symlink file. `ctime` cannot be set back
/// by a writer, so an in-place rewrite always changes the signature.
type FileSig = (u64, i128, u64, i128);

fn file_sig(path: &Path) -> Option<FileSig> {
    let (_, m) = open_dep_cone_or_regular_nofollow(path).ok()?;
    if !m.file_type().is_file() {
        return None;
    }
    let mtime = m
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as i128)
        .unwrap_or(0);
    #[cfg(unix)]
    let (ino, ctime) = {
        use std::os::unix::fs::MetadataExt;
        (m.ino(), i128::from(m.ctime()) * 1_000_000_000 + i128::from(m.ctime_nsec()))
    };
    #[cfg(not(unix))]
    let (ino, ctime) = (0, 0);
    Some((m.len(), mtime, ino, ctime))
}

pub(crate) fn blake3_file(path: &Path) -> Result<String> {
    let (mut f, _) = open_dep_cone_or_regular_nofollow(path)?;
    let mut h = blake3::Hasher::new();
    std::io::copy(&mut f, &mut h)?;
    Ok(h.finalize().to_hex().to_string())
}

static VERIFIED_FILES: OnceLock<Mutex<HashMap<PathBuf, (FileSig, String)>>> =
    OnceLock::new();

pub(crate) fn record_verified_file(path: &Path, blake3_hex: &str) {
    if let Some(sig) = file_sig(path) {
        let memo = VERIFIED_FILES.get_or_init(|| Mutex::new(HashMap::new()));
        if let Ok(mut g) = memo.lock() {
            g.insert(path.to_path_buf(), (sig, blake3_hex.to_string()));
        }
    }
}

/// Whether `path` is a regular file holding exactly `want` (re-hashed whenever its stat changes).
fn file_matches(path: &Path, want: &DepConeFile) -> bool {
    let Some(sig) = file_sig(path) else {
        return false;
    };
    if sig.0 != want.size {
        return false;
    }
    let memo = VERIFIED_FILES.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(g) = memo.lock() {
        if let Some((s, h)) = g.get(path) {
            if *s == sig {
                return *h == want.blake3;
            }
        }
    }
    let Ok(actual) = blake3_file(path) else {
        return false;
    };
    if file_sig(path) != Some(sig) {
        return false;
    }
    let ok = actual == want.blake3;
    if let Ok(mut g) = memo.lock() {
        g.insert(path.to_path_buf(), (sig, actual));
    }
    ok
}

/// A local file already holding `want` for `module`'s `suffix` in cone `key`: the store copy,
/// else the package's build directory (content-addressed, so either may be reused instead of
/// downloading).
pub(crate) fn local_dep_cone_file(
    cfg: &ProjectConfig,
    key: &DepConeKey,
    pkg_root: &Path,
    module: &str,
    suffix: &str,
    want: &DepConeFile,
) -> Option<PathBuf> {
    for source in [DepConeSource::Pinned, DepConeSource::Local] {
        let root = dep_cone_source_dir(source)?;
        let store_copy = dep_cone_file_path(&dep_cone_lib_dir(&root, &key.key), module, suffix);
        if file_matches(&store_copy, want) {
            return Some(store_copy);
        }
    }
    let lake_copy = dep_cone_file_path(&package_lib_dir(cfg, pkg_root)?, module, suffix);
    file_matches(&lake_copy, want).then_some(lake_copy)
}

/// A cone that every consumer of `cfg` uses.
#[derive(Debug, Clone)]
pub(crate) struct IncludedDepCone {
    pub key: String,
    pub package: String,
    pub pkg_root: PathBuf,
    pub lib_dir: PathBuf,
    pub index: Arc<DepConeIndex>,
}

/// The installed, intact cones of `cfg`'s dependency packages, closed under package
/// requirements, and which cone owns each module.
#[derive(Debug, Clone, Default)]
pub(crate) struct DepConeSet {
    pub cones: Vec<IncludedDepCone>,
    owner: HashMap<String, usize>,
    /// Module names two included cones both hold: using one fails closed.
    ambiguous: HashSet<String>,
}

impl DepConeSet {
    pub(crate) fn is_empty(&self) -> bool {
        self.cones.is_empty()
    }

    pub(crate) fn lib_dirs(&self) -> Vec<PathBuf> {
        self.cones.iter().map(|c| c.lib_dir.clone()).collect()
    }

    /// The cone holding `module`; an error when two cones hold it.
    pub(crate) fn owner(&self, module: &str) -> Result<Option<&IncludedDepCone>> {
        anyhow::ensure!(
            !self.ambiguous.contains(module),
            "Module `{module}` is in two dependency cones: fail-closed"
        );
        Ok(self.owner.get(module).map(|&i| &self.cones[i]))
    }
}

/// The dependency cones every consumer of `cfg` uses (empty unless
/// [`set_dep_cone_store_root`] enabled them). Every file is checked on each call (by stat, and
/// re-hashed when its stat changed), so a cone damaged since it was installed is dropped.
pub(crate) fn dep_cone_set(cfg: &ProjectConfig) -> Arc<DepConeSet> {
    dep_cone_set_for(cfg, cfg.is_untrusted)
}

/// [`dep_cone_set`] for a build whose trust mode is `untrusted || cfg.is_untrusted`. Cones are
/// unsigned, so none is used while `TURBO_LEAN_PACK_TRUSTED_PUBKEY` requires signed imports.
pub(crate) fn dep_cone_set_for(cfg: &ProjectConfig, untrusted: bool) -> Arc<DepConeSet> {
    if std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
        .ok()
        .is_some_and(|s| !s.trim().is_empty())
    {
        return Arc::new(DepConeSet::default());
    }
    let roots: Vec<PathBuf> = usable_cone_roots(untrusted || cfg.is_untrusted)
        .into_iter()
        .filter(|r| cone_store_root_for(r).is_some_and(|sr| open_dep_cone_dir_fd(&sr, r, false).is_ok()))
        .collect();
    if roots.is_empty() || cfg.dep_pkgs.is_empty() {
        return Arc::new(DepConeSet::default());
    }
    let keys = dep_cone_keys(cfg);
    Arc::new(load_dep_cone_set(cfg, &roots, &keys))
}

fn load_dep_cone_set(
    cfg: &ProjectConfig,
    roots: &[PathBuf],
    keys: &BTreeMap<PathBuf, DepConeKey>,
) -> DepConeSet {
    // Candidate cones whose every file is intact.
    let mut candidates: BTreeMap<String, IncludedDepCone> = BTreeMap::new();
    let mut requires: HashMap<String, Vec<String>> = HashMap::new();
    let mut damaged: HashSet<String> = HashSet::new();
    for (pkg_root, k) in keys {
        // The first root holding an intact copy of the cone (a damaged one is skipped).
        let mut found = None;
        let mut saw_damaged = false;
        for root in roots {
            let Some(index) = read_index(root, &k.key) else {
                continue;
            };
            if index.package != k.package || index.modules.is_empty() {
                continue;
            }
            let lib_dir = dep_cone_lib_dir(root, &k.key);
            let intact = index.modules.iter().all(|(m, files)| {
                !is_builtin_toolchain_module(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), m)
                    && files.iter().all(|(suffix, f)| {
                        file_matches(&dep_cone_file_path(&lib_dir, m, suffix), f)
                    })
            });
            if intact {
                found = Some((lib_dir, index));
                break;
            }
            saw_damaged = true;
            eprintln!(
                "[turbo-lean] warning: dependency cone {} of `{}` in {} is damaged; not using it",
                k.key,
                k.package,
                root.display()
            );
        }
        let Some((lib_dir, index)) = found else {
            if saw_damaged {
                damaged.insert(k.package.clone());
            }
            continue;
        };
        requires.insert(k.package.clone(), k.requires.clone());
        candidates.insert(
            k.package.clone(),
            IncludedDepCone {
                key: k.key.clone(),
                package: k.package.clone(),
                pkg_root: pkg_root.clone(),
                lib_dir,
                index: Arc::new(index),
            },
        );
    }
    // A cone is usable only when no manifest-required package has a damaged cone on disk and
    // every `.olean` import of its modules resolves within the intact cones or toolchain
    // (a manifest-listed package like Mathlib's `Cli` with 0 imported modules has no cone).
    let tc_search_dirs: Vec<PathBuf> = vec![cfg.toolchain_lib_lean.clone()];
    loop {
        let available_modules: HashSet<&str> = candidates
            .values()
            .flat_map(|c| c.index.modules.keys().map(String::as_str))
            .collect();
        let drop: Vec<String> = candidates
            .iter()
            .filter(|(p, cone)| {
                if requires
                    .get(*p)
                    .is_some_and(|reqs| reqs.iter().any(|r| damaged.contains(r)))
                {
                    return true;
                }
                cone.index.modules.keys().any(|m| {
                    let olean = dep_cone_file_path(&cone.lib_dir, m, "olean");
                    let Ok((imps, _)) = read_olean_binary_imports_cached(&olean) else {
                        return true;
                    };
                    imps.iter().any(|i| {
                        !available_modules.contains(i.module.as_str())
                            && !is_unshadowed_toolchain_olean_import(
                                cfg,
                                &tc_search_dirs,
                                &i.module,
                                false,
                            )
                            && !is_builtin_toolchain_module(
                                &cfg.toolchain_lib_lean,
                                Some(&cfg.lean_githash),
                                &i.module,
                            )
                    })
                })
            })
            .map(|(p, _)| p.clone())
            .collect();
        if drop.is_empty() {
            break;
        }
        for p in drop {
            candidates.remove(&p);
            damaged.insert(p);
        }
    }
    let mut set = DepConeSet::default();
    for cone in candidates.into_values() {
        let idx = set.cones.len();
        for m in cone.index.modules.keys() {
            if set.owner.insert(m.clone(), idx).is_some() {
                set.ambiguous.insert(m.clone());
            }
        }
        set.cones.push(cone);
    }
    set
}

/// The build directory a dependency package's `.olean`s live in.
fn package_lib_dir(cfg: &ProjectConfig, pkg_root: &Path) -> Option<PathBuf> {
    package_by_root(cfg, pkg_root).map(|p| p.build_root().join(&p.lean_lib_dir))
}

/// Whether turbo-lean may write `rel` under the dependency package `pkg_root`: a package of this
/// workspace that is not opted out of writes, reached without a symlink below the workspace (a
/// pull request controls the workspace and could point one anywhere).
fn may_materialize_into(cfg: &ProjectConfig, pkg_root: &Path, dest: &Path) -> bool {
    let Some(canon_root) = canonicalize_dir_cached(&cfg.root_pkg.pkg_root) else {
        return false;
    };
    let Ok(canon_pkg) = pkg_root.canonicalize() else {
        return false;
    };
    if package_is_read_only(&canon_root, &canon_pkg) {
        return false;
    }
    // Every existing component from the workspace root down to the file must be a real
    // directory (the file itself is replaced by rename, never written through).
    let Ok(rel) = dest.strip_prefix(&cfg.root_pkg.pkg_root) else {
        return false;
    };
    let mut cur = cfg.root_pkg.pkg_root.clone();
    let comps: Vec<_> = rel.components().collect();
    for (i, c) in comps.iter().enumerate() {
        let std::path::Component::Normal(seg) = c else {
            return false;
        };
        cur.push(seg);
        if i + 1 == comps.len() {
            break;
        }
        match fs::symlink_metadata(&cur) {
            Ok(m) if m.file_type().is_dir() => {}
            Ok(_) => return false,
            Err(_) => break,
        }
    }
    true
}

/// Make the dependency build directory hold exactly the cone's files of `module` (copying
/// them from the store when they differ), so Lean loads what the producer verified.
fn materialize_cone_module(
    cfg: &ProjectConfig,
    cone: &IncludedDepCone,
    module: &str,
) -> Result<Option<PathBuf>> {
    let Some(lib_dir) = package_lib_dir(cfg, &cone.pkg_root) else {
        return Ok(None);
    };
    let Some(files) = cone.index.modules.get(module) else {
        return Ok(None);
    };
    let mut changed = false;
    for suffix in DEP_CONE_SUFFIXES {
        let dest = dep_cone_file_path(&lib_dir, module, suffix);
        match files.get(suffix) {
            Some(f) => {
                if file_matches(&dest, f) {
                    continue;
                }
                if !may_materialize_into(cfg, &cone.pkg_root, &dest) {
                    return Ok(None);
                }
                let src = dep_cone_file_path(&cone.lib_dir, module, suffix);
                anyhow::ensure!(
                    file_matches(&src, f),
                    "Dependency cone file {} is damaged: fail-closed",
                    src.display()
                );
                copy_file_atomically(&src, &dest, 0o644)?;
                changed = true;
                anyhow::ensure!(
                    file_matches(&dest, f),
                    "Materialized dependency cone file {} changed: fail-closed",
                    dest.display()
                );
            }
            None => {
                if fs::symlink_metadata(&dest).is_ok() {
                    if !may_materialize_into(cfg, &cone.pkg_root, &dest) {
                        return Ok(None);
                    }
                    fs::remove_file(&dest)?;
                    changed = true;
                }
            }
        }
    }
    // Native outputs Lake compiled from the replaced `.olean` no longer describe it.
    if changed {
        if let Some(pkg) = package_by_root(cfg, &cone.pkg_root) {
            let ir_dir = pkg.build_root().join(&pkg.ir_dir);
            for suffix in ["c", "c.hash"] {
                let p = dep_cone_file_path(&ir_dir, module, suffix);
                if fs::symlink_metadata(&p).is_ok() && may_materialize_into(cfg, &cone.pkg_root, &p)
                {
                    fs::remove_file(&p)?;
                }
            }
        }
    }
    Ok(Some(dep_cone_file_path(&lib_dir, module, "olean")))
}

/// The `(module, .olean)` closure of `imp` when an included dependency cone holds it, with the
/// cone's files materialized in the dependency build directories. `Ok(None)` when no cone holds
/// `imp`, or when the files cannot be materialized (read-only or symlinked package): the caller
/// then falls back to its other sources, which [`guard_dep_cone_lake_closure`] and the DAG's
/// node guard hold to the cone's bytes.
///
/// Fails closed on a root-package module of a cone module's name, on two cones holding the same
/// module, and on an import no cone or toolchain provides.
pub(super) fn collect_dep_cone_closure(
    cfg: &ProjectConfig,
    set: &DepConeSet,
    imp: &str,
    untrusted: bool,
    memo: &mut DepClosureMemo,
) -> Result<Option<Vec<(String, PathBuf)>>> {
    let Some(cone) = set.owner(imp)? else {
        return Ok(None);
    };
    if let Some(cached) = memo.dep_cone_closure.get(imp) {
        return Ok(cached.clone());
    }
    let res = (|| -> Result<Option<Vec<(String, PathBuf)>>> {
        let mut out: Vec<(String, PathBuf)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut stack = vec![imp.to_string()];
        while let Some(m) = stack.pop() {
            if !seen.insert(m.clone()) {
                continue;
            }
            if let Some(cached) = memo.dep_cone_closure.get(&m).cloned() {
                let Some(pairs) = cached else {
                    return Ok(None);
                };
                for (cm, cp) in pairs {
                    seen.insert(cm.clone());
                    out.push((cm, cp));
                }
                continue;
            }
            let Some(owner) = set.owner(&m)? else {
                anyhow::bail!(
                    "Dependency cone of `{}` is incomplete: no cone holds `{m}`, which it imports: fail-closed",
                    cone.package
                );
            };
            anyhow::ensure!(
                memo.resolve_root_pkg_importable(cfg, &m).is_none(),
                "Root package module `{m}` has the name of a module of the dependency cone of `{}`: fail-closed",
                owner.package
            );
            let Some(olean) = materialize_cone_module(cfg, owner, &m)? else {
                return Ok(None);
            };
            // Lean loads the first search-path directory holding the module's root namespace:
            // that must be the file just checked, not one a workspace planted earlier on the path.
            let search = memo
                .dep_cone_search_dirs
                .get_or_insert_with(|| {
                    let (lp, _) = build_lean_search_path(cfg, untrusted || cfg.is_untrusted);
                    let mut dirs: Vec<PathBuf> = std::env::split_paths(&lp).collect();
                    dirs.push(cfg.toolchain_lib_lean.clone());
                    dirs
                })
                .clone();
            let resolved = resolve_olean_along_search_dirs(&search, &m);
            anyhow::ensure!(
                resolved.as_deref() == Some(olean.as_path()),
                "Dependency cone module `{m}` of `{}` would be loaded from {} instead of its cone file {}: fail-closed",
                owner.package,
                resolved
                    .as_deref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "nowhere".into()),
                olean.display()
            );
            let (imports, _) = read_olean_binary_imports_cached(&olean)?;
            out.push((m.clone(), olean));
            for i in imports {
                if seen.contains(&i.module) {
                    continue;
                }
                if set.owner(&i.module)?.is_some() {
                    stack.push(i.module);
                } else if !memo.is_unshadowed_toolchain(cfg, &i.module) {
                    anyhow::bail!(
                        "Dependency cone module `{m}` of `{}` imports `{}`, which neither a cone nor the toolchain provides: fail-closed",
                        owner.package,
                        i.module
                    );
                }
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out.dedup_by(|a, b| a.0 == b.0);
        Ok(Some(out))
    })();
    let res = res?;
    memo.dep_cone_closure.insert(imp.to_string(), res.clone());
    Ok(res)
}

/// A closure of Lake build outputs (fresh or prebuilt) may contain cone modules only with the
/// cone's exact bytes: Lean loads one file per module.
pub(super) fn guard_dep_cone_lake_closure(
    set: &DepConeSet,
    pairs: &[(String, PathBuf)],
) -> Result<()> {
    if set.is_empty() {
        return Ok(());
    }
    for (m, olean) in pairs {
        let Some(cone) = set.owner(m)? else {
            continue;
        };
        let files = &cone.index.modules[m];
        for suffix in DEP_CONE_SUFFIXES {
            let p = olean.with_extension(suffix);
            let same = match files.get(suffix) {
                Some(f) => file_matches(&p, f),
                None => fs::symlink_metadata(&p).is_err(),
            };
            anyhow::ensure!(
                same,
                "Lake's `{}` differs from the dependency cone {} of `{}`, which Lean must load instead: fail-closed. Build without dependency cones (`TURBO_LEAN_NO_DEP_CONES=1`) or remove the dependency's build outputs",
                p.display(),
                cone.key,
                cone.package
            );
        }
    }
    Ok(())
}

/// One module of a cone being installed: its files, already fetched and BLAKE3-checked into
/// staging paths, and the producer's `@[csimp]` observation (JSON) when published.
#[derive(Debug, Clone)]
pub(crate) struct DepConeInstallModule {
    pub module: String,
    pub files: BTreeMap<String, (DepConeFile, PathBuf)>,
    pub csimp_posture: Option<Vec<u8>>,
    /// The import-closure environment digest the producer's replay or audit authority was
    /// granted under. Authority is recorded only when the consumer's closure has exactly it.
    pub env_digest: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DepConeInstallReport {
    pub cones: usize,
    pub modules: usize,
    pub files_written: usize,
    pub replay_authority_rows: usize,
    /// Modules installed without authority: their closure differs from the producer's, so a
    /// build replays them.
    #[serde(default)]
    pub modules_without_authority: usize,
    pub csimp_observations: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dropped_modules: Vec<String>,
}

fn copy_file_atomically(src: &Path, dest: &Path, mode: u32) -> Result<()> {
    let parent = dest.parent().context("cone file has no parent")?;
    let leaf = dest.file_name().and_then(|s| s.to_str()).context("invalid cone dest leaf")?;
    let (mut sf, _) = open_dep_cone_or_regular_nofollow(src)?;
    if !parent.as_os_str().is_empty() && !parent.exists() {
        fs::create_dir_all(parent)?;
    }
    let pfd = crate::db::open_dir_fd(parent, true)?;
    Ok(crate::db::write_in_dir_fd_nofollow(&pfd, None, leaf, mode, false, |df| {
        std::io::copy(&mut sf, df).map(|_| ())
    })?)
}

/// Install fetched cones for `cfg` into the store, record replay authority for their modules and
/// store their `@[csimp]` observations under every domain in `csimp_domains`.
///
/// `cones` maps a cone key (one of [`dep_cone_keys`]`(cfg)`) to its modules. A module is kept
/// only when every module it imports comes from a cone being installed or already installed, or
/// from the toolchain; the rest are reported in `dropped_modules`.
pub(crate) fn install_dep_cones(
    store: &mut TurboStore,
    cfg: &ProjectConfig,
    source: DepConeSource,
    cones: BTreeMap<String, Vec<DepConeInstallModule>>,
    csimp_domains: &[&str],
) -> Result<DepConeInstallReport> {
    let mut report = DepConeInstallReport::default();
    anyhow::ensure!(
        !cfg.is_untrusted || source == DepConeSource::Pinned,
        "An untrusted install takes dependency cones only from a pinned source"
    );
    let Some(cone_sr) = dep_cone_store_root() else {
        return Ok(report);
    };
    let root = cone_sr.join("dep-cones").join(source.dir_name());
    if let Err(e) = open_dep_cone_dir_fd(&cone_sr, &root, !cones.is_empty()) {
        if cones.is_empty() && e.kind() == std::io::ErrorKind::NotFound {
            return Ok(report);
        }
        return Err(e.into());
    }
    let keys = dep_cone_keys(cfg);
    let by_key: HashMap<&str, &DepConeKey> = keys.values().map(|k| (k.key.as_str(), k)).collect();
    // Owner map over what is installed already and what arrives now.
    let existing = dep_cone_set(cfg);
    let mut available: HashMap<String, String> = HashMap::new();
    for cone in &existing.cones {
        for m in cone.index.modules.keys() {
            available.insert(m.clone(), cone.key.clone());
        }
    }
    let mut pending: BTreeMap<String, (String, DepConeInstallModule)> = BTreeMap::new();
    for (key, modules) in cones {
        anyhow::ensure!(
            by_key.contains_key(key.as_str()),
            "Dependency cone {key} is not a cone of this project's packages"
        );
        for m in modules {
            anyhow::ensure!(
                is_plain_module_name(&m.module)
                    && m.files.contains_key("olean")
                    && m.files
                        .keys()
                        .all(|s| DEP_CONE_SUFFIXES.contains(&s.as_str()))
                    && !is_builtin_toolchain_module(
                        &cfg.toolchain_lib_lean,
                        Some(&cfg.lean_githash),
                        &m.module
                    ),
                "Invalid dependency cone module `{}`",
                m.module
            );
            if let Some(prev) = available.get(&m.module) {
                anyhow::ensure!(
                    *prev == key,
                    "Module `{}` is published in two dependency cones: fail-closed",
                    m.module
                );
            }
            available.insert(m.module.clone(), key.clone());
            pending.insert(m.module.clone(), (key.clone(), m));
        }
    }
    // Drop modules whose import closure leaves the cones (fixpoint: dropping one may strand
    // others).
    let mut imports_of: HashMap<String, Vec<String>> = HashMap::new();
    for (m, (_, im)) in &pending {
        let (_, olean_src) = &im.files["olean"];
        let (imps, _) = read_olean_binary_imports_cached(olean_src)
            .with_context(|| format!("Unreadable `.olean` header of cone module `{m}`"))?;
        imports_of.insert(m.clone(), imps.into_iter().map(|i| i.module).collect());
    }
    let search_dirs: Vec<PathBuf> = vec![cfg.toolchain_lib_lean.clone()];
    loop {
        let stranded: Vec<String> = pending
            .keys()
            .filter(|m| {
                imports_of[*m].iter().any(|i| {
                    !available.contains_key(i)
                        && !is_unshadowed_toolchain_olean_import(cfg, &search_dirs, i, false)
                        && !is_builtin_toolchain_module(
                            &cfg.toolchain_lib_lean,
                            Some(&cfg.lean_githash),
                            i,
                        )
                })
            })
            .cloned()
            .collect();
        if stranded.is_empty() {
            break;
        }
        for m in stranded {
            pending.remove(&m);
            available.remove(&m);
            report.dropped_modules.push(m);
        }
    }
    report.dropped_modules.sort();
    // Write the files, then each cone's index (the index is what makes a file count).
    let mut per_key: BTreeMap<String, Vec<DepConeInstallModule>> = BTreeMap::new();
    for (_, (key, m)) in pending {
        per_key.entry(key).or_default().push(m);
    }
    let mut installed_modules: Vec<(String, PathBuf, Option<Vec<u8>>, Option<String>)> =
        Vec::new();
    for (key, modules) in per_key {
        let k = by_key[key.as_str()];
        let key_dir = dep_cone_key_dir(&root, &key);
        let lib_dir = dep_cone_lib_dir(&root, &key);
        let key_fd = open_dep_cone_dir_fd(&cone_sr, &key_dir, true)?;
        let _ = open_dep_cone_dir_fd(&cone_sr, &lib_dir, true)?;
        let mut index = read_index_strict(&cone_sr, &root, &key)?.unwrap_or_else(|| DepConeIndex {
            schema: DEP_CONE_INDEX_SCHEMA,
            key: key.clone(),
            package: k.package.clone(),
            modules: BTreeMap::new(),
        });
        anyhow::ensure!(
            index.package == k.package,
            "Dependency cone {key} names another package"
        );
        for m in modules {
            let mut entry = BTreeMap::new();
            for suffix in DEP_CONE_SUFFIXES {
                let dest = dep_cone_file_path(&lib_dir, &m.module, suffix);
                let (dest_parent, dest_leaf) = (dest.parent().context("cone parent")?, dest.file_name().and_then(|s| s.to_str()).context("cone leaf")?);
                let leaf_c = crate::db::c_store_leaf(dest_leaf)?;
                match m.files.get(suffix) {
                    Some((f, src)) => {
                        let pfd = open_dep_cone_dir_fd(&cone_sr, dest_parent, true)?;
                        match crate::db::stat_in_dir_nofollow(&pfd, &leaf_c) {
                            Ok((mode, _, _)) if (mode & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()),
                            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
                            _ => {}
                        }
                        if !file_matches(&dest, f) {
                            anyhow::ensure!(file_matches(src, f), "Staged file of cone module `{}` changed", m.module);
                            let (mut sf, _) = crate::db::open_regular_nofollow(src)?;
                            crate::db::write_in_dir_fd_nofollow(&pfd, None, dest_leaf, 0o444, true, |df| std::io::copy(&mut sf, df).map(|_| ()))?;
                            record_verified_file(&dest, &f.blake3);
                            report.files_written += 1;
                        }
                        entry.insert(suffix.to_string(), f.clone());
                    }
                    None => match open_dep_cone_dir_fd(&cone_sr, dest_parent, false) {
                        Ok(pfd) => match crate::db::stat_in_dir_nofollow(&pfd, &leaf_c) {
                            Ok((mode, _, _)) if (mode & libc::S_IFMT) == libc::S_IFREG => crate::db::unlinkat_in_dir(&pfd, &leaf_c)?,
                            Ok(_) => return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()),
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                            Err(e) => return Err(e.into()),
                        },
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                        Err(e) => return Err(e.into()),
                    },
                }
            }
            index.modules.insert(m.module.clone(), entry);
            installed_modules.push((m.module.clone(), dep_cone_file_path(&lib_dir, &m.module, "olean"), m.csimp_posture.clone(), m.env_digest.clone()));
            report.modules += 1;
        }
        let idx_bytes = serde_json::to_vec(&index)?;
        crate::db::write_in_dir_fd_nofollow(&key_fd, None, "index.json", 0o644, true, |df| df.write_all(&idx_bytes))?;
        report.cones += 1;
    }
    record_dep_cone_authority(store, cfg, source, &installed_modules, csimp_domains, &mut report)?;
    Ok(report)
}

/// Replay authority and `csimp` observations a dependency-cone install grants (C05 selection
/// extraction, hashed in `VERIFIER_RUST_BOUNDARY`). Decides which installed cone modules get a
/// replay row: only from a pinned source; only a module the cone set owns that has no allowed
/// FFI; only when its replay closure resolves entirely to cone files and its environment digest
/// equals the one the producer published.
fn record_dep_cone_authority(
    store: &mut TurboStore,
    cfg: &ProjectConfig,
    source: DepConeSource,
    installed_modules: &[(String, PathBuf, Option<Vec<u8>>, Option<String>)],
    csimp_domains: &[&str],
    report: &mut DepConeInstallReport,
) -> Result<()> {
    // Only a pinned source vouches for authority: a local install's source was chosen by the
    // working tree, and replay authority is global to the store, so its modules stay replayed.
    if installed_modules.is_empty() || source != DepConeSource::Pinned {
        report.modules_without_authority += installed_modules.len();
        return Ok(());
    }
    // Replay authority: the producer replayed (or audited) each module against the closure whose
    // environment digest it published. Record it only when this closure resolves entirely to
    // intact cone files and has exactly that digest; otherwise a build replays the module.
    let set = dep_cone_set(cfg);
    let cone_dirs: Vec<PathBuf> = set.lib_dirs();
    let mut lp_dirs = cone_dirs.clone();
    lp_dirs.push(cfg.toolchain_lib_lean.clone());
    let lean_path = std::env::join_paths(&lp_dirs)?
        .to_string_lossy()
        .to_string();
    let disallowed = project_disallowed_replay_store_roots(cfg);
    let mut replay = ReplayLookupBatchCache::new(store, cfg, &lean_path);
    for (module, olean, csimp, producer_env) in installed_modules {
        if set.owner(module).ok().flatten().is_none()
            || crate::splitter::module_has_allowed_ffi(module)
        {
            continue;
        }
        let Ok((root_id, env_dig)) = replay.compute_env_digest_and_root(cfg, olean, false) else {
            report.modules_without_authority += 1;
            continue;
        };
        let closure_in_cones = replay.replay_closure(root_id).is_some_and(|c| {
            c.non_tc_mods
                .iter()
                .all(|(_, p, _)| cone_dirs.iter().any(|d| p.starts_with(d)))
        });
        if !closure_in_cones || producer_env.as_deref() != Some(env_dig.as_str()) {
            report.modules_without_authority += 1;
            continue;
        }
        let dig = compute_replayed_olean_ilean_digest(olean)?;
        // Count rows actually written: a store without replay authority declines them.
        report.replay_authority_rows += usize::from(store.record_kernel_replayed_olean(
            &dig,
            &env_dig,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
            module,
            &disallowed,
        )?);
        if let Some(bytes) = csimp {
            if crate::kernel::parse_compiled_csimp_observation_json(bytes).is_err() {
                continue;
            }
            let full = compute_module_artifact_tier_digests_with_policy(olean, true)?.full;
            for domain in csimp_domains {
                store_csimp_observation_bytes(store, &cfg.lean_githash, &full, bytes, domain)?;
            }
            report.csimp_observations += 1;
        }
    }
    Ok(())
}

pub(crate) fn store_csimp_observation_bytes(
    store: &mut TurboStore,
    toolchain: &str,
    olean_digest: &str,
    bytes: &[u8],
    trust_domain: &str,
) -> Result<()> {
    let action_key = crate::zygote::csimp_observation_cache_action_key(olean_digest);
    if store
        .get_cached_action(&action_key, trust_domain)?
        .is_some()
    {
        return Ok(());
    }
    let blob_hash = blake3::hash(bytes).to_hex().to_string();
    let items = vec![(
        blob_hash,
        bytes.to_vec(),
        "csimp_posture".to_string(),
        "thm:csimp_posture".to_string(),
        bytes.len() as u64,
    )];
    if let SingleflightOutcome::Leader(mut lease) =
        store.acquire_singleflight(&action_key, toolchain, "csimp_obs", trust_domain)?
    {
        let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
        let ingest = (trust_domain == "trusted")
            .then(|| store.native_ingest_guard())
            .transpose()?;
        let entries = store.stage_blob_batch(
            &items,
            trust_domain,
            0,
            ingest.as_ref().map(|g| (g, &mut lease)),
        )?;
        if let Err(e) = store.publish_action(&lease, &entries, 0, 0, 0, trust_domain) {
            store.remove_singleflight_done(&lease.action_key);
            drop(lease);
            return Err(e);
        }
    }
    Ok(())
}

/// One module the trusted producer publishes in a dependency cone.
#[derive(Debug, Clone)]
pub(crate) struct DepConePublication {
    pub key: String,
    pub module: String,
    pub imports: Vec<String>,
    /// `(suffix, file, on-disk source)`.
    pub files: Vec<(String, DepConeFile, PathBuf)>,
    /// `thm:csimp_posture` blob (hash, size) of the module, from the producer's store.
    pub csimp_posture: Option<BlobEntry>,
    /// The import-closure environment digest of the producer's authority for the module.
    pub env_digest: String,
}

/// The dependency-cone modules a trusted build of `cfg` with DAG `dag` can publish: every
/// `.olean` of a qualifying (clean git-pinned, not precompiled) dependency package, whether the
/// build took it from Lake or a cone (an external) or compiled it (a node), that the producer's
/// store holds kernel-replay or audit authority for, whose whole import closure qualifies too.
pub(crate) fn collect_dep_cone_publications(
    store: &TurboStore,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
) -> Result<Vec<DepConePublication>> {
    anyhow::ensure!(
        !cfg.is_untrusted,
        "Only a trusted build publishes dependency cones"
    );
    let keys = dep_cone_keys(cfg);
    let set = dep_cone_set(cfg);
    let (lean_path, _) = build_lean_search_path(cfg, false);
    let mut replay = ReplayLookupBatchCache::new(store, cfg, &lean_path);
    replay.set_batch_read_only(true);
    let mut search_path: Vec<PathBuf> = std::env::split_paths(&lean_path).collect();
    search_path.push(cfg.toolchain_lib_lean.clone());
    let mut externals: BTreeMap<String, PathBuf> = BTreeMap::new();
    for node in dag.nodes.values() {
        for (m, p) in &node.external_olean_deps {
            externals.entry(m.clone()).or_insert_with(|| p.clone());
        }
        if !node.is_root_pkg && node.olean_path.is_file() {
            externals.insert(node.module_name.clone(), node.olean_path.clone());
        }
    }
    let mut candidates: BTreeMap<String, DepConePublication> = BTreeMap::new();
    for (m, olean) in &externals {
        if !is_plain_module_name(m) || crate::splitter::module_has_allowed_ffi(m) {
            continue;
        }
        // The package owning the file: a dependency build directory, or a cone the producer
        // itself consumed.
        let owner = cfg
            .dep_pkgs
            .iter()
            .find(|p| olean.starts_with(p.build_root().join(&p.lean_lib_dir)));
        let key = match owner {
            Some(p) => {
                if p.precompile_modules
                    || p.libs.iter().any(|l| l.precompile_modules == Some(true))
                    || !is_clean_git_pinned_pkg(cfg, false, &p.name, &p.base_name, &p.pkg_root)
                {
                    continue;
                }
                let Some(k) = keys.get(&p.pkg_root) else {
                    continue;
                };
                k.clone()
            }
            None => {
                let Some(cone) = set.owner(m).ok().flatten() else {
                    continue;
                };
                if !olean.starts_with(&cone.lib_dir) {
                    continue;
                }
                let Some(k) = keys.get(&cone.pkg_root) else {
                    continue;
                };
                k.clone()
            }
        };
        // Publish only the file the replay environment resolves the module to, so the closure a
        // consumer installs is the one the authority below was granted for.
        if resolve_olean_along_search_dirs(&search_path, m).as_deref() != Some(olean.as_path()) {
            continue;
        }
        if !replay.is_replayed_in_store(store, cfg, &lean_path, m, olean)
            && !replay.is_audited_in_store(store, cfg, &lean_path, m, olean)
        {
            continue;
        }
        let Ok((_, env_digest)) = replay.compute_env_digest_and_root(cfg, olean, false) else {
            continue;
        };
        let mut files = Vec::new();
        for suffix in DEP_CONE_SUFFIXES {
            let p = olean.with_extension(suffix);
            if fs::symlink_metadata(&p).is_err() {
                continue;
            }
            let Some((size, _, _, _)) = file_sig(&p) else {
                anyhow::bail!("Dependency file {} is not a regular file", p.display());
            };
            files.push((
                suffix.to_string(),
                DepConeFile {
                    blake3: blake3_file(&p)?,
                    size,
                },
                p,
            ));
        }
        let (imports, _) = read_olean_binary_imports_cached(olean)?;
        let full = compute_module_artifact_tier_digests_with_policy(olean, true)?.full;
        let csimp_posture = store
            .get_cached_action(
                &crate::zygote::csimp_observation_cache_action_key(&full),
                "trusted",
            )?
            .and_then(|outs| outs.into_iter().find(|o| o.rel_path == "thm:csimp_posture"));
        candidates.insert(
            m.clone(),
            DepConePublication {
                key: key.key.clone(),
                module: m.clone(),
                imports: imports.into_iter().map(|i| i.module).collect(),
                files,
                csimp_posture,
                env_digest,
            },
        );
    }
    // Publish only closed cones: a module whose import closure leaves the candidates is useless
    // to every consumer.
    let search_dirs: Vec<PathBuf> = vec![cfg.toolchain_lib_lean.clone()];
    loop {
        let stranded: Vec<String> = candidates
            .values()
            .filter(|c| {
                c.imports.iter().any(|i| {
                    !candidates.contains_key(i)
                        && !is_unshadowed_toolchain_olean_import(cfg, &search_dirs, i, false)
                        && !is_builtin_toolchain_module(
                            &cfg.toolchain_lib_lean,
                            Some(&cfg.lean_githash),
                            i,
                        )
                })
            })
            .map(|c| c.module.clone())
            .collect();
        if stranded.is_empty() {
            break;
        }
        for m in stranded {
            candidates.remove(&m);
        }
    }
    Ok(candidates.into_values().collect())
}

/// Encode `pubs` (all belonging to cone `key`) into deterministic `TLCP` v1 shards capped at
/// `target_bytes` raw per shard (single modules larger than `target_bytes` occupy their own shard).
pub(crate) fn encode_dep_cone_pack_shards(
    key: &str,
    pubs: &[&DepConePublication],
    target_bytes: usize,
    read_csimp: impl Fn(&BlobEntry) -> Result<Vec<u8>>,
) -> Result<Vec<Vec<u8>>> {
    let key_lc = key.to_ascii_lowercase();
    anyhow::ensure!(is_hex64(&key_lc), "Invalid dep-cone key `{key}`");
    let mut sorted: Vec<&DepConePublication> = pubs.to_vec();
    sorted.sort_by(|a, b| a.module.cmp(&b.module));
    sorted.dedup_by(|a, b| a.module == b.module);

    let mut shards: Vec<Vec<u8>> = Vec::new();
    let new_header = || {
        let mut buf = Vec::with_capacity(76);
        buf.extend_from_slice(DEP_CONE_PACK_MAGIC);
        buf.extend_from_slice(key_lc.as_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes());
        buf
    };
    let mut cur = new_header();
    let mut cur_mods = 0u32;

    for p in sorted {
        anyhow::ensure!(p.key.eq_ignore_ascii_case(&key_lc), "Mismatched cone key");
        let mod_bytes = p.module.as_bytes();
        let env_lc = p.env_digest.to_ascii_lowercase();
        anyhow::ensure!(
            mod_bytes.len() <= u16::MAX as usize && is_hex64(&env_lc),
            "Invalid cone module metadata for `{}`",
            p.module
        );
        let csimp_bytes = match &p.csimp_posture {
            Some(b) => read_csimp(b)?,
            None => Vec::new(),
        };
        let mut sorted_files: Vec<&(String, DepConeFile, PathBuf)> = p.files.iter().collect();
        sorted_files.sort_by(|a, b| a.0.cmp(&b.0));

        let mut rec = Vec::new();
        rec.extend_from_slice(&(mod_bytes.len() as u16).to_le_bytes());
        rec.extend_from_slice(mod_bytes);
        rec.extend_from_slice(&(env_lc.len() as u16).to_le_bytes());
        rec.extend_from_slice(env_lc.as_bytes());
        rec.extend_from_slice(&(csimp_bytes.len() as u32).to_le_bytes());
        rec.extend_from_slice(&csimp_bytes);
        rec.extend_from_slice(&(sorted_files.len() as u16).to_le_bytes());
        for (suffix, f, path) in sorted_files {
            let mut raw = Vec::new();
            open_dep_cone_or_regular_nofollow(path)
                .and_then(|(mut rf, _)| std::io::Read::read_to_end(&mut rf, &mut raw))
                .with_context(|| format!("Failed to read cone file {}", path.display()))?;
            let b3 = f.blake3.to_ascii_lowercase();
            anyhow::ensure!(
                raw.len() as u64 == f.size
                    && is_hex64(&b3)
                    && blake3::hash(&raw).to_hex().as_str() == b3,
                "Dependency cone file {} changed during pack encoding",
                path.display()
            );
            rec.extend_from_slice(&(suffix.len() as u16).to_le_bytes());
            rec.extend_from_slice(suffix.as_bytes());
            rec.extend_from_slice(b3.as_bytes());
            rec.extend_from_slice(&f.size.to_le_bytes());
            rec.extend_from_slice(&raw);
        }

        if cur_mods > 0
            && (cur.len().saturating_add(rec.len()) > target_bytes || cur_mods == u16::MAX as u32)
        {
            cur[72..76].copy_from_slice(&cur_mods.to_le_bytes());
            shards.push(cur);
            cur = new_header();
            cur_mods = 0;
        }
        cur.extend_from_slice(&rec);
        cur_mods += 1;
    }
    if cur_mods > 0 {
        cur[72..76].copy_from_slice(&cur_mods.to_le_bytes());
        shards.push(cur);
    }
    Ok(shards)
}

/// Unpack and BLAKE3-verify every file of a `TLCP` v1 dependency-cone pack shard into `stage_dir`.
pub(crate) fn decode_dep_cone_pack_shard(
    expected_key: &str,
    bytes: &[u8],
    stage_dir: &Path,
    shard_idx: usize,
) -> Result<Vec<DepConeInstallModule>> {
    let key_lc = expected_key.to_ascii_lowercase();
    anyhow::ensure!(is_hex64(&key_lc), "Invalid expected cone key");
    anyhow::ensure!(
        bytes.len() >= 76 && &bytes[..8] == DEP_CONE_PACK_MAGIC,
        "Malformed dep-cone pack shard {shard_idx}: bad magic"
    );
    let hdr_key = std::str::from_utf8(&bytes[8..72]).unwrap_or("");
    anyhow::ensure!(
        hdr_key == key_lc,
        "Dep-cone pack shard {shard_idx} key mismatch: expected {key_lc}, got {hdr_key}"
    );
    let mod_count = u32::from_le_bytes(bytes[72..76].try_into().unwrap()) as usize;
    anyhow::ensure!(
        (1..=65535).contains(&mod_count),
        "Dep-cone pack shard {shard_idx} invalid module count {mod_count}"
    );
    let mut pos = 76usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8]> {
        let end = pos
            .checked_add(n)
            .filter(|&e| e <= bytes.len())
            .ok_or_else(|| anyhow::anyhow!("Truncated dep-cone pack shard {shard_idx}"))?;
        let s = &bytes[*pos..end];
        *pos = end;
        Ok(s)
    };

    let mut out = Vec::with_capacity(mod_count);
    let mut seen_mods = HashSet::with_capacity(mod_count);
    for m_idx in 0..mod_count {
        let mod_len = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
        let module = std::str::from_utf8(take(&mut pos, mod_len)?)
            .context("Non-UTF8 module in dep-cone pack")?
            .to_string();
        anyhow::ensure!(
            is_plain_module_name(&module) && seen_mods.insert(module.clone()),
            "Invalid or duplicate module `{module}` in dep-cone pack"
        );
        let env_len = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
        let env_raw = std::str::from_utf8(take(&mut pos, env_len)?)
            .context("Non-UTF8 env digest in dep-cone pack")?;
        let env_digest = if env_len == 0 {
            None
        } else {
            let lc = env_raw.to_ascii_lowercase();
            anyhow::ensure!(is_hex64(&lc), "Invalid env digest for `{module}`");
            Some(lc)
        };
        let csimp_len = u32::from_le_bytes(take(&mut pos, 4)?.try_into().unwrap()) as usize;
        anyhow::ensure!(csimp_len <= 16 * 1024 * 1024, "Oversized csimp blob in dep-cone pack");
        let csimp_slice = take(&mut pos, csimp_len)?;
        let csimp_posture = (!csimp_slice.is_empty()).then(|| csimp_slice.to_vec());

        let file_count = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
        anyhow::ensure!(
            (1..=DEP_CONE_SUFFIXES.len()).contains(&file_count),
            "Invalid file count {file_count} for `{module}` in dep-cone pack"
        );
        let mut files = BTreeMap::new();
        for _ in 0..file_count {
            let suf_len = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
            let suffix = std::str::from_utf8(take(&mut pos, suf_len)?)
                .context("Non-UTF8 suffix in dep-cone pack")?;
            anyhow::ensure!(
                DEP_CONE_SUFFIXES.contains(&suffix),
                "Disallowed suffix `{suffix}` for `{module}` in dep-cone pack"
            );
            let b3 = std::str::from_utf8(take(&mut pos, 64)?)
                .unwrap_or("")
                .to_ascii_lowercase();
            anyhow::ensure!(is_hex64(&b3), "Invalid file BLAKE3 for `{module}`");
            let size = u64::from_le_bytes(take(&mut pos, 8)?.try_into().unwrap());
            anyhow::ensure!(
                size <= 1024 * 1024 * 1024,
                "Oversized file ({size} bytes) for `{module}` in dep-cone pack"
            );
            let raw = take(&mut pos, size as usize)?;
            anyhow::ensure!(
                blake3::hash(raw).to_hex().as_str() == b3,
                "BLAKE3 mismatch for `{module}.{suffix}` in dep-cone pack"
            );
            let staged = stage_dir.join(format!("{key_lc}_{shard_idx}_{m_idx}.{suffix}"));
            fs::write(&staged, raw)?;
            record_verified_file(&staged, &b3);
            let f = DepConeFile { blake3: b3, size };
            anyhow::ensure!(
                files.insert(suffix.to_string(), (f, staged)).is_none(),
                "Duplicate suffix `{suffix}` for `{module}` in dep-cone pack"
            );
        }
        anyhow::ensure!(
            files.contains_key("olean"),
            "Dep-cone pack module `{module}` lacks `.olean`"
        );
        out.push(DepConeInstallModule {
            module,
            files,
            csimp_posture,
            env_digest,
        });
    }
    anyhow::ensure!(
        pos == bytes.len(),
        "Trailing bytes in dep-cone pack shard {shard_idx}"
    );
    Ok(out)
}

#[cfg(test)]
mod pack_tests {
    use super::*;

    #[test]
    fn package_library_paths_match_search_paths() -> Result<()> {
        let root = std::env::temp_dir().join(format!("cone-paths-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let dep = root.join("vendor/dep");
        fs::create_dir_all(&dep)?;
        for (r, d, r_out, d_out) in [
            ("", "././", "", ""), (".", "./out/.", "", "out"), ("out", "", "out", ""),
        ] {
            fs::write(root.join("lakefile.toml"), format!("name = \"app\"\nbuildDir = \"{r}\"\n"))?;
            fs::write(dep.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage dep where\n  buildDir := \"{d}\"\n"))?;
            let cfg = ProjectConfig {
                root_pkg: resolve_package_config(&root, true)?,
                dep_pkgs: vec![resolve_package_config(&dep, false)?],
                toolchain: String::new(),
                lean_bin: PathBuf::new(),
                lean_githash: String::new(),
                toolchain_lib_lean: PathBuf::new(),
                toolchain_lib: PathBuf::new(),
                manifest_packages: vec![],
                canonical_config_digest: String::new(),
                is_untrusted: false,
            };
            let (search, _) = build_lean_search_path(&cfg, true);
            for (i, (pkg, out)) in [(&root, r_out), (&dep, d_out)].into_iter().enumerate() {
                let lib = package_lib_dir(&cfg, pkg).unwrap();
                assert_eq!(lib.as_os_str(), pkg.join(out).join("lib/lean").as_os_str());
                assert_eq!(search.split(':').nth(i), lib.to_str());
            }
        }
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn dep_cone_pack_shards_roundtrip_multi_shard_and_reject_tamper() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl_dep_cone_pack_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let key = "a".repeat(64);
        let env_a = "b".repeat(64);
        let env_b = "c".repeat(64);
        let f1 = dir.join("A.olean");
        let f1_tr = dir.join("A.trace");
        let f2 = dir.join("B.olean");
        fs::write(&f1, vec![0x41u8; 512])?;
        fs::write(&f1_tr, b"trace-a")?;
        fs::write(&f2, vec![0x42u8; 512])?;
        let mk_file = |p: &Path| -> Result<(DepConeFile, PathBuf)> {
            let raw = fs::read(p)?;
            Ok((
                DepConeFile {
                    blake3: blake3::hash(&raw).to_hex().to_string(),
                    size: raw.len() as u64,
                },
                p.to_path_buf(),
            ))
        };
        let (df1, p1) = mk_file(&f1)?;
        let (df1_tr, p1_tr) = mk_file(&f1_tr)?;
        let (df2, p2) = mk_file(&f2)?;
        let pub_a = DepConePublication {
            key: key.clone(),
            module: "Pkg.ModA".into(),
            imports: vec![],
            files: vec![("olean".into(), df1, p1), ("trace".into(), df1_tr, p1_tr)],
            csimp_posture: Some(BlobEntry {
                blob_hash: "d".repeat(64),
                kind: "csimp_posture".into(),
                size_bytes: 2,
                rel_path: "thm:csimp_posture".into(),
            }),
            env_digest: env_a.clone(),
        };
        let pub_b = DepConePublication {
            key: key.clone(),
            module: "Pkg.ModB".into(),
            imports: vec!["Pkg.ModA".into()],
            files: vec![("olean".into(), df2, p2)],
            csimp_posture: None,
            env_digest: env_b.clone(),
        };
        // Small cap forces multi-shard splitting across ModA and ModB.
        let shards = encode_dep_cone_pack_shards(&key, &[&pub_b, &pub_a], 600, |_| Ok(b"{}".to_vec()))?;
        assert_eq!(shards.len(), 2, "expected 2 shards under 600-byte target cap");
        assert_eq!(
            parse_dep_cone_pack_entry(
                &dep_cone_pack_entry_key(&key, 1),
                &key,
                &dep_cone_pack_module_name(1)
            ),
            Some(1)
        );
        let stage = dir.join("stage");
        fs::create_dir_all(&stage)?;
        let m0 = decode_dep_cone_pack_shard(&key, &shards[0], &stage, 0)?;
        let m1 = decode_dep_cone_pack_shard(&key, &shards[1], &stage, 1)?;
        assert_eq!(m0.len(), 1);
        assert_eq!(m1.len(), 1);
        assert_eq!(m0[0].module, "Pkg.ModA");
        assert_eq!(m0[0].env_digest.as_deref(), Some(env_a.as_str()));
        assert_eq!(m0[0].csimp_posture.as_deref(), Some(b"{}".as_slice()));
        assert_eq!(m1[0].module, "Pkg.ModB");
        assert_eq!(m1[0].env_digest.as_deref(), Some(env_b.as_str()));

        // Wrong expected key or flipped payload byte fails closed.
        assert!(decode_dep_cone_pack_shard(&"e".repeat(64), &shards[0], &stage, 0).is_err());
        let mut tampered = shards[0].clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0xff;
        assert!(decode_dep_cone_pack_shard(&key, &tampered, &stage, 0).is_err());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
