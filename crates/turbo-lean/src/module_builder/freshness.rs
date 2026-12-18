use super::*;

/// #483.2 / #339 (P10): env switch for `--no-rebuild-upstream` (`--frozen-cone`). Leaf workers
/// building against a frozen upstream cone must fail fast naming the missing upstream `.olean`
/// instead of silently triggering a multi-hour upstream rebuild.
pub(crate) const NO_REBUILD_UPSTREAM_ENV: &str = "TURBO_LEAN_NO_REBUILD_UPSTREAM";

/// Pure decision core of [`no_rebuild_upstream_enabled`]: the CLI flag (`--no-rebuild-upstream` /
/// `--frozen-cone`) or `TURBO_LEAN_NO_REBUILD_UPSTREAM=1` (also `true`) enables it.
pub(crate) fn no_rebuild_upstream_from_env(cli_flag: bool, raw_env: Option<&str>) -> bool {
    cli_flag
        || raw_env.is_some_and(|v| {
            let v = v.trim();
            v == "1" || v.eq_ignore_ascii_case("true")
        })
}

/// Whether this invocation must never trigger an upstream (dependency / imported-module) rebuild:
/// stale or missing upstream `.olean`s fail fast with a named error instead.
pub(crate) fn no_rebuild_upstream_enabled() -> bool {
    no_rebuild_upstream_from_env(
        false,
        std::env::var(NO_REBUILD_UPSTREAM_ENV).ok().as_deref(),
    )
}

/// Whether `olean` looks installed by CAS materialization: a regular file sharing its inode with
/// at least one other link (the machine CAS blob store or a sibling worktree) and sealed
/// read-only (`0o444`, see `install_blob_to_path_checked`). Its `mtime` carries no local
/// build-ordering information — it is the CAS blob's, not the worktree's — so freshness callers
/// must fall back to content hashes (source BLAKE3 + dep `.olean` interface digests) instead of
/// mtime ordering. Lake-built artifacts are writable single-link files and never match.
pub(crate) fn olean_installed_as_cas_hardlink(olean: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        match fs::symlink_metadata(olean) {
            Ok(m) if m.is_file() => m.nlink() > 1 && (m.permissions().mode() & 0o222) == 0,
            _ => false,
        }
    }
    #[cfg(not(unix))]
    {
        let _ = olean;
        false
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default, PartialEq, Eq)]
pub(crate) struct VerifiedDepModuleEntry {
    pub src_blake3: String,
    pub olean_artifact_digest: String,
    /// [`workspace_lake_inputs_digest`] when *this* entry was recorded.
    ///
    /// The manifest-level field says what the header was last stamped with, which is not the same
    /// claim: a writer that re-stamps the header while keeping entries it did not rebuild would
    /// promote them to "fresh" wholesale. Restating it per entry makes each entry answer for
    /// itself, so a reader never has to trust that the two agree.
    #[serde(default)]
    pub lake_inputs_digest: String,
    #[serde(default)]
    pub kernel_audited: bool,
    /// Artifact-set digests of the direct imports this `.olean` was elaborated against.
    /// Deliberately not `#[serde(default)]`: legacy entries without it fail closed.
    pub import_olean_digests: BTreeMap<String, String>,
    /// Export-tier (`.olean` + `.ir` + `.ir.sig`) digests of direct `module` imports when recorded.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub import_export_digests: BTreeMap<String, String>,
    /// Meta-tier (`.olean` + `.ir` + `.ir.sig`) digests of direct `module` imports when recorded.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub import_meta_digests: BTreeMap<String, String>,
    /// Export-tier digest of this module's own artifacts when `is_module == true`.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub olean_export_digest: String,
    /// Meta-tier digest of this module's own artifacts when `is_module == true`.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub olean_meta_digest: String,
    /// `olean_artifact_stat_fingerprint` when recorded (empty: always re-hash on use).
    #[serde(default)]
    pub artifact_stat_fingerprint: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(crate) struct VerifiedDepManifest {
    pub pkg_name: String,
    pub toolchain: String,
    pub lean_githash: String,
    pub pkg_config_digest: String,
    /// [`workspace_lake_inputs_digest`] at the time the entries were recorded. `pkg_config_digest`
    /// deliberately excludes input *contents*, so without this every consumer of the manifest
    /// would accept `.olean` files elaborated against stale `input_dir` / `input_file` bytes.
    #[serde(default)]
    pub lake_inputs_digest: String,
    #[serde(default)]
    pub workspace_config_digest: String,
    #[serde(default)]
    pub allowed_axioms: Vec<String>,
    #[serde(default)]
    pub kernel_policy_digest: String,
    pub modules: BTreeMap<String, VerifiedDepModuleEntry>,
    /// Workspace configuration the manifest was validated against on load (never serialized).
    #[serde(skip)]
    pub cfg: Option<ProjectConfig>,
    /// Dependency-closure nodes `(package, module, pin)` already found consistent (never
    /// serialized).
    #[serde(skip)]
    pub dep_import_memo: DepImportMemo,
}

#[derive(Debug, Default)]
pub(crate) struct DepImportMemo(pub(super) Mutex<HashSet<(PathBuf, String, String)>>);

impl Clone for DepImportMemo {
    fn clone(&self) -> Self {
        Self::default()
    }
}

pub(crate) struct CachedPkgManifest {
    pub(crate) raw: Option<Result<VerifiedDepManifest, ()>>,
    pub(crate) validated: Option<VerifiedDepManifest>,
}

#[derive(Clone)]
pub(crate) struct CutoffPinBaseline {
    pub(crate) full_dig: String,
    pub(crate) export_dig: String,
    pub(crate) meta_dig: String,
    pub(crate) cuts_off_public: bool,
    pub(crate) cuts_off_meta: bool,
}

pub(crate) fn source_uses_include_str(src_raw: &str) -> bool {
    let comment_free = crate::splitter::strip_lean_comments(src_raw);
    let clean = crate::splitter::strip_string_literals(&comment_free);
    let unquoted = clean.replace(['«', '»'], "");
    ["include_str", "include_str?", "include_bin", "include_bin?"]
        .iter()
        .any(|seg| crate::splitter::contains_lean_ident_segment(&unquoted, seg))
}

pub(crate) fn module_directly_depends_on_lake_inputs(
    cfg: &ProjectConfig,
    _pkg_root: &Path,
    mod_name: &str,
    src_raw: &str,
) -> bool {
    !input_bearing_libs_for_module(cfg, mod_name).is_empty()
        || !input_bearing_exes_for_module(cfg, mod_name).is_empty()
        || source_uses_include_str(src_raw)
}

pub(crate) fn module_directly_depends_on_lake_inputs_from_analysis(
    cfg: &ProjectConfig,
    _pkg_root: &Path,
    mod_name: &str,
    analysis: &CachedSourceAnalysis,
) -> bool {
    !input_bearing_libs_for_module(cfg, mod_name).is_empty()
        || !input_bearing_exes_for_module(cfg, mod_name).is_empty()
        || analysis.uses_include_str
}

#[derive(Clone, Copy)]
pub(crate) struct PinnedMemoRecord {
    pub(crate) is_module: bool,
    pub(crate) src_stat: crate::zygote::OleanFileStatSig,
    pub(crate) olean_stat: crate::zygote::OleanFileStatSig,
}

#[derive(Default)]
pub(crate) struct LakeClosureCache {
    pub(super) manifests: HashMap<(PathBuf, bool), CachedPkgManifest>,
    pub(super) exp_memo: HashMap<(PathBuf, String, bool, bool), Option<LakeModuleExportInfo>>,
    pub(super) pb_exp_memo: HashMap<(PathBuf, bool, bool), Option<LakeModuleExportInfo>>,
    pub(super) pinned_memo: HashMap<(PathBuf, String, String, bool, bool), PinnedMemoRecord>,
    pub(super) cutoff_pins: HashMap<(PathBuf, String), CutoffPinBaseline>,
    pub(super) clean_git_pin_memo: HashMap<PathBuf, bool>,
    /// Per-module `module_closure_depends_on_lake_inputs` results with the source files (and the
    /// stat signature each was read under) they were derived from, as a bitset over
    /// `tracked_src_pool`. Unioning children word-wise keeps a Mathlib-sized cone linear: the
    /// former per-module `Vec` merged with a linear-scan dedup was cubic (≈20 s per check).
    pub(super) input_dep_memo: HashMap<(PathBuf, String), (bool, Vec<u64>)>,
    #[allow(clippy::type_complexity)]
    pub(super) tracked_src_pool: Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)>,
    #[allow(clippy::type_complexity)]
    pub(super) tracked_src_ids: HashMap<(PathBuf, Option<crate::zygote::OleanFileStatSig>), usize>,
    #[allow(clippy::type_complexity)]
    pub(super) workspace_lake_inputs: Option<(String, Vec<(PathBuf, crate::zygote::OleanFileStatSig)>)>,
    pub(super) verified_toolchain_mods: HashMap<String, crate::zygote::OleanFileStatSig>,
    #[allow(clippy::type_complexity)]
    pub(super) verified_sidecars:
        HashMap<(PathBuf, bool, bool), (crate::zygote::OleanFileStatSig, crate::zygote::OleanFileStatSig, u64)>,
    pub(crate) post_lake_refresh: bool,
    pub(crate) ignore_mtime_skew: bool,
    pub(crate) allow_stale_manifest_hydration: bool,
}

/// Clear any per-window closure cache state (currently scoped strictly per call; kept as a
/// hook for callers resetting memos).
pub(crate) fn clear_shared_lake_closure_cache() {}

/// Create a fresh `LakeClosureCache` scoped strictly to a single top-level freshness/check/build
/// invocation. Never pooled across separate calls so external file or sidecar edits between calls
/// cannot observe stale `exp_memo`, `pb_exp_memo`, or `manifests` entries.
pub(crate) fn checkout_shared_lake_closure_cache(
    _cfg_opt: Option<&ProjectConfig>,
    post_lake_refresh: bool,
    ignore_mtime_skew: bool,
) -> LakeClosureCache {
    LakeClosureCache {
        post_lake_refresh,
        ignore_mtime_skew,
        ..Default::default()
    }
}

/// Run `f` with a fresh `LakeClosureCache` scoped strictly to this single invocation.
pub(crate) fn with_shared_lake_closure_cache<R>(
    _cfg: &ProjectConfig,
    post_lake_refresh: bool,
    ignore_mtime_skew: bool,
    f: impl FnOnce(&mut LakeClosureCache) -> R,
) -> R {
    let mut cache = LakeClosureCache {
        post_lake_refresh,
        ignore_mtime_skew,
        ..Default::default()
    };
    f(&mut cache)
}

impl LakeClosureCache {
    pub(crate) fn for_project(cfg: &ProjectConfig) -> Self {
        Self {
            ignore_mtime_skew: !crate::lake_build::worktree_auto_link_disabled(
                &cfg.root_pkg.pkg_root,
            ),
            ..Default::default()
        }
    }

    pub(crate) fn seed_module_export_info(
        &mut self,
        pkg_root: PathBuf,
        module_name: String,
        strict_policy: bool,
        info: LakeModuleExportInfo,
    ) {
        self.exp_memo.insert(
            (pkg_root.clone(), module_name.clone(), strict_policy, false),
            Some(info),
        );
        self.exp_memo
            .insert((pkg_root, module_name, strict_policy, true), Some(info));
    }

    pub(crate) fn seed_cutoff_module_pin(
        &mut self,
        pkg_root: PathBuf,
        module_name: String,
        baseline: CutoffPinBaseline,
    ) {
        self.cutoff_pins.insert((pkg_root, module_name), baseline);
    }

    pub(crate) fn matches_cutoff_pin(
        &self,
        pkg_root: &Path,
        module_name: &str,
        req: &ImportPinSpec<'_>,
    ) -> Option<bool> {
        let base = self
            .cutoff_pins
            .get(&(pkg_root.to_path_buf(), module_name.to_string()))?;
        let ok = match req.tier_pin {
            Some((DepImportVisibility::PublicExport, exp)) => {
                base.cuts_off_public
                    && !exp.is_empty()
                    && (exp == base.export_dig || req.full_pin == base.full_dig)
            }
            Some((DepImportVisibility::MetaExport, meta)) => {
                base.cuts_off_meta
                    && !meta.is_empty()
                    && (meta == base.meta_dig || req.full_pin == base.full_dig)
            }
            _ => false,
        };
        Some(ok)
    }

    pub(crate) fn allows_cutoff_parsed_import(
        &self,
        pkg_root: &Path,
        module_name: &str,
        is_importer_module: bool,
        sub_imp: &ParsedImport,
    ) -> Option<bool> {
        let base = self
            .cutoff_pins
            .get(&(pkg_root.to_path_buf(), module_name.to_string()))?;
        if !is_importer_module || sub_imp.import_all {
            return Some(false);
        }
        Some(if sub_imp.is_meta {
            base.cuts_off_meta
        } else {
            base.cuts_off_public
        })
    }

    pub(crate) fn workspace_lake_inputs_digest_cached(&mut self, cfg: &ProjectConfig) -> Result<String> {
        let now_ns = crate::zygote::wall_clock_ns();
        let allow_cache =
            !cfg.is_untrusted && !crate::shm_cache::is_untrusted_shm_bypass_active();
        if allow_cache {
            if let Some((ref dig, ref tracked)) = self.workspace_lake_inputs {
                let valid = tracked.iter().all(|(p, expected_sig)| {
                    olean_stat_sig_trusted_at(expected_sig, now_ns)
                        && path_regular_stat_sig_nofollow(p) == Some(*expected_sig)
                });
                if valid {
                    return Ok(dig.clone());
                }
                self.workspace_lake_inputs = None;
            }
        }
        let digest = workspace_lake_inputs_digest(cfg)?;
        if allow_cache {
            let mut all_regular_and_trusted = true;
            let mut tracked: Vec<(PathBuf, crate::zygote::OleanFileStatSig)> = Vec::new();
            for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
                for inp in &pkg.inputs {
                    if inp.is_dir {
                        all_regular_and_trusted = false;
                        break;
                    }
                    let full = pkg.pkg_root.join(&inp.path);
                    match path_regular_stat_sig_nofollow(&full) {
                        Some(sig) if olean_stat_sig_trusted_at(&sig, now_ns) => {
                            tracked.push((full, sig));
                        }
                        _ => {
                            all_regular_and_trusted = false;
                            break;
                        }
                    }
                }
                if !all_regular_and_trusted {
                    break;
                }
            }
            if all_regular_and_trusted {
                self.workspace_lake_inputs = Some((digest.clone(), tracked));
            }
        }
        Ok(digest)
    }

    /// Resolve an import site while avoiding repeated 80-byte `.olean` header re-reads for the same
    /// verified toolchain module within a single `LakeClosureCache` traversal. The first encounter
    /// of each toolchain module always runs the live `is_builtin_toolchain_module` check (C7); repeat
    /// encounters still verify a fresh `path_regular_stat_sig_nofollow` + `ctime < now - 2s` (C1).
    pub(crate) fn resolve_import_site_cached(&mut self, cfg: &ProjectConfig, imp: &str) -> ImportSite {
        if let Some(&cached_tc_sig) = self.verified_toolchain_mods.get(imp) {
            let Ok(lp_dirs) = (if cfg.is_untrusted { Ok(Vec::new()) } else { try_trusted_lean_path_dirs(cfg) }) else {
                return ImportSite::Unresolved;
            };
            let now_ns = crate::zygote::wall_clock_ns();
            let rel_mod = module_name_to_rel_slash(imp);
            let pkg_head = rel_mod.split('/').next().unwrap_or_default();
            let tc_olean = cfg.toolchain_lib_lean.join(format!("{rel_mod}.olean"));
            let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
            let not_shadowed_by_dep = resolve_importable_module_in_package(&cfg.root_pkg, true, imp).is_none()
                && cfg.dep_pkgs.iter().all(|dp| resolve_importable_module_in_package(dp, false, imp).is_none())
                && earlier_pkg_lib_shadows(cfg, None, imp).is_none()
                && (cfg.is_untrusted
                    || lp_dirs.into_iter().all(|d| {
                        crate::zygote::is_toolchain_dir_match(&d, tc_opt) || !dir_claims_module_prefix(&d, pkg_head)
                    }));
            if not_shadowed_by_dep
                && olean_stat_sig_trusted_at(&cached_tc_sig, now_ns)
                && path_regular_stat_sig_nofollow(&tc_olean) == Some(cached_tc_sig)
            {
                return ImportSite::Toolchain;
            }
            self.verified_toolchain_mods.remove(imp);
        }
        let site = resolve_import_site(cfg, imp);
        if matches!(site, ImportSite::Toolchain) && !cfg.toolchain_lib_lean.as_os_str().is_empty() {
            let rel = format!("{}.olean", module_name_to_rel_slash(imp));
            let tc_olean = cfg.toolchain_lib_lean.join(&rel);
            let now_ns = crate::zygote::wall_clock_ns();
            if let Some(sig) = path_regular_stat_sig_nofollow(&tc_olean) {
                if olean_stat_sig_trusted_at(&sig, now_ns) {
                    self.verified_toolchain_mods.insert(imp.to_string(), sig);
                }
            }
        }
        site
    }

    pub(crate) fn load_pkg_manifest<'a>(
        &'a mut self,
        cfg: &ProjectConfig,
        spec: &DiscoveredModuleSpec,
        strict_policy: bool,
    ) -> Option<&'a CachedPkgManifest> {
        let expected_lake_inputs = self.workspace_lake_inputs_digest_cached(cfg).ok()?;
        load_cached_pkg_manifest(
            &mut self.manifests,
            cfg,
            spec,
            strict_policy,
            &expected_lake_inputs,
        )
    }

    pub(crate) fn insert_pre_pkg_manifest(
        &mut self,
        pkg_root: PathBuf,
        strict_policy: bool,
        raw: Option<Result<VerifiedDepManifest, ()>>,
        validated: Option<VerifiedDepManifest>,
    ) {
        self.manifests.insert(
            (pkg_root, strict_policy),
            CachedPkgManifest { raw, validated },
        );
    }

    pub(crate) fn module_closure_depends_on_lake_inputs(
        &mut self,
        cfg: &ProjectConfig,
        spec: &DiscoveredModuleSpec,
    ) -> bool {
        let empty = HashMap::new();
        self.module_closure_depends_on_lake_inputs_with_src_cache(cfg, spec, &empty)
    }

    pub(crate) fn module_closure_depends_on_lake_inputs_with_src_cache(
        &mut self,
        cfg: &ProjectConfig,
        spec: &DiscoveredModuleSpec,
        src_by_path: &HashMap<PathBuf, String>,
    ) -> bool {
        let mut verified_this_call = HashSet::new();
        self.module_closure_depends_on_lake_inputs_with_src_cache_and_verified(
            cfg,
            spec,
            src_by_path,
            &mut verified_this_call,
        )
    }

    pub(crate) fn module_closure_depends_on_lake_inputs_with_src_cache_and_verified(
        &mut self,
        cfg: &ProjectConfig,
        spec: &DiscoveredModuleSpec,
        src_by_path: &HashMap<PathBuf, String>,
        verified_this_call: &mut HashSet<(PathBuf, String)>,
    ) -> bool {
        let mut visiting = HashSet::new();
        self.module_closure_depends_on_lake_inputs_inner(
            cfg,
            spec,
            src_by_path,
            &mut visiting,
            verified_this_call,
        )
        .0
    }

    /// Add `(path, sig)` to `bits`, interning the pair. A path re-read under another signature
    /// gets a new id, so a set holding the stale pair never validates again.
    fn track_src(
        &mut self,
        bits: &mut Vec<u64>,
        path: PathBuf,
        sig: Option<crate::zygote::OleanFileStatSig>,
    ) {
        let next = self.tracked_src_pool.len();
        let id = *self
            .tracked_src_ids
            .entry((path.clone(), sig))
            .or_insert(next);
        if id == next {
            self.tracked_src_pool.push((path, sig));
        }
        if bits.len() <= id / 64 {
            bits.resize(id / 64 + 1, 0);
        }
        bits[id / 64] |= 1u64 << (id % 64);
    }

    /// Every tracked source still has the subsecond-timestamped stat signature it was read under.
    fn tracked_srcs_unchanged(&self, bits: &[u64]) -> bool {
        bits.iter().enumerate().all(|(w, &word)| {
            (0..64usize).filter(|&b| word & (1u64 << b) != 0).all(|b| {
                let (p, expected_sig) = &self.tracked_src_pool[w * 64 + b];
                expected_sig.is_some_and(|es| {
                    crate::zygote::dev_records_subsecond_timestamps(&es)
                        && path_regular_stat_sig_nofollow(p) == Some(es)
                })
            })
        })
    }

    pub(super) fn module_closure_depends_on_lake_inputs_inner(
        &mut self,
        cfg: &ProjectConfig,
        spec: &DiscoveredModuleSpec,
        src_by_path: &HashMap<PathBuf, String>,
        visiting: &mut HashSet<(PathBuf, String)>,
        verified_this_call: &mut HashSet<(PathBuf, String)>,
    ) -> (bool, Vec<u64>) {
        let key = (spec.pkg_root.clone(), spec.module_name.clone());
        if let Some((cached_res, tracked)) = self.input_dep_memo.get(&key) {
            let valid = verified_this_call.contains(&key)
                || (tracked.iter().any(|&w| w != 0) && self.tracked_srcs_unchanged(tracked));
            if valid {
                let hit = (*cached_res, tracked.clone());
                verified_this_call.insert(key);
                return hit;
            }
            self.input_dep_memo.remove(&key);
        }
        if !visiting.insert(key.clone()) {
            return (true, Vec::new());
        }
        let had_cycle_ancestor = visiting.len() > 1;
        let mut tracked_stats: Vec<u64> = Vec::new();
        let res = (|| -> bool {
            let cur_sig = path_regular_stat_sig_nofollow(&spec.src_path);
            let hdr_to_walk: HeaderInfo;
            if let Ok(an) = load_source_analysis_cached(&spec.src_path) {
                self.track_src(&mut tracked_stats, spec.src_path.clone(), cur_sig);
                if module_directly_depends_on_lake_inputs_from_analysis(
                    cfg,
                    &spec.pkg_root,
                    &spec.module_name,
                    &an,
                ) {
                    return true;
                }
                hdr_to_walk = an.header.clone();
            } else {
                let src_arc_holder: std::sync::Arc<str>;
                let hdr_cached_opt: Option<HeaderInfo>;
                let src_raw: &str = if let Some(cached_s) = src_by_path.get(&spec.src_path) {
                    hdr_cached_opt = None;
                    cached_s.as_str()
                } else if let Some((s_arc, _, hdr)) =
                    crate::lake_build::read_source_text_blake3_and_header_cached(&spec.src_path)
                {
                    src_arc_holder = s_arc;
                    hdr_cached_opt = Some(hdr);
                    src_arc_holder.as_ref()
                } else {
                    return true;
                };
                self.track_src(&mut tracked_stats, spec.src_path.clone(), cur_sig);
                if module_directly_depends_on_lake_inputs(
                    cfg,
                    &spec.pkg_root,
                    &spec.module_name,
                    src_raw,
                ) {
                    return true;
                }
                hdr_to_walk = hdr_cached_opt.unwrap_or_else(|| parse_header_info(src_raw));
            }
            if hdr_to_walk.header_error.is_some() {
                return true;
            }
            for imp in &hdr_to_walk.imports {
                let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, imp) {
                    Some(rs) => ImportSite::Module(Box::new(rs)),
                    None => self.resolve_import_site_cached(cfg, imp),
                };
                match site {
                    ImportSite::Toolchain => {}
                    ImportSite::Module(sub_spec) => {
                        let (sub_res, sub_tracked) = self
                            .module_closure_depends_on_lake_inputs_inner(
                                cfg,
                                &sub_spec,
                                src_by_path,
                                visiting,
                                verified_this_call,
                            );
                        if tracked_stats.len() < sub_tracked.len() {
                            tracked_stats.resize(sub_tracked.len(), 0);
                        }
                        for (w, sub_w) in tracked_stats.iter_mut().zip(&sub_tracked) {
                            *w |= sub_w;
                        }
                        if sub_res {
                            return true;
                        }
                    }
                    ImportSite::Prebuilt(_) | ImportSite::Unresolved => return true,
                }
            }
            false
        })();
        visiting.remove(&key);
        if !res || !had_cycle_ancestor {
            self.input_dep_memo
                .insert(key.clone(), (res, tracked_stats.clone()));
            verified_this_call.insert(key);
        }
        (res, tracked_stats)
    }
}

pub(super) fn load_cached_pkg_manifest<'a>(
    manifests: &'a mut HashMap<(PathBuf, bool), CachedPkgManifest>,
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    strict_policy: bool,
    expected_lake_inputs: &str,
) -> Option<&'a CachedPkgManifest> {
    let entry = manifests
        .entry((spec.pkg_root.clone(), strict_policy))
        .or_insert_with(|| {
            let raw = match fs::read(
                spec.pkg_root
                    .join(".lake/build/.turbo_verified_sources.json"),
            ) {
                Ok(bytes) => {
                    Some(serde_json::from_slice::<VerifiedDepManifest>(&bytes).map_err(|_| ()))
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(_) => Some(Err(())),
            };
            let validated = match raw.as_ref() {
                Some(Ok(m))
                    if m.pkg_name == spec.pkg_name
                        && m.toolchain == cfg.toolchain
                        && m.lean_githash == cfg.lean_githash
                        && m.pkg_config_digest == spec.pkg_config_digest
                        && m.lake_inputs_digest == expected_lake_inputs
                        && (!strict_policy
                            || ((!spec.is_root_pkg
                                || m.workspace_config_digest == cfg.canonical_config_digest)
                                && m.allowed_axioms == crate::splitter::allowed_axioms()
                                && m.kernel_policy_digest
                                    == crate::splitter::current_policy_identity())) =>
                {
                    Some(m.clone())
                }
                _ => None,
            };
            CachedPkgManifest { raw, validated }
        });
    if matches!(entry.raw, Some(Err(()))) {
        None
    } else {
        Some(entry)
    }
}

pub(crate) enum ImportSite {
    Module(Box<DiscoveredModuleSpec>),
    Toolchain,
    Prebuilt(PathBuf),
    Unresolved,
}

pub(crate) const INVALID_LEAN_PATH_SENTINEL: &str = "\0__TURBO_INVALID_NON_UTF8_LEAN_PATH__\0";

thread_local! {
    static SCOPED_CALLER_ENV: std::cell::RefCell<Option<(Option<String>, Option<PathBuf>)>> = const { std::cell::RefCell::new(None) };
}

pub(crate) struct ScopedCallerEnvGuard(Option<(Option<String>, Option<PathBuf>)>);
impl ScopedCallerEnvGuard {
    pub(crate) fn new(lean_path: Option<String>, caller_cwd: Option<PathBuf>) -> Self {
        Self(SCOPED_CALLER_ENV.with(|c| c.replace(Some((lean_path, caller_cwd)))))
    }
}
impl Drop for ScopedCallerEnvGuard {
    fn drop(&mut self) { SCOPED_CALLER_ENV.with(|c| *c.borrow_mut() = self.0.take()); }
}

pub(crate) fn apply_scoped_caller_lean_path(cmd: &mut Command) -> Result<()> {
    match caller_lean_path_utf8()? {
        Some(lp) => { cmd.env("LEAN_PATH", lp); }
        None => { cmd.env_remove("LEAN_PATH"); }
    }
    Ok(())
}

pub(crate) fn default_lean_path_anchor_cwd() -> Result<Option<PathBuf>> {
    if let Some((_, cwd_opt)) = SCOPED_CALLER_ENV.with(|c| c.borrow().clone()) {
        return Ok(cwd_opt);
    }
    if std::env::var_os("TURBO_LEAN_DAEMON").is_some() {
        return Ok(None);
    }
    Ok(Some(std::env::current_dir()?))
}

pub(crate) fn path_to_utf8_lean_path_entry(p: &Path) -> Result<String> {
    let valid = |x: &Path| x.to_str().is_some_and(|s| !s.contains('\0'));
    anyhow::ensure!(valid(p), "non-UTF8 LEAN_PATH is unsupported");
    for anc in p.ancestors() {
        anyhow::ensure!(!fs::canonicalize(anc).is_ok_and(|c| !valid(&c)), "non-UTF8 LEAN_PATH is unsupported");
        let mut cur = anc.to_path_buf();
        for _ in 0..40 {
            let Ok(target) = fs::read_link(&cur) else { break };
            anyhow::ensure!(valid(&target), "non-UTF8 LEAN_PATH is unsupported");
            cur = if target.is_absolute() { target } else { cur.parent().unwrap_or_else(|| Path::new("")).join(target) };
            anyhow::ensure!(!cur.ancestors().any(|a| fs::canonicalize(a).is_ok_and(|c| !valid(&c))), "non-UTF8 LEAN_PATH is unsupported");
        }
    }
    Ok(p.to_str().unwrap().to_owned())
}

pub(crate) fn anchor_lean_path_entry_with_base(p: PathBuf, base_opt: Option<&Path>) -> Result<PathBuf> {
    anyhow::ensure!(p.to_str().is_some_and(|s| !s.contains('\0')), "non-UTF8 LEAN_PATH is unsupported");
    let anchored = if p.is_absolute() {
        p
    } else {
        let base = base_opt.filter(|b| !b.as_os_str().is_empty() && b.is_absolute())
            .ok_or_else(|| anyhow::anyhow!("relative LEAN_PATH requires a valid absolute caller cwd"))?;
        path_to_utf8_lean_path_entry(base)?;
        base.join(p)
    };
    let raw_s = path_to_utf8_lean_path_entry(&anchored)?;
    let (mut norm, mut dead) = (PathBuf::new(), false);
    for c in anchored.components() {
        if dead { norm.push(c); continue; }
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => match fs::symlink_metadata(&norm) {
                Ok(m) if m.file_type().is_symlink() => match fs::canonicalize(&norm) {
                    Ok(canon) if fs::metadata(&canon).is_ok_and(|cm| cm.is_dir()) => { norm = canon; norm.pop(); }
                    _ => { dead = true; norm.push(c); }
                },
                Ok(m) if m.file_type().is_dir() => { norm.pop(); }
                _ => { dead = true; norm.push(c); }
            },
            other => norm.push(other),
        }
    }
    if !dead && (raw_s.ends_with('/') || raw_s.ends_with("/.")) && fs::metadata(&norm).is_ok_and(|m| !m.is_dir()) {
        norm.push(".");
    }
    path_to_utf8_lean_path_entry(&norm)?;
    Ok(norm)
}

pub(crate) fn anchor_lean_path_entry(p: PathBuf) -> Result<PathBuf> {
    anchor_lean_path_entry_with_base(p, default_lean_path_anchor_cwd()?.as_deref())
}

pub(crate) fn anchor_lean_path_str(raw: &str, base_opt: Option<&Path>) -> Result<String> {
    anyhow::ensure!(!raw.contains('\0'), "non-UTF8 LEAN_PATH is unsupported");
    split_lean_path_entries(std::ffi::OsStr::new(raw))
        .map(|p| anchor_lean_path_entry_with_base(p, base_opt).and_then(|a| path_to_utf8_lean_path_entry(&a)))
        .collect::<Result<Vec<_>>>()
        .map(|v| v.join(":"))
}

static INITIAL_CALLER_LEAN_PATH: std::sync::OnceLock<(Option<std::ffi::OsString>, Option<String>)> = std::sync::OnceLock::new();

pub(crate) fn raw_caller_lean_path_os() -> Option<std::ffi::OsString> {
    if let Some((lp_opt, _)) = SCOPED_CALLER_ENV.with(|c| c.borrow().clone()) {
        return lp_opt.map(std::ffi::OsString::from);
    }
    if std::env::var_os("TURBO_LEAN_DAEMON").is_some() { return None; }
    let cur = std::env::var_os("LEAN_PATH");
    #[cfg(not(test))]
    if let Some((raw, Some(anchored))) = INITIAL_CALLER_LEAN_PATH.get() {
        if cur.as_deref() == Some(std::ffi::OsStr::new(anchored)) { return raw.clone(); }
    }
    cur
}

pub(crate) fn caller_lean_path_utf8() -> Result<Option<String>> {
    if let Some((lp_opt, cwd_opt)) = SCOPED_CALLER_ENV.with(|c| c.borrow().clone()) {
        return lp_opt.map(|raw| anchor_lean_path_str(&raw, cwd_opt.as_deref())).transpose();
    }
    if std::env::var_os("TURBO_LEAN_DAEMON").is_some() {
        return Ok(None);
    }
    let (cwd, raw_os) = (std::env::current_dir().ok(), std::env::var_os("LEAN_PATH"));
    let res = raw_os.clone()
        .map(|os| {
            let raw = os.into_string().ok().filter(|s| !s.contains('\0'))
                .ok_or_else(|| anyhow::anyhow!("non-UTF8 LEAN_PATH is unsupported"))?;
            anchor_lean_path_str(&raw, cwd.as_deref())
        })
        .transpose()?;
    let _ = INITIAL_CALLER_LEAN_PATH.set((raw_os, res.clone()));
    Ok(res)
}

pub(crate) fn ensure_caller_lean_path_utf8() -> Result<()> { caller_lean_path_utf8().map(|_| ()) }

pub(crate) fn split_lean_path_entries(lp: &std::ffi::OsStr) -> impl Iterator<Item = PathBuf> + '_ {
    std::env::split_paths(lp).filter(|p| !p.as_os_str().is_empty())
}

pub(crate) fn try_trusted_lean_path_dirs(cfg: &ProjectConfig) -> Result<Vec<PathBuf>> {
    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
    Ok(caller_lean_path_utf8()?
        .into_iter()
        .flat_map(|lp| split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect::<Vec<_>>())
        .filter(|p| p.is_dir() && !crate::zygote::is_toolchain_dir_match(p, tc_opt))
        .collect())
}

pub(super) fn trusted_lean_path_dirs(cfg: &ProjectConfig) -> Vec<PathBuf> {
    try_trusted_lean_path_dirs(cfg).unwrap_or_default()
}

pub(crate) fn pkg_lean_lib_dir(pkg: &PackageConfig) -> PathBuf {
    pkg.build_root().join(&pkg.lean_lib_dir)
}

pub(crate) fn dir_claims_module_prefix(dir: &Path, pkg_head: &str) -> bool {
    !pkg_head.is_empty()
        && (dir.join(pkg_head).is_dir() || fs::symlink_metadata(dir.join(format!("{pkg_head}.olean"))).is_ok())
}

// Every valid Lake glob fixes the first filesystem component, even for `«A.B».C`.
// Only an actual expansion can establish ownership (empty .+, missing sibling roots,
// etc.). Remember positive shadow vetoes only: a generated source can add a claim
// mid-command. Output directories and exe roots are always probed live.
type LibClaims = BTreeMap<(PathBuf, Vec<GlobSpec>), HashSet<String>>;
static LIB_CLAIMS: OnceLock<Mutex<LibClaims>> = OnceLock::new();

pub(crate) fn pkg_libs_claim_module_prefix(pkg: &PackageConfig, pkg_head: &str) -> bool {
    let matches_head = |m: &str| module_first_rel_segment(m) == pkg_head;
    !pkg_head.is_empty() && pkg.libs.iter().any(|lib| {
        let possible = if lib.globs.is_empty() {
            lib.roots.iter().any(|m| matches_head(m))
        } else {
            lib.globs.iter().any(|g| match g {
                GlobSpec::One(m) | GlobSpec::Submodules(m) | GlobSpec::AndSubmodules(m) => matches_head(m),
            })
        };
        if !possible { return false; }
        if lib.globs.iter().all(|g| matches!(g, GlobSpec::One(_))) {
            return expand_lib_configured_modules(pkg, lib).is_ok();
        }
        let mut src = pkg.pkg_root.join(&pkg.src_dir);
        if let Some(dir) = &lib.src_dir { src.push(dir); }
        let key = (src, lib.globs.clone());
        let window = current_memo_window();
        let memo = LIB_CLAIMS.get_or_init(Default::default);
        if memo.lock().unwrap_or_else(|e| e.into_inner()).get(&key).is_some_and(|s| s.contains(pkg_head)) {
            return true;
        }
        let Ok(modules) = expand_lib_configured_modules(pkg, lib) else { return false };
        let heads: HashSet<_> = modules.iter().map(|(m, _)| module_first_rel_segment(m)).collect();
        let claimed = heads.contains(pkg_head);
        let mut cache = memo.lock().unwrap_or_else(|e| e.into_inner());
        if current_memo_window() == window { cache.insert(key, heads); }
        claimed
    })
}

fn pkg_exe_rels_for_head<'a>(pkg: &'a PackageConfig, pkg_head: &'a str) -> impl Iterator<Item = (&'a str, String)> + 'a {
    let base = pkg.pkg_root.join(&pkg.src_dir);
    pkg.exes.iter().filter_map(move |e| {
        let rel = module_name_to_rel_slash(&e.root);
        let sd = e.src_dir.as_ref().map_or_else(|| base.clone(), |d| base.join(d));
        (!pkg_head.is_empty() && rel.split('/').next() == Some(pkg_head) && sd.join(format!("{rel}.lean")).is_file())
            .then_some((e.root.as_str(), rel))
    })
}

pub(crate) fn pkg_claims_module_prefix(pkg: &PackageConfig, lib_dir: &Path, pkg_head: &str) -> bool {
    dir_claims_module_prefix(lib_dir, pkg_head)
        || pkg_exe_rels_for_head(pkg, pkg_head).next().is_some()
        || pkg_libs_claim_module_prefix(pkg, pkg_head)
}

fn pkg_dir_prefix_solely_owned_by_exes(pkg: &PackageConfig, is_root: bool, lib_dir: &Path, pkg_head: &str) -> bool {
    const EXTS: [&str; 13] = [
        "olean", "olean.hash", "olean.server", "olean.server.hash", "olean.private",
        "olean.private.hash", "ilean", "ilean.hash", "ir", "ir.hash", "trace", "ltar", "ltar.hash",
    ];
    let exes: Vec<String> = pkg_exe_rels_for_head(pkg, pkg_head)
        .filter(|(root, _)| resolve_importable_module_in_package(pkg, is_root, root).is_none())
        .map(|(_, rel)| rel)
        .collect();
    if exes.is_empty()
        || fs::symlink_metadata(lib_dir.join(format!("{pkg_head}.olean")))
            .is_ok_and(|m| !m.file_type().is_file() || !exes.iter().any(|r| r == pkg_head))
    {
        return false;
    }
    let sub = lib_dir.join(pkg_head);
    let Ok(sm) = fs::symlink_metadata(&sub) else { return true };
    if !sm.file_type().is_dir() { return false; }
    let mut stack = vec![sub];
    while let Some(d) = stack.pop() {
        let Ok(rd) = fs::read_dir(&d) else { return false };
        let mut n = 0usize;
        for ent in rd {
            n += 1;
            let Ok(p) = ent.map(|e| e.path()) else { return false };
            let (Ok(em), Ok(rel)) = (fs::symlink_metadata(&p), p.strip_prefix(lib_dir)) else { return false };
            let rs = rel.to_string_lossy().replace('\\', "/");
            if em.file_type().is_dir() && exes.iter().any(|r| r.starts_with(&format!("{rs}/"))) {
                stack.push(p);
            } else if !em.file_type().is_file() || !exes.iter().any(|r| EXTS.iter().any(|x| rs == format!("{r}.{x}"))) {
                return false;
            }
        }
        if n == 0 { return false; }
    }
    true
}

pub(crate) fn other_pkg_shadows_exe_prefix(cfg: &ProjectConfig, spec_pkg_root: &Path, pkg_head: &str) -> bool {
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let (target_root, mut precedes_spec) = (canon(spec_pkg_root), true);
    for p in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        if canon(&p.pkg_root) == target_root {
            precedes_spec = false;
            continue;
        }
        let (lib_dir, is_root) = (pkg_lean_lib_dir(p), p.pkg_root == cfg.root_pkg.pkg_root);
        if pkg_libs_claim_module_prefix(p, pkg_head)
            || (dir_claims_module_prefix(&lib_dir, pkg_head)
                && (precedes_spec || !pkg_dir_prefix_solely_owned_by_exes(p, is_root, &lib_dir, pkg_head)))
        {
            return true;
        }
    }
    false
}

pub(crate) fn root_lib_shadows(cfg: &ProjectConfig, mod_name: &str) -> Option<PathBuf> {
    let rel = module_name_to_rel_slash(mod_name);
    let pkg_head = rel.split('/').next().unwrap_or_default();
    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
    let root_lib = pkg_lean_lib_dir(&cfg.root_pkg);
    (!crate::zygote::is_toolchain_dir_match(&root_lib, tc_opt)
        && pkg_claims_module_prefix(&cfg.root_pkg, &root_lib, pkg_head))
    .then_some(root_lib)
}

pub(crate) fn earlier_pkg_lib_shadows(
    cfg: &ProjectConfig,
    stop_at_lib_dir: Option<&Path>,
    mod_name: &str,
) -> Option<PathBuf> {
    let rel = module_name_to_rel_slash(mod_name);
    let pkg_head = rel.split('/').next().unwrap_or_default();
    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
    for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        let lib_dir = pkg_lean_lib_dir(pkg);
        if stop_at_lib_dir.is_some_and(|stop| lib_dir == stop) {
            break;
        }
        if !crate::zygote::is_toolchain_dir_match(&lib_dir, tc_opt)
            && pkg_claims_module_prefix(pkg, &lib_dir, pkg_head)
        {
            return Some(lib_dir);
        }
    }
    None
}

pub(crate) fn resolve_import_site(cfg: &ProjectConfig, imp: &str) -> ImportSite {
    if resolve_importable_module_in_package(&cfg.root_pkg, true, imp).is_none() && root_lib_shadows(cfg, imp).is_some() {
        return ImportSite::Unresolved;
    }
    let mut deps = cfg.dep_pkgs.iter().filter_map(|dp| resolve_importable_module_in_package(dp, false, imp));
    match (deps.next(), deps.next()) {
        (Some(spec), None) => {
            return if earlier_pkg_lib_shadows(cfg, Some(&spec.build_lib_lean_dir), imp).is_some() {
                ImportSite::Unresolved
            } else {
                ImportSite::Module(Box::new(spec))
            };
        }
        (Some(_), Some(_)) => return ImportSite::Unresolved,
        _ => {}
    }
    if earlier_pkg_lib_shadows(cfg, None, imp).is_some() {
        return ImportSite::Unresolved;
    }
    let Ok(lp_dirs) = (if cfg.is_untrusted { Ok(Vec::new()) } else { try_trusted_lean_path_dirs(cfg) }) else {
        return ImportSite::Unresolved;
    };
    if !cfg.is_untrusted {
        let rel_mod = module_name_to_rel_slash(imp);
        let pkg_head = rel_mod.split('/').next().unwrap_or_default();
        let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
        if let Some(first_dir) = lp_dirs
            .into_iter()
            .find(|d| !crate::zygote::is_toolchain_dir_match(d, tc_opt) && dir_claims_module_prefix(d, pkg_head))
        {
            let cand = first_dir.join(format!("{rel_mod}.olean"));
            return if cand.is_file()
                && !is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &cand)
            {
                ImportSite::Prebuilt(cand)
            } else {
                ImportSite::Unresolved
            };
        }
    }
    if is_builtin_toolchain_module(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), imp) {
        ImportSite::Toolchain
    } else {
        ImportSite::Unresolved
    }
}

pub(crate) fn spec_olean_path(spec: &DiscoveredModuleSpec) -> PathBuf {
    spec.build_lib_lean_dir.join(format!(
        "{}.olean",
        module_name_to_rel_slash(&spec.module_name)
    ))
}

pub(crate) fn spec_rel_src(spec: &DiscoveredModuleSpec) -> String {
    spec.src_path
        .strip_prefix(&spec.pkg_root)
        .unwrap_or(&spec.src_path)
        .to_string_lossy()
        .replace('\\', "/")
}

/// Required pin for a direct import of a verified module entry:
/// `full_pin` is always present for non-toolchain imports; `tier_pin` is optional
/// `(visibility, expected_tier_digest)` when a `module` importer recorded export/meta tier pins.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ImportPinSpec<'a> {
    pub full_pin: &'a str,
    pub tier_pin: Option<(DepImportVisibility, &'a str)>,
}

/// Aggregate required visibility for each direct import of `hdr`.
pub(crate) fn header_direct_import_visibilities(
    hdr: &HeaderInfo,
) -> HashMap<String, DepImportVisibility> {
    let mut map: HashMap<String, DepImportVisibility> = HashMap::new();
    if !hdr.is_module {
        for imp in &hdr.imports {
            map.insert(imp.clone(), DepImportVisibility::All);
        }
        return map;
    }
    for spec in &hdr.import_specs {
        let vis = if spec.import_all {
            DepImportVisibility::All
        } else if spec.is_meta {
            DepImportVisibility::MetaExport
        } else {
            DepImportVisibility::PublicExport
        };
        map.entry(spec.module.clone())
            .and_modify(|cur| *cur = (*cur).max(vis))
            .or_insert(vis);
    }
    map
}

pub(crate) fn entry_import_pin_spec<'a>(
    entry: &'a VerifiedDepModuleEntry,
    hdr: &HeaderInfo,
    vis_map: &HashMap<String, DepImportVisibility>,
    imp: &str,
) -> Option<ImportPinSpec<'a>> {
    let full_pin = entry.import_olean_digests.get(imp)?.as_str();
    let tier_pin = if hdr.is_module {
        match vis_map
            .get(imp)
            .copied()
            .unwrap_or(DepImportVisibility::All)
        {
            DepImportVisibility::PublicExport => entry
                .import_export_digests
                .get(imp)
                .filter(|s| !s.is_empty())
                .map(|s| (DepImportVisibility::PublicExport, s.as_str())),
            DepImportVisibility::MetaExport => entry
                .import_meta_digests
                .get(imp)
                .filter(|s| !s.is_empty())
                .map(|s| (DepImportVisibility::MetaExport, s.as_str())),
            DepImportVisibility::All => None,
        }
    } else {
        None
    };
    Some(ImportPinSpec { full_pin, tier_pin })
}

/// P0-4: whether `entry`'s `.olean` was elaborated against the current artifacts of its direct
/// imports. `pin_current(import, pin)` judges each import; only toolchain imports may be
/// unpinned, and every pin must name a current import.
pub(crate) fn verified_entry_imports_current(
    entry: &VerifiedDepModuleEntry,
    imports: &[String],
    mut pin_current: impl FnMut(&str, Option<&str>) -> bool,
) -> bool {
    entry
        .import_olean_digests
        .keys()
        .all(|k| imports.contains(k))
        && imports
            .iter()
            .all(|imp| pin_current(imp, entry.import_olean_digests.get(imp).map(String::as_str)))
}

/// Visibility-aware counterpart of [`verified_entry_imports_current`]: when `hdr.is_module`,
/// direct imports at `PublicExport` or `MetaExport` visibility carry their recorded tier pin.
pub(crate) fn verified_entry_imports_current_for_header(
    entry: &VerifiedDepModuleEntry,
    hdr: &HeaderInfo,
    mut pin_current: impl FnMut(&str, Option<ImportPinSpec<'_>>) -> bool,
) -> bool {
    let vis_map = header_direct_import_visibilities(hdr);
    entry
        .import_olean_digests
        .keys()
        .all(|k| hdr.imports.contains(k))
        && entry
            .import_export_digests
            .keys()
            .all(|k| hdr.imports.contains(k))
        && entry
            .import_meta_digests
            .keys()
            .all(|k| hdr.imports.contains(k))
        && hdr
            .imports
            .iter()
            .all(|imp| pin_current(imp, entry_import_pin_spec(entry, hdr, &vis_map, imp)))
}

/// Check-time judgement of an import pinned at `pin` from the root package, resolved as at build
/// time (root package first): prebuilt `.olean`s are re-digested; root- and dependency-package
/// modules must have a consistent closure (`dep_pkg_import_pins_consistent`), memoized per
/// manifest load when `strict_policy` is true.
#[cfg(test)]
pub(crate) fn import_pin_current(
    cfg: &ProjectConfig,
    memo: &DepImportMemo,
    imp: &str,
    pin: Option<ImportPinSpec<'_>>,
) -> bool {
    let ignore_mtime_skew =
        !crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root);
    with_shared_lake_closure_cache(cfg, false, ignore_mtime_skew, |cache| {
        import_pin_current_with_policy(cfg, memo, cache, imp, pin, true)
    })
}

/// Elaboration-freshness counterpart of `import_pin_current`: accepts mixed turbo + Lake closures
/// (without kernel-audit policy requirements) and never mutates the strict `DepImportMemo`.
pub(crate) fn import_pin_fresh_for_build(
    cfg: &ProjectConfig,
    cache: &mut LakeClosureCache,
    imp: &str,
    pin: Option<ImportPinSpec<'_>>,
) -> bool {
    let non_strict_memo = DepImportMemo::default();
    import_pin_current_with_policy(cfg, &non_strict_memo, cache, imp, pin, false)
}

pub(crate) fn import_pin_current_with_policy(
    cfg: &ProjectConfig,
    memo: &DepImportMemo,
    cache: &mut LakeClosureCache,
    imp: &str,
    pin: Option<ImportPinSpec<'_>>,
    strict_policy: bool,
) -> bool {
    let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, imp) {
        Some(spec) => ImportSite::Module(Box::new(spec)),
        None => resolve_import_site(cfg, imp),
    };
    match (site, pin) {
        (ImportSite::Toolchain, None) => true,
        (ImportSite::Prebuilt(olean), Some(pin_spec)) => {
            olean_digest_is(cfg, &olean, pin_spec.full_pin)
                && prebuilt_olean_export_info(cfg, strict_policy, &olean, cache).is_some()
        }
        (ImportSite::Module(spec), Some(pin_spec)) => {
            dep_pkg_import_pins_consistent(cfg, memo, cache, *spec, pin_spec, strict_policy)
        }
        _ => false,
    }
}

/// Check whether `entry` (whose full artifact set was already verified current at `olean_path`)
/// satisfies `pin_spec` for a module whose current header has `target_is_module`.
pub(super) fn entry_matches_import_pin_spec(
    olean_path: &Path,
    entry: &VerifiedDepModuleEntry,
    target_is_module: bool,
    pin_spec: &ImportPinSpec<'_>,
) -> bool {
    if entry.olean_artifact_digest == pin_spec.full_pin {
        return true;
    }
    if !target_is_module {
        return false;
    }
    let Some((vis, expected_tier)) = pin_spec.tier_pin else {
        return false;
    };
    if expected_tier.is_empty() {
        return false;
    }
    match vis {
        DepImportVisibility::PublicExport => {
            if !entry.olean_export_digest.is_empty() && entry.olean_export_digest != expected_tier {
                return false;
            }
            if !entry.artifact_stat_fingerprint.is_empty() && !entry.olean_export_digest.is_empty()
            {
                return true;
            }
            compute_dep_export_olean_digest_with_policy(olean_path, true)
                .is_ok_and(|d| d == expected_tier)
        }
        DepImportVisibility::MetaExport => {
            if !entry.olean_meta_digest.is_empty() && entry.olean_meta_digest != expected_tier {
                return false;
            }
            if !entry.artifact_stat_fingerprint.is_empty() && !entry.olean_meta_digest.is_empty() {
                return true;
            }
            compute_dep_meta_olean_digest_with_policy(olean_path, true)
                .is_ok_and(|d| d == expected_tier)
        }
        DepImportVisibility::All => false,
    }
}

/// Whether `olean`'s artifact set digests to `pin`, read-only (never creating `.turbo_publish.lock`).
pub(crate) fn olean_digest_is(_cfg: &ProjectConfig, olean: &Path, pin: &str) -> bool {
    compute_olean_artifact_set_digest_with_policy(olean, true).is_ok_and(|d| d == pin)
}

/// Device/inode/size/mtime/ctime fingerprint of an `.olean` artifact set, returned only when
/// every present artifact is a non-symlink regular file on a subsecond-timestamp filesystem
/// whose `ctime` already predates `now_ns - STAT_TRUST_WINDOW_NS`.
pub(super) fn olean_artifact_stat_fingerprint_for_store(olean: &Path) -> Option<String> {
    #[cfg(unix)]
    {
        let now_ns = crate::zygote::wall_clock_ns();
        let mut h = blake3::Hasher::new();
        for (tag, path) in olean_artifact_paths(olean) {
            h.update(tag.as_bytes());
            match fs::symlink_metadata(&path) {
                Ok(m) if !m.file_type().is_symlink() && m.is_file() => {
                    let sig = crate::zygote::OleanFileStatSig::from_meta(&m);
                    if !olean_stat_sig_trusted_at(&sig, now_ns) {
                        return None;
                    }
                    h.update(&sig.dev.to_le_bytes());
                    h.update(&sig.ino.to_le_bytes());
                    h.update(&sig.size.to_le_bytes());
                    h.update(&sig.mtime_sec.to_le_bytes());
                    h.update(&sig.mtime_nsec.to_le_bytes());
                    h.update(&sig.ctime_sec.to_le_bytes());
                    h.update(&sig.ctime_nsec.to_le_bytes());
                }
                Ok(_) => return None,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    h.update(b"-");
                }
                Err(_) => return None,
            }
        }
        Some(h.finalize().to_hex().to_string())
    }
    #[cfg(not(unix))]
    {
        let _ = olean;
        None
    }
}

/// Whether the `.olean` artifact set at `olean` still matches `entry`: by its recorded stat
/// fingerprint (once past the sub-tick cooldown window), else by re-hashing.
pub(crate) fn entry_artifacts_current(
    cfg: &ProjectConfig,
    olean: &Path,
    entry: &VerifiedDepModuleEntry,
) -> bool {
    (!entry.artifact_stat_fingerprint.is_empty()
        && olean_artifact_stat_fingerprint_for_store(olean).as_deref()
            == Some(entry.artifact_stat_fingerprint.as_str()))
        || olean_digest_is(cfg, olean, &entry.olean_artifact_digest)
}

/// After Lake refreshed dependency-package module `imp`, drop its now-outdated verified-sources
/// entry (or an unparseable manifest), so the module counts as Lake-managed from then on.
pub(crate) fn forget_refreshed_dep_module(cfg: &ProjectConfig, imp: &str) {
    let ImportSite::Module(root_spec) = resolve_import_site(cfg, imp) else {
        return;
    };
    let root_key = (root_spec.pkg_root.clone(), root_spec.module_name.clone());
    let mut visited = HashSet::new();
    let mut postorder: Vec<DiscoveredModuleSpec> = Vec::new();
    let mut stack = vec![(*root_spec, false)];
    while let Some((spec, expanded)) = stack.pop() {
        let key = (spec.pkg_root.clone(), spec.module_name.clone());
        if expanded {
            postorder.push(spec);
            continue;
        }
        if !visited.insert(key) {
            continue;
        }
        let sub_imps = fs::read_to_string(&spec.src_path)
            .ok()
            .map(|s| parse_header_info(&s))
            .filter(|h| h.header_error.is_none())
            .map(|h| h.imports)
            .unwrap_or_default();
        stack.push((spec, true));
        for sub in sub_imps {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, &sub) {
                Some(rs) => ImportSite::Module(Box::new(rs)),
                None => resolve_import_site(cfg, &sub),
            };
            if let ImportSite::Module(sub_spec) = site {
                if !visited.contains(&(sub_spec.pkg_root.clone(), sub_spec.module_name.clone())) {
                    stack.push((*sub_spec, false));
                }
            }
        }
    }
    for spec in postorder {
        let path = spec
            .pkg_root
            .join(".lake/build/.turbo_verified_sources.json");
        let bytes = match fs::read(&path) {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => {
                let _ = fs::remove_file(&path);
                continue;
            }
        };
        let Ok(mut manifest) = serde_json::from_slice::<VerifiedDepManifest>(&bytes) else {
            let _ = fs::remove_file(&path);
            continue;
        };
        let rel = spec_rel_src(&spec);
        let is_root_imp = spec.pkg_root == root_key.0 && spec.module_name == root_key.1;
        let should_drop = manifest.modules.get(&rel).is_some_and(|entry| {
            is_root_imp
                || !with_shared_lake_closure_cache(
                    cfg,
                    false,
                    !crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root),
                    |cache| {
                        dep_pkg_import_pins_consistent(
                            cfg,
                            &DepImportMemo::default(),
                            cache,
                            spec.clone(),
                            ImportPinSpec {
                                full_pin: &entry.olean_artifact_digest,
                                tier_pin: None,
                            },
                            false,
                        )
                    },
                )
        });
        if should_drop && manifest.modules.remove(&rel).is_some() {
            if let Ok(json) = serde_json::to_vec(&manifest) {
                let _ = fs::write(&path, json);
            }
        }
    }
}

/// Sidecar coherence only. A cache-restored trace passes here; callers pair this with the
/// manifest's `src_blake3` and import pins or with `root_pkg_lake_module_stale`, which recomputes
/// its `depHash`.
pub(crate) fn root_module_lake_sidecars_current(cfg: &ProjectConfig, imp: &str) -> bool {
    let Some(spec) = resolve_importable_module_in_package(&cfg.root_pkg, true, imp) else {
        return false;
    };
    let Ok(src) = fs::read_to_string(&spec.src_path) else {
        return false;
    };
    root_module_lake_sidecars_current_with_src(cfg, imp, &spec, &src)
}

pub(crate) fn root_module_lake_sidecars_current_with_analysis_cached(
    _cfg: &ProjectConfig,
    imp: &str,
    spec: &DiscoveredModuleSpec,
    analysis: &CachedSourceAnalysis,
    cache: &mut LakeClosureCache,
) -> bool {
    let hdr = &analysis.header;
    if hdr.header_error.is_some() {
        return false;
    }
    let needs_c = spec.precompile_modules
        || spec.emit_c_default
        || spec.is_exe_target
        || hdr.has_c_export
        || global_emit_c_enabled();
    let olean_path = spec_olean_path(spec);
    let trace_path = olean_path.with_extension("trace");
    let key = (olean_path.clone(), needs_c, true);
    if let Some(&(os, ts, sh)) = cache.verified_sidecars.get(&key) {
        if sh == analysis.lake_text_hash
            && path_regular_stat_sig_nofollow(&olean_path) == Some(os)
            && path_regular_stat_sig_nofollow(&trace_path) == Some(ts)
        {
            return true;
        }
        cache.verified_sidecars.remove(&key);
    }
    let non_synth_ok = verify_module_lake_sidecars_with_src_hash_impl(
        &olean_path,
        Some(&spec.build_ir_dir),
        &module_name_to_rel_slash(imp),
        Some(analysis.lake_text_hash),
        hdr.is_module,
        needs_c,
        false,
        true,
        !needs_c,
        false,
    )
    .is_ok();
    let ok = non_synth_ok
        || verify_module_lake_sidecars_with_src_hash_impl(
            &olean_path,
            Some(&spec.build_ir_dir),
            &module_name_to_rel_slash(imp),
            Some(analysis.lake_text_hash),
            hdr.is_module,
            needs_c,
            false,
            true,
            !needs_c,
            true,
        )
        .is_ok();
    if ok {
        if let (Some(os), Some(ts)) = (
            path_regular_stat_sig_nofollow(&olean_path),
            path_regular_stat_sig_nofollow(&trace_path),
        ) {
            cache.verified_sidecars.insert(key, (os, ts, analysis.lake_text_hash));
            if non_synth_ok {
                cache
                    .verified_sidecars
                    .insert((olean_path, needs_c, false), (os, ts, analysis.lake_text_hash));
            }
        }
    }
    ok
}

pub(crate) fn root_module_lake_sidecars_current_with_src(
    _cfg: &ProjectConfig,
    imp: &str,
    spec: &DiscoveredModuleSpec,
    src: &str,
) -> bool {
    let hdr = parse_header_info(src);
    let needs_c = spec.precompile_modules
        || spec.emit_c_default
        || spec.is_exe_target
        || hdr.has_c_export
        || global_emit_c_enabled();
    hdr.header_error.is_none()
        && verify_module_lake_sidecars_dep_hash_recomputed_ext(
            &spec_olean_path(spec),
            Some(&spec.build_ir_dir),
            &module_name_to_rel_slash(imp),
            src,
            hdr.is_module,
            needs_c,
            false,
            true,
            !needs_c,
        )
        .is_ok()
}

/// Whether dependency-package module `imp` lacks a built `.olean` on disk.
pub(crate) fn dep_pkg_module_missing_olean(cfg: &ProjectConfig, imp: &str) -> bool {
    matches!(resolve_import_site(cfg, imp), ImportSite::Module(s) if !spec_olean_path(&s).is_file())
}

/// Whether root-package module `imp`'s existing on-disk `.olean` is stale against its Lake
/// `.trace` / sidecars and transitive import closure (when not already proven by a turbo manifest
/// entry). A missing `.olean` returns `false` so `build_missing` policy stays with the caller.
pub(crate) fn root_pkg_lake_module_stale(
    cfg: &ProjectConfig,
    cache: &mut LakeClosureCache,
    imp: &str,
) -> bool {
    let Some(spec) = resolve_importable_module_in_package(&cfg.root_pkg, true, imp) else {
        return false;
    };
    let olean = spec_olean_path(&spec);
    if fs::symlink_metadata(&olean).is_err() {
        return false;
    }
    if cfg.lean_bin.as_os_str().is_empty() {
        return true;
    }
    let mut visiting = HashSet::new();
    lake_closure_export_info(cfg, &spec, false, cache, &mut visiting).is_none()
}

/// Whether dependency-package module `imp` may be stale before elaboration. A missing `.olean`
/// returns `false` (`dep_pkg_module_missing_olean` handles `build_missing`), unless the package
/// manifest is unreadable/corrupt or had a recorded entry whose artifacts vanished. Any present
/// `.olean` — whether recorded in `.turbo_verified_sources.json` or Lake-built without a manifest
/// entry — must prove its own artifacts, source/options, and entire transitive import closure
/// consistent, or fail closed (`true`).
pub(crate) fn dep_pkg_module_stale(
    cfg: &ProjectConfig,
    memo: &DepImportMemo,
    cache: &mut LakeClosureCache,
    imp: &str,
) -> bool {
    let spec = match resolve_import_site(cfg, imp) {
        ImportSite::Module(spec) => spec,
        ImportSite::Prebuilt(olean) => {
            return prebuilt_olean_export_info(cfg, false, &olean, cache).is_none()
        }
        // Two dependency packages own the name: no single closure is safe to elaborate against.
        ImportSite::Unresolved => return true,
        _ => return false,
    };
    let Ok(expected_lake_inputs) = cache.workspace_lake_inputs_digest_cached(cfg) else {
        return true;
    };
    let Some(cached_manifest) = load_cached_pkg_manifest(
        &mut cache.manifests,
        cfg,
        &spec,
        false,
        &expected_lake_inputs,
    )
    else {
        return true;
    };
    let olean = spec_olean_path(&spec);
    let olean_present = fs::symlink_metadata(&olean).is_ok();
    if let Some(entry) = cached_manifest
        .raw
        .as_ref()
        .and_then(|r| r.as_ref().ok())
        .and_then(|m| m.modules.get(&spec_rel_src(&spec)))
        .cloned()
    {
        return cfg.lean_bin.as_os_str().is_empty()
            || !dep_pkg_import_pins_consistent(
                cfg,
                memo,
                cache,
                *spec,
                ImportPinSpec {
                    full_pin: &entry.olean_artifact_digest,
                    tier_pin: None,
                },
                false,
            );
    }
    if !olean_present {
        return !cache.post_lake_refresh
            && !is_git_pinned_manifest_package(cfg, &spec)
            && package_by_root(cfg, &spec.pkg_root).is_some_and(|p| !p.inputs.is_empty());
    }
    if cfg.lean_bin.as_os_str().is_empty() {
        return true;
    }
    let mut visiting = HashSet::new();
    lake_closure_export_info(cfg, &spec, false, cache, &mut visiting).is_none()
}

pub(super) fn lake_import_trace_entries(
    parent_is_module: bool,
    imp: &ParsedImport,
    exp_info: &LakeModuleExportInfo,
) -> [serde_json::Value; 2] {
    if !parent_is_module {
        [
            serde_json::json!([
                format!("{} transitive imports (legacy)", imp.module),
                format!("{:016x}", exp_info.legacy_trans_trace)
            ]),
            serde_json::json!([
                format!("{}:importAllArts", imp.module),
                format!("{:016x}", exp_info.all_arts_trace)
            ]),
        ]
    } else if imp.import_all {
        [
            serde_json::json!([
                format!("{} transitive imports (all)", imp.module),
                format!("{:016x}", exp_info.all_trans_trace)
            ]),
            serde_json::json!([
                format!("{}:importAllArts", imp.module),
                format!("{:016x}", exp_info.all_arts_trace)
            ]),
        ]
    } else if imp.is_meta {
        [
            serde_json::json!([
                format!("{} transitive imports (meta)", imp.module),
                format!("{:016x}", exp_info.meta_trans_trace)
            ]),
            serde_json::json!([
                format!("{}:importArts (meta)", imp.module),
                format!("{:016x}", exp_info.meta_arts_trace)
            ]),
        ]
    } else {
        [
            serde_json::json!([
                format!("{} transitive imports (public)", imp.module),
                format!("{:016x}", exp_info.trans_trace)
            ]),
            serde_json::json!([
                format!("{}:importArts", imp.module),
                format!("{:016x}", exp_info.arts_trace)
            ]),
        ]
    }
}

pub(super) fn fold_lake_export_traces(
    trans_trace: &mut u64,
    meta_trans_trace: &mut u64,
    all_trans_trace: &mut u64,
    legacy_trans_trace: &mut u64,
    sub_imp: &ParsedImport,
    sub_exp: &LakeModuleExportInfo,
) {
    *legacy_trans_trace = lake_mix_hash(
        lake_mix_hash(*legacy_trans_trace, sub_exp.legacy_trans_trace),
        sub_exp.all_arts_trace,
    );
    *all_trans_trace = if sub_imp.import_all {
        lake_mix_hash(
            lake_mix_hash(*all_trans_trace, sub_exp.all_trans_trace),
            sub_exp.all_arts_trace,
        )
    } else if sub_imp.is_meta {
        lake_mix_hash(
            lake_mix_hash(*all_trans_trace, sub_exp.meta_trans_trace),
            sub_exp.meta_arts_trace,
        )
    } else {
        lake_mix_hash(
            lake_mix_hash(*all_trans_trace, sub_exp.trans_trace),
            sub_exp.arts_trace,
        )
    };
    *meta_trans_trace = lake_mix_hash(
        lake_mix_hash(*meta_trans_trace, sub_exp.meta_trans_trace),
        sub_exp.meta_arts_trace,
    );
    if sub_imp.is_exported {
        *trans_trace = if sub_imp.is_meta {
            lake_mix_hash(
                lake_mix_hash(*trans_trace, sub_exp.meta_trans_trace),
                sub_exp.meta_arts_trace,
            )
        } else {
            lake_mix_hash(
                lake_mix_hash(*trans_trace, sub_exp.trans_trace),
                sub_exp.arts_trace,
            )
        };
    }
}

pub(super) fn verify_trace_options_value(lean_options: &LeanOptionsMap, opt_val: &serde_json::Value) -> bool {
    if lean_options.is_empty() {
        return opt_val.as_str() == Some("00000000000006bb")
            || opt_val.as_array().is_some_and(Vec::is_empty);
    }
    let Some(arr) = opt_val.as_array() else {
        return false;
    };
    if arr.len() != lean_options.len() {
        return false;
    }
    let mut expected: BTreeSet<(String, String)> = BTreeSet::new();
    for (k, v) in lean_options {
        let cap = format!("-D{}={}", k.to_lean_string(), v.as_cli_flag_value());
        let hex = format!("{:016x}", lake_hash_text(&cap));
        expected.insert((cap, hex));
    }
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for item in arr {
        let Some(p) = item.as_array() else {
            return false;
        };
        if p.len() != 2 {
            return false;
        }
        let (Some(c), Some(h)) = (p[0].as_str(), p[1].as_str()) else {
            return false;
        };
        let pair = (c.to_string(), h.to_string());
        if !expected.contains(&pair) || !seen.insert(pair) {
            return false;
        }
    }
    seen.len() == expected.len()
}

pub(super) fn verify_lake_trace_options_and_args_values(
    lean_options: &LeanOptionsMap,
    strong_args: &[String],
    tv: &serde_json::Value,
    opt_idx: usize,
) -> bool {
    let Some(inputs_arr) = lake_trace_inputs(tv).and_then(|v| v.as_array()) else {
        return false;
    };
    let Some(opt_pair) = inputs_arr.get(opt_idx).and_then(|v| v.as_array()) else {
        return false;
    };
    if opt_pair.len() != 2
        || opt_pair[0].as_str() != Some("options")
        || !verify_trace_options_value(lean_options, &opt_pair[1])
    {
        return false;
    }
    let Some(args_pair) = inputs_arr.get(opt_idx + 4).and_then(|v| v.as_array()) else {
        return false;
    };
    if args_pair.len() != 2 {
        return false;
    }
    let expected_args_cap = if strong_args.is_empty() {
        "Module.leanArgs: #[]".to_string()
    } else {
        format!("Module.leanArgs: #[{}]", strong_args.join(", "))
    };
    let expected_args_h = format!(
        "{:016x}",
        strong_args
            .iter()
            .fold(LAKE_NIL_HASH, |acc, a| lake_mix_hash(
                acc,
                lake_hash_bytes(a.as_bytes())
            ))
    );
    args_pair[0].as_str() == Some(expected_args_cap.as_str())
        && args_pair[1].as_str() == Some(expected_args_h.as_str())
}

/// For a non-exe module `mod_name` in `pkg`, return the `lean_lib` targets that can build
/// `mod_name` and soundly cover every declarative `input_file`/`input_dir` needed by *any*
/// `lean_lib` in `pkg` that can build `mod_name`.
///
/// - Returns `None` (fail closed) if any required declarative input has `unsupported.is_some()`,
///   or if at least one `lean_lib` can build `mod_name` yet no single `lean_lib` covers every
///   required input (e.g., two libraries declare disjoint non-empty `needs`).
/// - Returns `Some(Vec::new())` only when no `lean_lib` in `pkg` can build `mod_name` (e.g., a
///   target-less package); callers fall back to the resolved target in that case.
pub(super) fn sound_extra_dep_candidate_libs<'a>(
    pkg: &'a PackageConfig,
    mod_name: &str,
) -> Option<Vec<&'a LeanLibConfig>> {
    let l_mod: Vec<&LeanLibConfig> = pkg
        .libs
        .iter()
        .filter(|l| lib_can_build_module(l, mod_name))
        .collect();
    if l_mod.is_empty() {
        return Some(Vec::new());
    }
    let mut required_inputs: BTreeSet<&str> = BTreeSet::new();
    for lib in &l_mod {
        for need in &lib.needs {
            if let Some(inp) = pkg.inputs.iter().find(|i| &i.name == need) {
                if inp.unsupported.is_some() {
                    return None;
                }
                required_inputs.insert(inp.name.as_str());
            }
        }
    }
    let covering: Vec<&LeanLibConfig> = l_mod
        .into_iter()
        .filter(|lib| {
            required_inputs
                .iter()
                .all(|req| lib.needs.iter().any(|n| n == req))
        })
        .collect();
    if covering.is_empty() {
        None
    } else {
        Some(covering)
    }
}

pub(super) struct TraceTargetCandidate {
    pub(super) target_name: String,
    pub(super) platform_independent: Option<bool>,
    pub(super) lean_options: LeanOptionsMap,
    pub(super) strong_args: Vec<String>,
    pub(super) needs_entries: Vec<serde_json::Value>,
    /// Whether the target has `target_needs`; in-memory only (not serialized). Private: other
    /// files read it only through [`TraceTargetCandidate::matchable_by_hash`], and this file's
    /// readers are listed by the census test `pinned_trust_is_granted_in_one_place`.
    target_needs_trust: TargetNeedsTrust,
}

impl TraceTargetCandidate {
    /// Whether the candidate's trace may be matched by hash: its target has no `target_needs`.
    /// A candidate with them is accepted only by the module's [`pinned_trust_grant`].
    pub(super) fn matchable_by_hash(&self) -> bool {
        self.target_needs_trust == TargetNeedsTrust::NoTargetNeeds
    }
}

/// Whether a candidate's target has `target_needs`, read from the target's own config (a target
/// the package does not declare has the caller's `target_needs`, which never lower the marker).
/// Every reader that matches a candidate's trace reads this one value. It carries no refusal:
/// what the needs allow is decided only by the module's one pinned grant
/// ([`pinned_trust_grant`]), so no reader can act on a refusal computed from other inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TargetNeedsTrust {
    /// The target has no `target_needs`: its trace is matched by hash.
    NoTargetNeeds,
    /// The target has `target_needs`: nothing hashes what they make Lake build, so only the
    /// module's pinned grant can accept the trace.
    HasTargetNeeds,
}

/// Why a candidate with `target_needs` never takes the pinned-package trust. The entries are
/// followed through the package's own libraries and executables, and so is what Lake builds for
/// the targets they reach (see [`own_targets_refusal`]). Custom `target`s are not followed: a
/// library needing only the package's custom targets took this trust before any other entry was
/// read (the pin fixes their recipe code), and that is kept, refused only by the candidate's own
/// config (a field it did not read or does not build like Lake, a stored config that predates
/// that record, or, where it links or precompiles, the link and native fields and the
/// `extern_lib`s of the package, see [`reached_lib_refusal`]), and by the check every target
/// Lake could build the module under takes (it compiles the module with other arguments, see
/// [`pinned_trust_targets_refusal`]); a field of the package the reader
/// did not read refuses only a candidate whose entries reach the package's own libraries or
/// executables. An `extern_lib` refuses it instead: no entry could name one before, and Lake
/// links its output into native code. The trust is granted in one place,
/// [`pinned_trust_grant`], which also reads every other library Lake could build the module
/// under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PinnedTrustRefusal {
    /// An entry names another package's target (`@pkg/...`).
    PackageQualified,
    /// An entry is not one of the package's own target names. The reader records no such entry
    /// (Lake also resolves `pkg/target` and `+Module` keys across the workspace), so it fails
    /// closed.
    NotOwnTarget,
    /// The names lead back to a target that is already being followed.
    Cycle,
    /// The package config is unknown, so the names cannot be followed.
    UnknownPackage,
    /// The package does not declare the candidate target, so its own config cannot be read.
    UnknownTarget,
    /// A module Lake builds for a target the names reach imports, directly or through other
    /// modules of the package, a module that is neither the package's own nor the toolchain's.
    ImportsOutsidePackage,
    /// A module Lake builds for a target the names reach cannot be listed, read or parsed, so
    /// what it imports is unknown.
    UnreadModules,
    /// An entry names one of the package's `extern_lib`s, whose recipe (what it fetches and
    /// links) is not read here, or Lake links `extern_lib`s into a target the names reach.
    ExternLibRecipe,
    /// A target the names reach has a field the reader does not read, other than its `needs`
    /// (`extraDepTargets`, link objects, ...), which can make Lake build or link more.
    UnreadTargetConfig,
    /// Another target Lake could build the module under passes Lake other arguments, options or
    /// a platform setting than the spec's own target, so the `.olean` on disk may be that
    /// target's build, not the one an import reads.
    DivergentBuildConfig,
}

/// How the pinned-package trust reads one `target_needs` entry of a package. Both the package's
/// refusals and a candidate's own entries are classified by [`trust_entry`], so the two cannot
/// disagree on which entries name the package's own targets.
enum TrustEntry {
    /// One of the package's own libraries or executables: followed.
    Followed,
    /// One of the package's custom targets: not followed.
    Custom,
    /// Anything else refuses the trust, for this reason.
    Refused(PinnedTrustRefusal),
}

fn trust_entry(pkg: &PackageConfig, entry: &str) -> TrustEntry {
    if entry.starts_with('@') {
        // Checked before every target list: a guillemet-named target (`target «@pkg/evil»`)
        // puts a literal `@`-entry in those lists, and a package-qualified entry must never
        // classify as the package's own target.
        TrustEntry::Refused(PinnedTrustRefusal::PackageQualified)
    } else if pkg.libs.iter().any(|l| l.name == entry) || pkg.exes.iter().any(|e| e.name == entry) {
        TrustEntry::Followed
    } else if pkg.custom_targets.iter().any(|t| t == entry) {
        TrustEntry::Custom
    } else if pkg.extern_libs.iter().any(|x| {
        !x.name.is_empty()
            && (x.name == entry || entry.strip_suffix(".static").is_some_and(|b| b == x.name))
    }) {
        // Both spellings `dep_declared_target_names` records: `<extern>` and `<extern>.static`.
        TrustEntry::Refused(PinnedTrustRefusal::ExternLibRecipe)
    } else {
        TrustEntry::Refused(PinnedTrustRefusal::NotOwnTarget)
    }
}

/// The package's own libraries and executables whose `target_needs`, followed through the
/// package's own libraries and executables they name, refuse the pinned-package trust, each with
/// the first reason found. Targets are visited in declaration order (libraries, then
/// executables) and entries in the order written, so the reasons do not depend on hashing.
pub(super) fn pinned_trust_refusals(pkg: &PackageConfig) -> HashMap<String, PinnedTrustRefusal> {
    let targets: Vec<(&str, &[String])> = pkg
        .libs
        .iter()
        .map(|l| (l.name.as_str(), l.target_needs.as_slice()))
        .chain(
            pkg.exes
                .iter()
                .map(|e| (e.name.as_str(), e.target_needs.as_slice())),
        )
        .collect();
    let mut needs: HashMap<&str, Vec<&str>> = HashMap::new();
    for &(name, entries) in &targets {
        needs
            .entry(name)
            .or_default()
            .extend(entries.iter().map(String::as_str));
    }
    let mut on_path = HashSet::new();
    let mut done = HashSet::new();
    let mut refusals = HashMap::new();
    for &(name, _) in &targets {
        target_pinned_trust_refusal(pkg, name, &needs, &mut on_path, &mut done, &mut refusals);
    }
    refusals
}

fn target_pinned_trust_refusal<'a>(
    pkg: &PackageConfig,
    name: &'a str,
    needs: &HashMap<&'a str, Vec<&'a str>>,
    on_path: &mut HashSet<&'a str>,
    done: &mut HashSet<&'a str>,
    refusals: &mut HashMap<String, PinnedTrustRefusal>,
) -> Option<PinnedTrustRefusal> {
    if done.contains(name) {
        return refusals.get(name).copied();
    }
    if !on_path.insert(name) {
        return Some(PinnedTrustRefusal::Cycle);
    }
    let mut refusal = None;
    for &entry in needs.get(name).into_iter().flatten() {
        let entry_refusal = match trust_entry(pkg, entry) {
            TrustEntry::Followed => {
                target_pinned_trust_refusal(pkg, entry, needs, on_path, done, refusals)
            }
            TrustEntry::Custom => None,
            TrustEntry::Refused(reason) => Some(reason),
        };
        refusal = refusal.or(entry_refusal);
    }
    on_path.remove(name);
    done.insert(name);
    if let Some(reason) = refusal {
        refusals.insert(name.to_string(), reason);
    }
    refusal
}

/// Why a target of `pkg` that needs `target_needs` refuses the pinned trust by the names alone,
/// given the package's [`pinned_trust_refusals`]: the reason of the first entry that names a
/// refusing target of the package or that [`trust_entry`] refuses.
pub(super) fn target_needs_pinned_trust_refusal(
    pkg: &PackageConfig,
    refusals: &HashMap<String, PinnedTrustRefusal>,
    target_needs: &[String],
) -> Option<PinnedTrustRefusal> {
    target_needs.iter().find_map(|n| match trust_entry(pkg, n) {
        TrustEntry::Followed => refusals.get(n.as_str()).copied(),
        TrustEntry::Custom => None,
        TrustEntry::Refused(reason) => Some(reason),
    })
}

/// The target of a [`TraceTargetCandidate`]: its own config is checked as a target its
/// `target_needs` reach is ([`reached_lib_refusal`], [`reached_exe_refusal`]).
#[derive(Clone, Copy)]
pub(super) enum TrustCandidate<'a> {
    Lib(&'a LeanLibConfig),
    Exe(&'a LeanExeConfig),
}

/// What a target passes Lake when Lake compiles one of its modules, apart from its `needs`: its
/// arguments, options and platform setting. An executable's root is compiled as the one module
/// of a library made from the executable's config, which copies these fields.
type TargetBuild<'a> = (&'a [String], &'a [String], &'a LeanOptionsMap, Option<bool>);

fn target_build(target: TrustCandidate<'_>) -> TargetBuild<'_> {
    match target {
        TrustCandidate::Lib(l) => (
            &l.more_lean_args,
            &l.weak_lean_args,
            &l.lean_options,
            l.platform_independent,
        ),
        TrustCandidate::Exe(e) => (
            &e.more_lean_args,
            &e.weak_lean_args,
            &e.lean_options,
            e.platform_independent,
        ),
    }
}

/// Why a target of `pkg` (`candidate`) that needs `target_needs` refuses the pinned trust, given
/// the package's [`pinned_trust_refusals`]: the entries' own refusal first, then, when the
/// entries reach the package's own libraries or executables, a field of the package the reader
/// did not read, then the target's own config (a target the package does not declare refuses),
/// then what Lake builds for the package's own targets the entries reach
/// ([`own_targets_refusal`]). Entries that name only custom targets keep the trust the pin gives
/// their recipes (see [`PinnedTrustRefusal`]), and a target with no entries is read by its own
/// config alone. Only [`pinned_trust_targets_refusal`] calls this, for each target the grant
/// reads.
pub(super) fn target_needs_refusal(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    refusals: &HashMap<String, PinnedTrustRefusal>,
    candidate: Option<TrustCandidate<'_>>,
    target_needs: &[String],
) -> Result<(), PinnedTrustRefusal> {
    if let Some(reason) = target_needs_pinned_trust_refusal(pkg, refusals, target_needs) {
        return Err(reason);
    }
    let targets = followed_own_targets(pkg, target_needs);
    if !targets.is_empty() {
        package_unread_refusal(pkg)?;
    }
    candidate_config_refusal(cfg, pkg, candidate)?;
    own_targets_refusal_memo(cfg, pkg, refusals, &targets)
}

/// Why a package refuses the trust for a target whose `target_needs` reach its own libraries or
/// executables: a package field the reader did not read (`unsupported`), which can change what
/// Lake builds for any target of the package. The link and native fields it read but does not
/// build or link like Lake refuse only a target that links or precompiles
/// ([`reached_lib_refusal`], [`reached_exe_refusal`]).
fn package_unread_refusal(pkg: &PackageConfig) -> Result<(), PinnedTrustRefusal> {
    if pkg.unsupported.is_some() {
        Err(PinnedTrustRefusal::UnreadTargetConfig)
    } else {
        Ok(())
    }
}

/// Why the candidate target's own config refuses the trust, as a target the entries reach would
/// ([`reached_lib_refusal`], [`reached_exe_refusal`]). A candidate the package does not declare
/// (`None`) has no config to read, so it refuses.
fn candidate_config_refusal(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    candidate: Option<TrustCandidate<'_>>,
) -> Result<(), PinnedTrustRefusal> {
    match candidate {
        Some(TrustCandidate::Lib(lib)) => reached_lib_refusal(pkg, lib),
        Some(TrustCandidate::Exe(exe)) => reached_exe_refusal(cfg, pkg, exe),
        None => Err(PinnedTrustRefusal::UnknownTarget),
    }
}

/// The package's own libraries and executables that `target_needs` reach, directly or through
/// the `target_needs` of the targets they name, sorted. Custom targets and every other entry are
/// not followed.
fn followed_own_targets<'a>(pkg: &'a PackageConfig, target_needs: &'a [String]) -> Vec<&'a str> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<&'a str> = target_needs.iter().map(String::as_str).collect();
    while let Some(name) = stack.pop() {
        if matches!(trust_entry(pkg, name), TrustEntry::Followed) && seen.insert(name) {
            let libs = pkg.libs.iter().filter(|l| l.name == name);
            let exes = pkg.exes.iter().filter(|e| e.name == name);
            stack.extend(libs.flat_map(|l| &l.target_needs).map(String::as_str));
            stack.extend(exes.flat_map(|e| &e.target_needs).map(String::as_str));
        }
    }
    seen.into_iter().collect()
}

/// Refusals of [`own_targets_refusal`] (never its `Ok`, whose files the key does not hold), kept
/// for one memo window. The walk reads the project as
/// well as the package (whether the package is the root, which root modules shadow an import,
/// how an import resolves, which packages declare `extern_lib`s), so the key holds the project's
/// root and config digest beside the package's root, config digest and the targets. The map is
/// cleared when it holds [`OWN_TARGETS_MEMO_CAP`] entries, as the source-text memo is.
type OwnTargetsMemo = HashMap<(PathBuf, PathBuf, String), (u64, PinnedTrustRefusal)>;
static OWN_TARGETS_MEMO: OnceLock<Mutex<OwnTargetsMemo>> = OnceLock::new();
const OWN_TARGETS_MEMO_CAP: usize = 256;

fn own_targets_refusal_memo(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    refusals: &HashMap<String, PinnedTrustRefusal>,
    targets: &[&str],
) -> Result<(), PinnedTrustRefusal> {
    if targets.is_empty() {
        return Ok(());
    }
    let window = current_memo_window();
    let key = (
        pkg.pkg_root.clone(),
        cfg.root_pkg.pkg_root.clone(),
        format!(
            "{}\0{}\0{}",
            cfg.canonical_config_digest,
            pkg.config_digest,
            targets.join("\0")
        ),
    );
    let memo = OWN_TARGETS_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = memo.lock() {
        if let Some(&(cached_window, reason)) = guard.get(&key) {
            if cached_window == window {
                return Err(reason);
            }
        }
    }
    let answer = own_targets_refusal(cfg, pkg, refusals, targets);
    // Only a refusal is kept: the key does not hold the files the walk read, so a kept `Ok`
    // could outlive an edit (a root module added that shadows an import) within the window.
    if let (Err(reason), Ok(mut guard)) = (answer, memo.lock()) {
        if guard.len() >= OWN_TARGETS_MEMO_CAP {
            guard.clear();
        }
        guard.insert(key, (window, reason));
    }
    answer
}

/// Whether a target has a field the reader did not read other than its `needs` (which the
/// trust follows itself; `unread_field`, which a config stored before that record existed reads
/// as set), or one it read but does not build or link like Lake (`link_unsupported`,
/// `native_unsupported`): Lake builds or links what such a field names (`extraDepTargets`, link
/// objects, native arguments), and nothing here reads it. The target's `unsupported` slot is not
/// read: it also holds the mark its `needs` leave.
fn has_unread_fields(
    unread_field: Option<&str>,
    link_unsupported: Option<&str>,
    native_unsupported: Option<&str>,
) -> bool {
    unread_field.is_some() || link_unsupported.is_some() || native_unsupported.is_some()
}

/// Whether the package has a link or native field the reader read but does not build or link
/// like Lake (`link_unsupported`, `native_unsupported`); it reaches only a target that links or
/// precompiles.
fn package_links_unread(pkg: &PackageConfig) -> bool {
    pkg.link_unsupported.is_some() || pkg.native_unsupported.is_some()
}

/// Why a library of `pkg` that Lake builds, or builds one module of, refuses the trust by its
/// own config: an unread field, or, when Lake links its shared library or precompiles its
/// modules (not for its static library or its `.olean`s), the package's link and native fields
/// the reader does not mirror and the package's `extern_lib`s, which Lake links into them.
fn reached_lib_refusal(pkg: &PackageConfig, lib: &LeanLibConfig) -> Result<(), PinnedTrustRefusal> {
    let links = pkg.precompile_modules
        || lib.precompile_modules == Some(true)
        || lib
            .default_facets
            .iter()
            .any(|f| matches!(f.as_str(), "shared" | "LeanLib.sharedFacet"));
    if has_unread_fields(
        lib.unread_field.as_deref(),
        lib.link_unsupported.as_deref(),
        lib.native_unsupported.as_deref(),
    ) || (links && package_links_unread(pkg))
    {
        Err(PinnedTrustRefusal::UnreadTargetConfig)
    } else if links && !pkg.extern_libs.is_empty() {
        Err(PinnedTrustRefusal::ExternLibRecipe)
    } else {
        Ok(())
    }
}

/// Why an executable of `pkg` that Lake builds refuses the trust by its own config: an unread
/// field, the package's link and native fields the reader does not mirror (Lake links every
/// executable), or any `extern_lib` of the workspace, which Lake links into every executable (a
/// superset of its package and that package's dependencies).
fn reached_exe_refusal(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    exe: &LeanExeConfig,
) -> Result<(), PinnedTrustRefusal> {
    let workspace_externs = std::iter::once(pkg)
        .chain(&cfg.dep_pkgs)
        .any(|p| !p.extern_libs.is_empty());
    if has_unread_fields(
        exe.unread_field.as_deref(),
        exe.link_unsupported.as_deref(),
        exe.native_unsupported.as_deref(),
    ) || package_links_unread(pkg)
    {
        Err(PinnedTrustRefusal::UnreadTargetConfig)
    } else if workspace_externs {
        Err(PinnedTrustRefusal::ExternLibRecipe)
    } else {
        Ok(())
    }
}

/// The first reason why what Lake builds for `targets` (libraries and executables of `pkg`)
/// reaches outside the pin, as Lake v4.37.0-rc2 builds it: a needed library's modules or an
/// executable's root, and every module they import, each imported module after its own
/// library's `needs` (followed in turn); the `extern_lib`s Lake links into a library or into an
/// executable (for an executable those of every package in the workspace count, a superset of
/// its package and that package's dependencies); and any field of those targets the reader did
/// not read. Imports resolve as Lake resolves them, to the last library that covers the module
/// (an executable's root is not an importable module), the root package first, then the
/// dependencies, which must agree on one package.
fn own_targets_refusal(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    refusals: &HashMap<String, PinnedTrustRefusal>,
    targets: &[&str],
) -> Result<(), PinnedTrustRefusal> {
    use PinnedTrustRefusal::{ImportsOutsidePackage, UnreadModules};
    let is_root = pkg.pkg_root == cfg.root_pkg.pkg_root;
    let (mut pending, mut followed) = (targets.to_vec(), HashSet::new());
    let (mut queue, mut seen) = (Vec::new(), HashSet::new());
    loop {
        while let Some(name) = pending.pop() {
            if !followed.insert(name) {
                continue;
            }
            if let Some(lib) = pkg.libs.iter().find(|l| l.name == name) {
                reached_lib_refusal(pkg, lib)?;
                let modules = expand_lib_configured_modules(pkg, lib).map_err(|_| UnreadModules)?;
                let modules = modules.into_iter().map(|(_, path)| path);
                queue.extend(modules.filter(|path| seen.insert(path.clone())));
            } else if let Some(exe) = pkg.exes.iter().find(|e| e.name == name) {
                reached_exe_refusal(cfg, pkg, exe)?;
                let root =
                    resolve_module_in_package(pkg, is_root, &exe.root).ok_or(UnreadModules)?;
                if seen.insert(root.src_path.clone()) {
                    queue.push(root.src_path);
                }
            }
        }
        let Some(path) = queue.pop() else {
            return Ok(());
        };
        // The source analysis other passes over the module read too (memoized per file stat).
        let analysis = load_source_analysis_cached(&path).map_err(|_| UnreadModules)?;
        let header = &analysis.header;
        if header.header_error.is_some() {
            return Err(UnreadModules);
        }
        for import in &header.imports {
            let own = match resolve_importable_module_in_package(&cfg.root_pkg, true, import) {
                Some(spec) => is_root.then_some(spec),
                None => {
                    let mut deps = cfg
                        .dep_pkgs
                        .iter()
                        .filter_map(|dp| resolve_importable_module_in_package(dp, false, import));
                    match (deps.next(), deps.next()) {
                        (Some(spec), None) => (spec.pkg_root == pkg.pkg_root).then_some(spec),
                        (Some(_), Some(_)) => None,
                        (None, _) => match resolve_import_site(cfg, import) {
                            ImportSite::Toolchain => continue,
                            _ => None,
                        },
                    }
                }
            };
            let spec = own.ok_or(ImportsOutsidePackage)?;
            // Lake builds an imported module after its own library's `needs`, and a library
            // whose modules Lake builds for some other reason may build it first under its own
            // config, so every library that can build it is read (as in `pinned_trust_grant`).
            let resolved = pkg.libs.iter().filter(|l| l.name == spec.target_name);
            let others = pkg
                .libs
                .iter()
                .filter(|l| l.name != spec.target_name && lib_can_build_module(l, import));
            if let Some(&reason) = refusals.get(&spec.target_name) {
                return Err(reason);
            }
            for lib in resolved.chain(others) {
                if let Some(&reason) = refusals.get(&lib.name) {
                    return Err(reason);
                }
                reached_lib_refusal(pkg, lib)?;
                pending.extend(followed_own_targets(pkg, &lib.target_needs));
            }
            if seen.insert(spec.src_path.clone()) {
                queue.push(spec.src_path);
            }
        }
    }
}

pub(super) fn needs_trace_entries_for_names(
    pkg: &PackageConfig,
    needs: &[String],
) -> Vec<serde_json::Value> {
    needs
        .iter()
        .filter_map(|n| pkg.inputs.iter().find(|i| &i.name == n))
        .map(|i| serde_json::json!([pkg.pkg_root.join(&i.path).to_string_lossy(), i.lake_hash]))
        .collect()
}

#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_trace_target_candidates(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    target_name: &str,
    is_exe_target: bool,
    module_name: &str,
    platform_independent: Option<bool>,
    lean_options: &LeanOptionsMap,
    strong_args: &[String],
    target_needs: &[String],
) -> Option<Vec<TraceTargetCandidate>> {
    let Some(pkg) = package_by_root(cfg, pkg_root) else {
        return Some(vec![TraceTargetCandidate {
            target_name: target_name.to_string(),
            platform_independent,
            lean_options: lean_options.clone(),
            strong_args: strong_args.to_vec(),
            needs_entries: Vec::new(),
            target_needs_trust: needs_marker(None, target_needs),
        }]);
    };
    if is_exe_target {
        let exe_opt = pkg
            .exes
            .iter()
            .find(|e| e.name == target_name && e.root == module_name);
        if let Some(exe) = exe_opt {
            for need in &exe.needs {
                if pkg
                    .inputs
                    .iter()
                    .find(|i| &i.name == need)
                    .is_some_and(|i| i.unsupported.is_some())
                {
                    return None;
                }
            }
        }
        let needs_entries = exe_opt
            .map(|e| needs_trace_entries_for_names(pkg, &e.needs))
            .unwrap_or_default();
        return Some(vec![TraceTargetCandidate {
            target_name: target_name.to_string(),
            platform_independent,
            lean_options: lean_options.clone(),
            strong_args: strong_args.to_vec(),
            needs_entries,
            target_needs_trust: needs_marker(exe_opt.map(|e| &e.target_needs[..]), target_needs),
        }]);
    }
    let libs = sound_extra_dep_candidate_libs(pkg, module_name)?;
    if libs.is_empty() {
        let lib = pkg.libs.iter().find(|l| l.name == target_name);
        return Some(vec![TraceTargetCandidate {
            target_name: target_name.to_string(),
            platform_independent,
            lean_options: lean_options.clone(),
            strong_args: strong_args.to_vec(),
            needs_entries: Vec::new(),
            target_needs_trust: needs_marker(lib.map(|l| &l.target_needs[..]), target_needs),
        }]);
    }
    // When the spec's own library (Lake's builder) has `target_needs`, what they make Lake build
    // is in no candidate's hash, so every candidate is left to the pinned grant.
    let builder = pkg.libs.iter().find(|l| l.name == target_name);
    let builder = needs_marker(builder.map(|l| &l.target_needs[..]), target_needs);
    let mut out = Vec::with_capacity(libs.len());
    for lib in libs {
        let (eff_opts, eff_strong, _eff_weak) = compose_effective_args(
            pkg,
            &lib.lean_options,
            &lib.more_lean_args,
            &lib.weak_lean_args,
        );
        out.push(TraceTargetCandidate {
            target_name: lib.name.clone(),
            platform_independent: lib.platform_independent.or(pkg.platform_independent),
            lean_options: eff_opts,
            strong_args: eff_strong,
            needs_entries: needs_trace_entries_for_names(pkg, &lib.needs),
            target_needs_trust: match builder {
                TargetNeedsTrust::HasTargetNeeds => builder,
                TargetNeedsTrust::NoTargetNeeds => needs_marker(Some(&lib.target_needs), &[]),
            },
        });
    }
    Some(out)
}

/// The marker of a candidate whose target's own config has `own` `target_needs` (`None`: the
/// package declares no such target), given the caller's `target_needs`: the target's own config
/// decides, and the caller's argument can only raise the marker, never lower it (a caller that
/// passes `&[]` for a target with needs still gets `HasTargetNeeds`).
fn needs_marker(own: Option<&[String]>, caller: &[String]) -> TargetNeedsTrust {
    if own.is_some_and(|n| !n.is_empty()) || !caller.is_empty() {
        TargetNeedsTrust::HasTargetNeeds
    } else {
        TargetNeedsTrust::NoTargetNeeds
    }
}

pub(super) fn expected_extra_dep_hash_for_candidate(
    pkg_base_ident: &str,
    cand: &TraceTargetCandidate,
) -> Option<u64> {
    let mut extra_dep_entries = vec![serde_json::json!([
        format!("@{}:extraDep", pkg_base_ident),
        format!("{LAKE_NIL_HASH:016x}")
    ])];
    extra_dep_entries.extend(cand.needs_entries.iter().cloned());
    lake_input_hash(&serde_json::Value::Array(extra_dep_entries)).ok()
}

pub(super) fn verify_full_lake_trace_platform_entry(
    cfg: &ProjectConfig,
    tv: &serde_json::Value,
    nested: bool,
    platform_independent: Option<bool>,
) -> Option<usize> {
    let has_plat_entry = platform_independent == Some(false);
    if nested {
        let expected_nested_len = match platform_independent {
            Some(true) => 1usize,
            Some(false) => 3usize,
            None => 2usize,
        };
        if tv
            .pointer("/inputs/0/1")
            .and_then(|v| v.as_array())
            .is_none_or(|a| a.len() != expected_nested_len)
        {
            return None;
        }
    }
    if has_plat_entry {
        let tc_spec = query_toolchain_native_spec(&cfg.lean_bin).ok()?;
        if tc_spec.target.is_empty() {
            return None;
        }
        let expected_plat_h = format!("{:016x}", lake_hash_bytes(tc_spec.target.as_bytes()));
        let plat_pair = tv.pointer(if nested { "/inputs/0/1/2" } else { "/inputs/2" })?;
        if plat_pair.get(0).and_then(|v| v.as_str()) != Some(tc_spec.target.as_str())
            || plat_pair.get(1).and_then(|v| v.as_str()) != Some(expected_plat_h.as_str())
        {
            return None;
        }
    }
    Some(if nested {
        1usize
    } else if has_plat_entry {
        3usize
    } else {
        2usize
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_expected_lake_module_inputs_value(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    pkg_name: &str,
    pkg_base_name: &str,
    target_name: &str,
    is_exe_target: bool,
    module_name: &str,
    is_module: bool,
    platform_independent: Option<bool>,
    lean_options: &LeanOptionsMap,
    strong_args: &[String],
    src_path: &Path,
    src_h: u64,
    import_entries: Vec<serde_json::Value>,
    raw_imp_dynlibs: &[PathBuf],
) -> Option<serde_json::Value> {
    let needs_entries = if let Some(pkg) = package_by_root(cfg, pkg_root) {
        let needs: &[String] = if is_exe_target {
            pkg.exes
                .iter()
                .find(|e| e.name == target_name && e.root == module_name)
                .map_or(&[], |e| e.needs.as_slice())
        } else {
            pkg.libs
                .iter()
                .find(|l| l.name == target_name && lib_can_build_module(l, module_name))
                .map_or(&[], |l| l.needs.as_slice())
        };
        needs_trace_entries_for_names(pkg, needs)
    } else {
        Vec::new()
    };
    build_expected_lake_module_inputs_value_with_needs(
        cfg,
        pkg_name,
        pkg_base_name,
        target_name,
        module_name,
        is_module,
        platform_independent,
        lean_options,
        strong_args,
        src_path,
        src_h,
        import_entries,
        raw_imp_dynlibs,
        needs_entries,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_expected_lake_module_inputs_value_with_needs(
    cfg: &ProjectConfig,
    pkg_name: &str,
    pkg_base_name: &str,
    target_name: &str,
    module_name: &str,
    is_module: bool,
    platform_independent: Option<bool>,
    lean_options: &LeanOptionsMap,
    strong_args: &[String],
    src_path: &Path,
    src_h: u64,
    import_entries: Vec<serde_json::Value>,
    raw_imp_dynlibs: &[PathBuf],
    needs_entries: Vec<serde_json::Value>,
) -> Option<serde_json::Value> {
    if cfg.lean_githash.is_empty() || cfg.lean_githash == "lean-not-installed" {
        return None;
    }
    let options_val = if lean_options.is_empty() {
        serde_json::json!("00000000000006bb")
    } else {
        let mut opt_entries = Vec::with_capacity(lean_options.len());
        for (k, v) in lean_options {
            let flag = format!("-D{}={}", k.to_lean_string(), v.as_cli_flag_value());
            opt_entries.push(serde_json::json!([
                flag,
                format!("{:016x}", lake_hash_text(&flag))
            ]));
        }
        serde_json::Value::Array(opt_entries)
    };
    let lean_args_h = strong_args.iter().fold(LAKE_NIL_HASH, |acc, a| {
        lake_mix_hash(acc, lake_hash_bytes(a.as_bytes()))
    });
    let base_pkg_name = if pkg_base_name.is_empty() {
        pkg_name
    } else {
        pkg_base_name
    };
    let pkg_base_ident = if base_pkg_name.contains('-') {
        format!("«{}»", base_pkg_name)
    } else {
        base_pkg_name.to_string()
    };
    let pkg_id_ident = if pkg_name.contains('-') {
        format!("«{}»", pkg_name)
    } else {
        pkg_name.to_string()
    };
    let ver_short = cfg
        .toolchain
        .rsplit(':')
        .next()
        .unwrap_or(&cfg.toolchain)
        .trim_start_matches('v');
    let lean_cap = format!("Lean {}, commit {}", ver_short, cfg.lean_githash.trim());
    let lean_gh_h = lake_hash_bytes(cfg.lean_githash.trim().as_bytes());
    let is_mod_h = lake_mix_hash(LAKE_NIL_HASH, if is_module { 11 } else { 13 });
    let lean_args_cap = if strong_args.is_empty() {
        "Module.leanArgs: #[]".to_string()
    } else {
        format!("Module.leanArgs: #[{}]", strong_args.join(", "))
    };
    let libs_trace_entry = if platform_independent == Some(true) {
        serde_json::json!([
            "libs",
            [
                ["import dynlibs", "00000000000006bb"],
                ["package external libraries", "00000000000006bb"],
                ["module dynlibs", "00000000000006bb"],
                ["module plugins", "00000000000006bb"]
            ]
        ])
    } else {
        let mut import_dynlib_entries = Vec::with_capacity(raw_imp_dynlibs.len());
        for p in raw_imp_dynlibs {
            let h = verify_and_hash_artifact_bytes(p, false, false).ok()?;
            import_dynlib_entries.push(serde_json::json!([
                p.to_string_lossy(),
                format!("{:016x}", h)
            ]));
        }
        let import_dynlibs_json = if import_dynlib_entries.is_empty() {
            serde_json::Value::String("00000000000006bb".to_string())
        } else {
            serde_json::Value::Array(import_dynlib_entries)
        };
        serde_json::json!([
            "libs",
            [
                ["import dynlibs", import_dynlibs_json],
                ["package external libraries", "00000000000006bb"],
                ["module dynlibs", "00000000000006bb"],
                ["module plugins", "00000000000006bb"]
            ]
        ])
    };
    let inputs_val = if import_entries.is_empty() {
        serde_json::json!("00000000000006bb")
    } else {
        serde_json::Value::Array(import_entries)
    };
    let mut extra_dep_entries = vec![serde_json::json!([
        format!("@{}:extraDep", pkg_base_ident),
        format!("{LAKE_NIL_HASH:016x}")
    ])];
    extra_dep_entries.extend(needs_entries);
    let deps_entry = serde_json::json!([
        "deps",
        [
            [
                format!("{}/{}:extraDep", pkg_base_ident, target_name),
                extra_dep_entries
            ],
            ["imports", inputs_val]
        ]
    ]);
    let nested = lake_trace_uses_nested_mod_deps(&cfg.toolchain);
    let mut input_vec = if nested {
        let mut nested_entries = vec![deps_entry];
        if platform_independent != Some(true) {
            nested_entries.push(libs_trace_entry);
        }
        if platform_independent == Some(false) {
            let tc_spec = query_toolchain_native_spec(&cfg.lean_bin).ok()?;
            if tc_spec.target.is_empty() {
                return None;
            }
            let plat_h = lake_hash_bytes(tc_spec.target.as_bytes());
            nested_entries.push(serde_json::json!([
                tc_spec.target,
                format!("{:016x}", plat_h)
            ]));
        }
        vec![serde_json::json!([
            format!("{}:deps", module_name),
            nested_entries
        ])]
    } else {
        let mut top_entries = vec![deps_entry, libs_trace_entry];
        if platform_independent == Some(false) {
            let tc_spec = query_toolchain_native_spec(&cfg.lean_bin).ok()?;
            if tc_spec.target.is_empty() {
                return None;
            }
            let plat_h = lake_hash_bytes(tc_spec.target.as_bytes());
            top_entries.push(serde_json::json!([
                tc_spec.target,
                format!("{:016x}", plat_h)
            ]));
        }
        top_entries
    };
    input_vec.extend([
        serde_json::json!([lean_cap, format!("{:016x}", lean_gh_h)]),
        serde_json::json!([src_path.to_string_lossy(), format!("{:016x}", src_h)]),
        serde_json::json!(["options", options_val]),
        serde_json::json!([
            format!("isModule: {}", is_module),
            format!("{:016x}", is_mod_h)
        ]),
        serde_json::json!([
            format!("Module.name: {}", module_name),
            format!("{:016x}", lake_hash_name(module_name))
        ]),
        serde_json::json!([
            format!("Package.id?: (some {})", pkg_id_ident),
            format!("{:016x}", lake_hash_pkg_id(pkg_name))
        ]),
        serde_json::json!([lean_args_cap, format!("{:016x}", lean_args_h)]),
    ]);
    Some(serde_json::Value::Array(input_vec))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compute_expected_lake_module_dep_hash_for_candidate(
    cfg: &ProjectConfig,
    pkg_name: &str,
    pkg_base_name: &str,
    cand: &TraceTargetCandidate,
    module_name: &str,
    is_module: bool,
    src_path: &Path,
    src_h: u64,
    import_entries: Vec<serde_json::Value>,
    raw_imp_dynlibs: &[PathBuf],
) -> Option<u64> {
    let inputs = build_expected_lake_module_inputs_value_with_needs(
        cfg,
        pkg_name,
        pkg_base_name,
        &cand.target_name,
        module_name,
        is_module,
        cand.platform_independent,
        &cand.lean_options,
        &cand.strong_args,
        src_path,
        src_h,
        import_entries,
        raw_imp_dynlibs,
        cand.needs_entries.clone(),
    )?;
    lake_input_hash(&inputs).ok()
}

#[allow(clippy::type_complexity)]
pub(super) static CLEAN_GIT_PIN_MEMO: OnceLock<Mutex<HashMap<(PathBuf, String), (u64, bool)>>> =
    OnceLock::new();
pub(super) static TRUSTED_SNAPSHOT_GIT_PIN_DIRS: OnceLock<Mutex<HashSet<(PathBuf, String)>>> = OnceLock::new();

pub(crate) fn mark_trusted_snapshot_git_pinned_dir(pkg_root: &Path, expected_rev: &str) {
    if let Ok(canon) = pkg_root.canonicalize() {
        let set = TRUSTED_SNAPSHOT_GIT_PIN_DIRS.get_or_init(|| Mutex::new(HashSet::new()));
        if let Ok(mut g) = set.lock() {
            if g.len() >= 1024 {
                g.clear();
            }
            g.insert((canon, expected_rev.trim().to_ascii_lowercase()));
        }
    }
}

pub(crate) fn clear_clean_git_pin_memo() {
    if let Some(memo) = CLEAN_GIT_PIN_MEMO.get() {
        if let Ok(mut g) = memo.lock() {
            g.clear();
        }
    }
}

pub(crate) fn unmark_trusted_snapshot_root(snapshot_root: &Path) {
    let canon = snapshot_root
        .canonicalize()
        .unwrap_or_else(|_| snapshot_root.to_path_buf());
    if let Some(set) = TRUSTED_SNAPSHOT_GIT_PIN_DIRS.get() {
        if let Ok(mut g) = set.lock() {
            g.retain(|(p, _)| !p.starts_with(&canon));
        }
    }
}

pub(crate) fn manifest_pinned_git_rev_for_pkg<'a>(
    cfg: &'a ProjectConfig,
    pkg_name: &str,
    pkg_base_name: &str,
    pkg_root: &Path,
) -> Option<&'a str> {
    let pkg_canon = canonicalize_dir_cached(pkg_root);
    cfg.manifest_packages
        .iter()
        .find(|mp| {
            mp.pkg_type == "git"
                && mp
                    .rev
                    .as_deref()
                    .map(str::trim)
                    .is_some_and(|r| !r.is_empty() && !r.starts_with('-'))
                && (mp.name == pkg_name
                    || (!pkg_base_name.is_empty() && mp.name == pkg_base_name)
                    || mp.dir == pkg_root
                    || canonicalize_dir_cached(&mp.dir)
                        .zip(pkg_canon.as_ref())
                        .is_some_and(|(a, b)| a == *b))
        })
        .and_then(|mp| mp.rev.as_deref().map(str::trim))
}

pub(crate) fn package_gitlink_touches_lean(rel: &Path, pkg: &PackageConfig) -> bool {
    let norm = |p: &Path| -> PathBuf {
        p.components()
            .filter(|c| !matches!(c, std::path::Component::CurDir))
            .collect()
    };
    let rel = norm(rel);
    let has_lean_custom_target = pkg.precompile_modules
        || pkg.libs.iter().any(|l| {
            !l.target_needs.is_empty()
                || l.precompile_modules == Some(true)
                || l.default_facets
                    .iter()
                    .any(|f| matches!(f.as_str(), "shared" | "LeanLib.sharedFacet"))
        })
        || pkg.exes.iter().any(|e| !e.target_needs.is_empty())
        || pkg
            .custom_targets
            .iter()
            .any(|ct| pkg.default_targets.iter().any(|dt| dt == ct));
    if rel.as_os_str().is_empty()
        || pkg.unsupported.is_some()
        || (!pkg.custom_targets.is_empty() && has_lean_custom_target)
        || rel.extension().is_some_and(|e| e == "lean")
    {
        return true;
    }
    if let Some(name) = rel.file_name().and_then(|n| n.to_str()) {
        if matches!(
            name,
            "lakefile.lean" | "lakefile.toml" | "lake-manifest.json" | "lean-toolchain"
        ) || (rel.parent().is_some_and(|p| p.as_os_str().is_empty())
            && matches!(rel.file_stem().and_then(|s| s.to_str()), Some("lakefile")))
        {
            return true;
        }
    }
    let overlaps = |a: &Path, b: &Path| a.starts_with(b) || b.starts_with(a);
    let base = norm(&pkg.src_dir);
    for path in [&pkg.build_dir, &pkg.packages_dir] {
        let np = norm(path);
        let rel_np = np.strip_prefix(&pkg.pkg_root).unwrap_or(&np);
        if overlaps(&rel, rel_np) {
            return true;
        }
    }
    for inp in &pkg.inputs {
        let np = norm(&inp.path);
        let rel_np = np.strip_prefix(&pkg.pkg_root).unwrap_or(&np);
        if overlaps(&rel, rel_np) {
            return true;
        }
    }
    if pkg.libs.is_empty() && pkg.exes.is_empty() {
        return overlaps(&rel, &base);
    }
    let module_prefix = |root: &Path, module: &str| {
        norm(&root.join(module_first_rel_segment(module)))
    };
    for lib in &pkg.libs {
        let root = match &lib.src_dir {
            Some(dir) => norm(&base.join(dir)),
            None => base.clone(),
        };
        if lib.globs.is_empty() && lib.roots.is_empty() && overlaps(&rel, &root) {
            return true;
        }
        let names = lib
            .roots
            .iter()
            .map(String::as_str)
            .chain(lib.globs.iter().map(|g| match g {
                GlobSpec::One(n) | GlobSpec::Submodules(n) | GlobSpec::AndSubmodules(n) => {
                    n.as_str()
                }
            }));
        for name in names {
            let prefix = module_prefix(&root, name);
            if overlaps(&rel, &prefix) || overlaps(&rel, &prefix.with_extension("lean")) {
                return true;
            }
        }
    }
    for exe in &pkg.exes {
        let root = match &exe.src_dir {
            Some(dir) => norm(&base.join(dir)),
            None => base.clone(),
        };
        let prefix = module_prefix(&root, &exe.root);
        if overlaps(&rel, &prefix) || overlaps(&rel, &prefix.with_extension("lean")) {
            return true;
        }
    }
    false
}

pub(crate) fn is_clean_pinned_git_checkout(
    pkg_root: &Path,
    expected_rev: &str,
    pkg_opt: Option<&PackageConfig>,
) -> bool {
    let expected = expected_rev.trim();
    if expected.is_empty()
        || expected.starts_with('-')
        || !matches!(expected.len(), 40 | 64)
        || !expected.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return false;
    }
    let Some(canon) = canonicalize_dir_cached(pkg_root) else {
        return false;
    };
    if !canon.join(".git").exists() {
        return TRUSTED_SNAPSHOT_GIT_PIN_DIRS
            .get()
            .and_then(|s| s.lock().ok())
            .is_some_and(|g| g.contains(&(canon, expected.to_ascii_lowercase())));
    }
    let cfg_tag = pkg_opt.map(|p| p.config_digest.clone()).unwrap_or_default();
    let window = current_memo_window();
    let key = (
        canon.clone(),
        format!("{}:{cfg_tag}", expected.to_ascii_lowercase()),
    );
    let memo = CLEAN_GIT_PIN_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = memo.lock() {
        if let Some(&(cached_win, ok)) = guard.get(&key) {
            if cached_win == window {
                return ok;
            }
        }
    }
    let computed = (|| -> Option<bool> {
        let mut allowed_gitlinks: Vec<PathBuf> = Vec::new();
        if crate::trusted_tools::reject_gitlinks_readonly(
            &canon,
            &[expected],
            Path::new("."),
            |rel| {
                let touches = pkg_opt.is_none_or(|pkg| package_gitlink_touches_lean(rel, pkg));
                if !touches {
                    allowed_gitlinks.push(rel.to_path_buf());
                }
                touches
            },
        )
        .is_err()
        {
            return Some(false);
        }
        allowed_gitlinks.sort();
        allowed_gitlinks.dedup();
        let mut rev_cmd = crate::trusted_tools::git_readonly_checkout(&canon).ok()?;
        let rev_out = rev_cmd
            .args([
                "--no-optional-locks",
                "-C",
                &canon.to_string_lossy(),
                "rev-parse",
                "HEAD",
            ])
            .output()
            .ok()?;
        if !rev_out.status.success() {
            return Some(false);
        }
        let head_rev = String::from_utf8_lossy(&rev_out.stdout);
        if !head_rev.trim().eq_ignore_ascii_case(expected) {
            return Some(false);
        }
        let mut st_cmd = crate::trusted_tools::git_readonly_checkout(&canon).ok()?;
        let st_out = st_cmd
            .args([
                "--no-optional-locks",
                "-C",
                &canon.to_string_lossy(),
                "status",
                "--porcelain",
                "-z",
                "-uall",
                crate::trusted_tools::NO_SUBMODULES,
            ])
            .output()
            .ok()?;
        if !st_out.status.success() {
            return Some(false);
        }
        let build_dir_rel: Option<PathBuf> = pkg_opt.and_then(|pkg| {
            let mut norm = PathBuf::new();
            for comp in pkg.build_dir.components() {
                match comp {
                    std::path::Component::Normal(c) => norm.push(c),
                    std::path::Component::CurDir => {}
                    _ => return None,
                }
            }
            (!norm.as_os_str().is_empty()).then_some(norm)
        });
        let entries = st_out.stdout.split(|&b| b == 0).filter(|s| !s.is_empty());
        for rec in entries {
            if rec.len() < 4 {
                return Some(false);
            }
            let xy = &rec[..2];
            let Ok(rel_str) = std::str::from_utf8(&rec[3..]) else {
                return Some(false);
            };
            let rel = Path::new(rel_str);
            if xy.contains(&b'R') || xy.contains(&b'C') {
                return Some(false);
            }
            // Untracked non-`.lean` build artifacts inside this package's own Lake build directory
            // (e.g. `.lake/build/lib/lean/...` when a pinned dep has no `.gitignore`) are outputs
            // produced by building the dependency, never dirty source modifications. Tracked or
            // modified files (even inside `.lake/build`) and any `.lean` files still fail closed.
            if xy == b"??"
                && build_dir_rel.as_ref().is_some_and(|bd| rel.starts_with(bd))
                && rel.extension().and_then(|e| e.to_str()) != Some("lean")
            {
                continue;
            }
            if !allowed_gitlinks.iter().any(|gl| gl == rel) {
                return Some(false);
            }
        }
        Some(true)
    })()
    .unwrap_or(false);
    if let Ok(mut guard) = memo.lock() {
        if current_memo_window() == window {
            guard.insert(key, (window, computed));
        }
    }
    computed
}

/// Whether `spec`'s package is a clean checkout at its manifest pin. Private: only
/// [`pinned_trust_grant`] decides on it.
fn spec_in_clean_git_pinned_manifest_package(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    cache: &mut LakeClosureCache,
) -> bool {
    if spec.is_root_pkg {
        return false;
    }
    let spec_canon = canonicalize_dir_cached(&spec.pkg_root)
        .unwrap_or_else(|| spec.pkg_root.clone());
    let Some(expected_rev) =
        manifest_pinned_git_rev_for_pkg(cfg, &spec.pkg_name, &spec.pkg_base_name, &spec.pkg_root)
    else {
        return false;
    };
    let pkg_opt = package_by_root(cfg, &spec.pkg_root);
    *cache
        .clean_git_pin_memo
        .entry(spec_canon.clone())
        .or_insert_with(|| is_clean_pinned_git_checkout(&spec_canon, expected_rev, pkg_opt))
}

/// THE ONE PLACE the pinned-package trust is granted. Every reader that would accept the trace
/// of `spec`'s module for a candidate with `target_needs` ([`TargetNeedsTrust::HasTargetNeeds`])
/// asks this, nothing else reads that marker's `HasTargetNeeds` or the pin decision
/// ([`spec_in_clean_git_pinned_manifest_package`], private to this file), and the refusals are
/// computed nowhere else; the census test `pinned_trust_is_granted_in_one_place` lists every
/// such site. The answer is `true` only when some candidate has `target_needs`, every target Lake
/// could have built the module under passes the trust's checks
/// ([`pinned_trust_targets_refusal`]), and the spec's package is a clean checkout at its manifest
/// pin. Lake builds a module under one library (the last that covers it, by this repository's
/// model), but the library a candidate stands for need not be that one, so no one candidate's
/// config decides alone.
pub(super) fn pinned_trust_grant(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    candidates: &[TraceTargetCandidate],
    cache: &mut LakeClosureCache,
) -> bool {
    candidates
        .iter()
        .any(|c| c.target_needs_trust == TargetNeedsTrust::HasTargetNeeds)
        && spec_in_clean_git_pinned_manifest_package(cfg, spec, cache)
        && pinned_trust_targets_refusal(
            cfg,
            &spec.pkg_root,
            &spec.target_name,
            spec.is_exe_target,
            &spec.module_name,
        )
        .is_ok()
}

/// Why the pinned trust is refused for `module_name` of the package at `pkg_root`, read over
/// every target Lake could build it under: each library of the package that can build it, in
/// declaration order, then each executable whose root it is (Lake builds an executable's root
/// as the one module of a library made from the executable's config, `needs` included, into
/// the same `.olean` an import reads), then the spec's own target (`target_name`: an
/// executable whose root is `module_name` when `is_exe_target`, else a library) when it is not
/// one of those. Each passes
/// [`target_needs_refusal`] for its own `target_needs` (one with none is read by its own config
/// alone), then compiles the module with the spec's own target's arguments, options and
/// platform setting ([`PinnedTrustRefusal::DivergentBuildConfig`]). An undeclared spec target
/// refuses.
pub(super) fn pinned_trust_targets_refusal(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    target_name: &str,
    is_exe_target: bool,
    module_name: &str,
) -> Result<(), PinnedTrustRefusal> {
    let pkg = package_by_root(cfg, pkg_root).ok_or(PinnedTrustRefusal::UnknownPackage)?;
    let own = if is_exe_target {
        pkg.exes
            .iter()
            .find(|e| e.name == target_name && e.root == module_name)
            .map(TrustCandidate::Exe)
    } else {
        pkg.libs
            .iter()
            .find(|l| l.name == target_name)
            .map(TrustCandidate::Lib)
    };
    let own = own.ok_or(PinnedTrustRefusal::UnknownTarget)?;
    // An executable spec's own target is one of the executables read below, and a library spec's
    // is read with the covering libraries when it can build the module.
    let own_read = match own {
        TrustCandidate::Lib(lib) => lib_can_build_module(lib, module_name),
        TrustCandidate::Exe(_) => true,
    };
    let refusals = pinned_trust_refusals(pkg);
    let covering = pkg
        .libs
        .iter()
        .filter(|l| lib_can_build_module(l, module_name))
        .map(TrustCandidate::Lib)
        .chain(
            pkg.exes
                .iter()
                .filter(|e| e.root == module_name)
                .map(TrustCandidate::Exe),
        );
    let targets: Vec<TrustCandidate<'_>> = covering.chain((!own_read).then_some(own)).collect();
    for &target in &targets {
        let target_needs = match target {
            TrustCandidate::Lib(lib) => &lib.target_needs,
            TrustCandidate::Exe(exe) => &exe.target_needs,
        };
        target_needs_refusal(cfg, pkg, &refusals, Some(target), target_needs)?;
    }
    // The grant accepts a trace it cannot hash, and Lake writes the module's one `.olean` under
    // whichever of these targets it built last: so each must compile the module as the spec's own
    // target does (the `needs` are what the trust follows).
    let own_build = target_build(own);
    for &target in &targets {
        if target_build(target) != own_build {
            return Err(PinnedTrustRefusal::DivergentBuildConfig);
        }
    }
    Ok(())
}

pub(super) fn prebuilt_artifact_traces(
    olean_path: &Path,
) -> Option<(LakeModuleExportInfo, bool, serde_json::Value)> {
    let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
    let is_mod = srv_path.is_file();
    let tv = verify_trace_outputs_against_artifacts_with_existing_c_ext(olean_path, is_mod, true)
        .ok()?;
    let (arts_trace, meta_arts_trace, all_arts_trace) =
        compute_module_arts_traces(olean_path, is_mod, false).ok()?;
    Some((
        LakeModuleExportInfo {
            arts_trace,
            meta_arts_trace,
            all_arts_trace,
            trans_trace: 0,
            meta_trans_trace: 0,
            all_trans_trace: 0,
            legacy_trans_trace: 0,
        },
        is_mod,
        tv,
    ))
}

pub(super) fn recorded_trace_imports_hash(tv: &serde_json::Value) -> Option<u64> {
    lake_input_hash(trace_recorded_imports_array(tv)?).ok()
}

pub(super) fn prebuilt_import_specs(olean_path: &Path) -> Option<Vec<ParsedImport>> {
    let (specs, is_mod) = read_olean_binary_imports_cached(olean_path).ok()?;
    let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
    let has_srv = fs::symlink_metadata(&srv_path)
        .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_file());
    if has_srv != is_mod {
        return None;
    }
    Some(specs)
}

pub(crate) fn resolve_source_spec_for_prebuilt_olean(
    cfg: &ProjectConfig,
    olean_path: &Path,
) -> Option<DiscoveredModuleSpec> {
    let canon = if let (Some(parent), Some(fname)) = (olean_path.parent(), olean_path.file_name()) {
        if fs::symlink_metadata(olean_path).is_ok_and(|m| !m.file_type().is_symlink()) {
            canonicalize_dir_cached(parent)
                .map(|cp| cp.join(fname))
                .unwrap_or_else(|| {
                    fs::canonicalize(olean_path).unwrap_or_else(|_| olean_path.to_path_buf())
                })
        } else {
            fs::canonicalize(olean_path).unwrap_or_else(|_| olean_path.to_path_buf())
        }
    } else {
        fs::canonicalize(olean_path).unwrap_or_else(|_| olean_path.to_path_buf())
    };
    for (pkg, is_root) in
        std::iter::once((&cfg.root_pkg, true)).chain(cfg.dep_pkgs.iter().map(|dp| (dp, false)))
    {
        let lib_dir = pkg.build_root().join(&pkg.lean_lib_dir);
        let lib_canon = canonicalize_dir_cached(&lib_dir).unwrap_or(lib_dir);
        if let Ok(rel) = canon.strip_prefix(&lib_canon) {
            if rel.extension().and_then(|e| e.to_str()) == Some("olean") {
                let stem = rel.with_extension("");
                let mod_name = rel_slash_to_module_name(&stem.to_string_lossy());
                if !mod_name.is_empty() {
                    if let Some(spec) = resolve_importable_module_in_package(pkg, is_root, &mod_name) {
                        return Some(spec);
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn module_includes_all_covered_by_lake_inputs(
    pkg: &PackageConfig,
    mod_name: &str,
    src_path: &Path,
    src_raw: &str,
) -> bool {
    if !source_uses_include_str(src_raw) {
        return true;
    }
    let Some(rel_paths) = crate::splitter::extract_include_relative_paths(src_raw) else {
        return false;
    };
    if rel_paths.is_empty() {
        return false;
    }
    let needed: BTreeSet<&str> = pkg
        .libs
        .iter()
        .filter(|lib| lib_can_build_module(lib, mod_name))
        .flat_map(|lib| lib.needs.iter().map(String::as_str))
        .chain(
            pkg.exes
                .iter()
                .filter(|exe| exe.root == mod_name)
                .flat_map(|exe| exe.needs.iter().map(String::as_str)),
        )
        .collect();
    if needed.is_empty() {
        return false;
    }
    let Ok(canon_pkg_root) = fs::canonicalize(&pkg.pkg_root) else {
        return false;
    };
    let Some(src_dir) = src_path.parent() else {
        return false;
    };
    for rel in &rel_paths {
        let candidate = src_dir.join(rel);
        let Ok(canon_target) = fs::canonicalize(&candidate) else {
            return false;
        };
        if !canon_target.starts_with(&canon_pkg_root)
            || check_input_file_is_contained_regular_file(&canon_pkg_root, &canon_target).is_err()
        {
            return false;
        }
        let covered = pkg.inputs.iter().any(|inp| {
            if !needed.contains(inp.name.as_str()) || inp.unsupported.is_some() {
                return false;
            }
            let Ok(checked) = checked_input_path(&inp.path) else {
                return false;
            };
            let Ok(canon_inp) = fs::canonicalize(pkg.pkg_root.join(checked)) else {
                return false;
            };
            if inp.is_dir {
                canon_target.starts_with(&canon_inp)
                    && canon_target != canon_inp
                    && inp.matches_extension(canon_target.extension())
            } else {
                canon_target == canon_inp
            }
        });
        if !covered {
            return false;
        }
    }
    true
}

pub(super) fn prebuilt_closure_export_info(
    cfg: &ProjectConfig,
    strict_policy: bool,
    olean_path: &Path,
    cache: &mut LakeClosureCache,
    mod_visiting: &mut HashSet<(PathBuf, String)>,
    pb_visiting: &mut HashSet<PathBuf>,
    pb_closure_opt: Option<&mut Vec<(String, PathBuf)>>,
) -> Option<LakeModuleExportInfo> {
    let canon = fs::canonicalize(olean_path).unwrap_or_else(|_| olean_path.to_path_buf());
    let memo_key = (
        canon.clone(),
        strict_policy,
        cache.allow_stale_manifest_hydration,
    );
    if pb_closure_opt.is_none() {
        if let Some(cached) = cache.pb_exp_memo.get(&memo_key) {
            return *cached;
        }
    }
    if !pb_visiting.insert(canon.clone()) {
        return None;
    }
    let had_cycle_ancestor = !mod_visiting.is_empty() || pb_visiting.len() > 1;
    let mut local_pairs: Vec<(String, PathBuf)> = Vec::new();
    let collect_pairs = pb_closure_opt.is_some();
    let res = (|| -> Option<LakeModuleExportInfo> {
        let mapped_spec_opt = resolve_source_spec_for_prebuilt_olean(cfg, olean_path);
        if let Some(ref mapped_spec) = mapped_spec_opt {
            let mapped_src = fs::read_to_string(&mapped_spec.src_path).ok()?;
            if spec_source_has_disallowed_elab_host_effects(cfg, mapped_spec, &mapped_src) {
                return None;
            }
        }
        let pb_mod = mapped_spec_opt.as_ref().map(|s| s.module_name.clone()).unwrap_or_else(|| {
            std::iter::once(&cfg.root_pkg)
                .chain(cfg.dep_pkgs.iter())
                .find_map(|p| {
                    let lc = pkg_lean_lib_dir(p);
                    canon.strip_prefix(&lc.canonicalize().unwrap_or(lc)).ok().map(|r| {
                        r.with_extension("").to_string_lossy().replace('\\', "/").trim_matches('/').replace('/', ".")
                    })
                })
                .unwrap_or_default()
        });
        verify_imported_package_module_source_hygiene(cfg, &pb_mod, olean_path, &crate::splitter::allowed_axioms()).ok()?;
        let (mut info, is_mod, tv) = prebuilt_artifact_traces(olean_path)?;
        if lake_trace_inputs(&tv).is_none() {
            let mapped_spec = mapped_spec_opt?;
            return lake_closure_export_info_inner(
                cfg,
                &mapped_spec,
                strict_policy,
                cache,
                mod_visiting,
                pb_visiting,
                if collect_pairs {
                    Some(&mut local_pairs)
                } else {
                    None
                },
            );
        }
        let actual_imports_h = recorded_trace_imports_hash(&tv)?;
        if !cfg.lean_githash.is_empty() && cfg.lean_githash != "lean-not-installed" {
            let expected_bgh = cfg.lean_githash.trim();
            let (_, actual_bgh) = read_olean_header_version_and_githash(olean_path)?;
            if !actual_bgh.eq_ignore_ascii_case(expected_bgh) {
                return None;
            }
            let expected_gh = format!("{:016x}", lake_hash_bytes(expected_bgh.as_bytes()));
            let nested = tv
                .pointer("/inputs/0/0")
                .and_then(|v| v.as_str())
                .is_some_and(|s| s.ends_with(":deps"));
            let gh_ptrs: &[&str] = if nested {
                &["/inputs/1/1"]
            } else {
                &["/inputs/2/1", "/inputs/3/1"]
            };
            let gh_ok = gh_ptrs.iter().any(|ptr| {
                tv.pointer(ptr)
                    .and_then(|v| v.as_str())
                    .is_some_and(|s| s == expected_gh)
            });
            if !gh_ok {
                return None;
            }
        } else if cfg.lean_bin.as_os_str().is_empty() || cfg.lean_githash == "lean-not-installed" {
            return None;
        }
        let specs = prebuilt_import_specs(olean_path)?;
        let mut import_entries = Vec::new();
        let mut trans_trace = 1723u64;
        let mut meta_trans_trace = 1723u64;
        let mut all_trans_trace = 1723u64;
        let mut legacy_trans_trace = 1723u64;
        for sub_imp in &specs {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, &sub_imp.module) {
                Some(root_spec) => ImportSite::Module(Box::new(root_spec)),
                None => resolve_import_site(cfg, &sub_imp.module),
            };
            let sub_exp = match site {
                ImportSite::Toolchain => continue,
                ImportSite::Prebuilt(sub_olean) => {
                    if collect_pairs {
                        local_pairs.push((sub_imp.module.clone(), sub_olean.clone()));
                    }
                    prebuilt_closure_export_info(
                        cfg,
                        strict_policy,
                        &sub_olean,
                        cache,
                        mod_visiting,
                        pb_visiting,
                        if collect_pairs {
                            Some(&mut local_pairs)
                        } else {
                            None
                        },
                    )?
                }
                ImportSite::Module(sub_spec) => {
                    if cache.allows_cutoff_parsed_import(
                        &sub_spec.pkg_root,
                        &sub_spec.module_name,
                        is_mod,
                        sub_imp,
                    ) == Some(false)
                    {
                        return None;
                    }
                    if collect_pairs {
                        local_pairs.push((sub_imp.module.clone(), spec_olean_path(&sub_spec)));
                    }
                    lake_closure_export_info_inner(
                        cfg,
                        &sub_spec,
                        strict_policy,
                        cache,
                        mod_visiting,
                        pb_visiting,
                        if collect_pairs {
                            Some(&mut local_pairs)
                        } else {
                            None
                        },
                    )?
                }
                ImportSite::Unresolved => return None,
            };
            for e in lake_import_trace_entries(is_mod, sub_imp, &sub_exp) {
                import_entries.push(e);
            }
            fold_lake_export_traces(
                &mut trans_trace,
                &mut meta_trans_trace,
                &mut all_trans_trace,
                &mut legacy_trans_trace,
                sub_imp,
                &sub_exp,
            );
        }
        let expected_imports_h = if import_entries.is_empty() {
            1723u64
        } else {
            lake_input_hash(&serde_json::Value::Array(import_entries)).ok()?
        };
        if actual_imports_h != expected_imports_h {
            return None;
        }
        info.trans_trace = trans_trace;
        info.meta_trans_trace = meta_trans_trace;
        info.all_trans_trace = all_trans_trace;
        info.legacy_trans_trace = legacy_trans_trace;
        Some(info)
    })();
    pb_visiting.remove(&canon);
    if let Some(info) = res {
        cache.pb_exp_memo.insert(memo_key, Some(info));
        if let Some(out_pairs) = pb_closure_opt {
            out_pairs.extend(local_pairs);
        }
    } else if pb_closure_opt.is_none() && !had_cycle_ancestor {
        cache.pb_exp_memo.insert(memo_key, None);
    }
    res
}

pub(crate) fn prebuilt_olean_export_info(
    cfg: &ProjectConfig,
    strict_policy: bool,
    olean_path: &Path,
    cache: &mut LakeClosureCache,
) -> Option<LakeModuleExportInfo> {
    let mut mod_visiting = HashSet::new();
    let mut pb_visiting = HashSet::new();
    prebuilt_closure_export_info(
        cfg,
        strict_policy,
        olean_path,
        cache,
        &mut mod_visiting,
        &mut pb_visiting,
        None,
    )
}

/// Fail-closed Lake/turbo closure verifier for `spec`, returning its `LakeModuleExportInfo` only
/// when `spec` and every transitive import are proven current against sources, toolchain/options,
/// sidecars, and import export hashes (or turbo manifest pins).
pub(crate) fn lake_closure_export_info(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    strict_policy: bool,
    cache: &mut LakeClosureCache,
    visiting: &mut HashSet<(PathBuf, String)>,
) -> Option<LakeModuleExportInfo> {
    let mut pb_visiting = HashSet::new();
    lake_closure_export_info_inner(
        cfg,
        spec,
        strict_policy,
        cache,
        visiting,
        &mut pb_visiting,
        None,
    )
}

pub(super) fn lake_closure_export_info_inner(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    strict_policy: bool,
    cache: &mut LakeClosureCache,
    visiting: &mut HashSet<(PathBuf, String)>,
    pb_visiting: &mut HashSet<PathBuf>,
    out_closure_opt: Option<&mut Vec<(String, PathBuf)>>,
) -> Option<LakeModuleExportInfo> {
    let visit_key = (spec.pkg_root.clone(), spec.module_name.clone());
    let memo_key = (
        spec.pkg_root.clone(),
        spec.module_name.clone(),
        strict_policy,
        cache.allow_stale_manifest_hydration,
    );
    if out_closure_opt.is_none() {
        if let Some(cached) = cache.exp_memo.get(&memo_key) {
            return *cached;
        }
    }
    if !visiting.insert(visit_key.clone()) {
        return None;
    }
    let had_cycle_ancestor = visiting.len() > 1 || !pb_visiting.is_empty();
    let mut local_pairs: Vec<(String, PathBuf)> = Vec::new();
    let collect_pairs = out_closure_opt.is_some();
    let res = (|| -> Option<LakeModuleExportInfo> {
        let olean_path = spec_olean_path(spec);
        if !cfg.lean_githash.is_empty() && cfg.lean_githash != "lean-not-installed" {
            let (_, actual_bgh) = read_olean_header_version_and_githash(&olean_path)?;
            if !actual_bgh.eq_ignore_ascii_case(cfg.lean_githash.trim()) {
                return None;
            }
        } else if cfg.lean_bin.as_os_str().is_empty() || cfg.lean_githash == "lean-not-installed" {
            return None;
        }
        let analysis = load_source_analysis_cached(&spec.src_path).ok()?;
        let hdr = &analysis.header;
        if hdr.header_error.is_some() {
            return None;
        }
        let is_mod = hdr.is_module;
        let rel_slash = module_name_to_rel_slash(&spec.module_name);
        let expected_lake_inputs = cache.workspace_lake_inputs_digest_cached(cfg).ok()?;
        let rel_src = spec_rel_src(spec);
        let allow_stale_hydration = cache.allow_stale_manifest_hydration && !strict_policy;
        let dep_closure_input_free = !spec.is_root_pkg
            && !cache.module_closure_depends_on_lake_inputs(cfg, spec);
        let allow_dep_input_independent = allow_stale_hydration || dep_closure_input_free;
        let (raw_has_entry, raw_is_some, raw_pkg_matched_entry, mut manifest_entry) = {
            let cached_manifest = load_cached_pkg_manifest(
                &mut cache.manifests,
                cfg,
                spec,
                strict_policy,
                &expected_lake_inputs,
            )?;
            let raw_has = matches!(
                cached_manifest.raw.as_ref(),
                Some(Ok(m)) if m.modules.contains_key(&rel_src)
            );
            let raw_some = cached_manifest.raw.is_some();
            let raw_matched = if allow_dep_input_independent {
                match cached_manifest.raw.as_ref() {
                    Some(Ok(m))
                        if m.pkg_name == spec.pkg_name
                            && m.toolchain == cfg.toolchain
                            && m.lean_githash == cfg.lean_githash
                            && m.pkg_config_digest == spec.pkg_config_digest
                            && (!strict_policy
                                || (m.allowed_axioms == crate::splitter::allowed_axioms()
                                    && m.kernel_policy_digest
                                        == crate::splitter::current_policy_identity())) =>
                    {
                        m.modules.get(&rel_src).cloned()
                    }
                    _ => None,
                }
            } else {
                None
            };
            let validated_entry = cached_manifest
                .validated
                .as_ref()
                .and_then(|m| m.modules.get(&rel_src))
                .cloned();
            (raw_has, raw_some, raw_matched, validated_entry)
        };
        if allow_dep_input_independent && manifest_entry.is_none() {
            if let Some(raw_entry) = raw_pkg_matched_entry {
                if !cache.module_closure_depends_on_lake_inputs(cfg, spec) {
                    manifest_entry = Some(raw_entry);
                }
            }
        }
        let needs_c = spec.precompile_modules || spec.is_exe_target;
        verify_module_lake_sidecars_with_src_hash_impl(
            &olean_path,
            Some(&spec.build_ir_dir),
            &rel_slash,
            Some(analysis.lake_text_hash),
            is_mod,
            needs_c,
            false,
            true,
            !needs_c,
            true,
        )
        .ok()?;
        let (arts_trace, meta_arts_trace, all_arts_trace) =
            compute_module_arts_traces(&olean_path, is_mod, false).ok()?;
        if raw_has_entry && manifest_entry.is_none() && !allow_stale_hydration {
            return None;
        }
        if manifest_entry.is_none()
            && !cache.post_lake_refresh
            && !allow_stale_hydration
            && !expected_lake_inputs.is_empty()
            && ((spec.is_root_pkg && raw_is_some)
                || (!is_git_pinned_manifest_package(cfg, spec)
                    && package_by_root(cfg, &spec.pkg_root).is_some_and(|p| !p.inputs.is_empty())))
        {
            return None;
        }

        let src_b3 = blake3::Hash::from(analysis.blake3).to_hex().to_string();
        let has_valid_turbo_entry = if let Some(ref entry) = manifest_entry {
            let entry_inputs_ok = entry.lake_inputs_digest == expected_lake_inputs
                || (allow_dep_input_independent
                    && !cache.module_closure_depends_on_lake_inputs(cfg, spec));
            if (strict_policy && spec.is_root_pkg && !entry.kernel_audited)
                || !entry_inputs_ok
                || src_b3 != entry.src_blake3
                || !entry_artifacts_current(cfg, &olean_path, entry)
            {
                if allow_stale_hydration {
                    manifest_entry = None;
                    false
                } else {
                    return None;
                }
            } else {
                true
            }
        } else {
            false
        };

        if ((!cache.post_lake_refresh || has_valid_turbo_entry)
            && source_ineligible_for_stamp_reuse_from_analysis(
                cfg,
                &spec.pkg_root,
                &spec.module_name,
                &spec.src_path,
                &analysis,
            ))
            || (!cache.post_lake_refresh
                && spec_source_has_disallowed_elab_host_effects_from_analysis(
                    cfg, spec, &analysis,
                )
                && (strict_policy
                    || !has_valid_turbo_entry
                    || crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root)))
        {
            return None;
        }

        if !has_valid_turbo_entry {
            if strict_policy && spec.is_root_pkg {
                return None;
            }
            if allow_stale_hydration
                && !expected_lake_inputs.is_empty()
                && !is_git_pinned_manifest_package(cfg, spec)
                && package_by_root(cfg, &spec.pkg_root).is_some_and(|p| !p.inputs.is_empty())
                && analysis.uses_include_str
                && input_bearing_libs_for_module(cfg, &spec.module_name).is_empty()
                && input_bearing_exes_for_module(cfg, &spec.module_name).is_empty()
            {
                return None;
            }
            // Native compiler and linker flags reach only the `.c.o` / shared-lib steps, never the
            // `.olean` trace checked below: they disqualify a module only when its native code is used.
            if (needs_c && (spec.native_unsupported.is_some() || spec.link_unsupported.is_some()))
                || (spec.precompile_modules && !spec.extern_lib_digests.is_empty())
            {
                return None;
            }
            if !cache.ignore_mtime_skew {
                let ot = fs::metadata(&olean_path).ok()?.modified().ok()?;
                let st = fs::metadata(&spec.src_path).ok()?.modified().ok()?;
                if ot < st {
                    return None;
                }
                for root in [&spec.pkg_root, &cfg.root_pkg.pkg_root] {
                    for name in [
                        "lakefile.lean",
                        "lakefile.toml",
                        "lake-manifest.json",
                        "lean-toolchain",
                    ] {
                        if let Ok(cm) = fs::metadata(root.join(name)) {
                            if cm.modified().map_or(true, |ct| ot < ct) {
                                return None;
                            }
                        }
                    }
                }
            }
        }

        let mut import_entries = Vec::new();
        let mut trans_trace = 1723u64;
        let mut meta_trans_trace = 1723u64;
        let mut all_trans_trace = 1723u64;
        let mut legacy_trans_trace = 1723u64;
        let hdr_vis_map = header_direct_import_visibilities(&hdr);
        for sub_imp in &hdr.import_specs {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, &sub_imp.module) {
                Some(root_spec) => ImportSite::Module(Box::new(root_spec)),
                None => resolve_import_site(cfg, &sub_imp.module),
            };
            let recorded_pin_spec = manifest_entry
                .as_ref()
                .and_then(|e| entry_import_pin_spec(e, &hdr, &hdr_vis_map, &sub_imp.module));
            match site {
                ImportSite::Toolchain => {
                    if manifest_entry.is_some() && recorded_pin_spec.is_some() {
                        return None;
                    }
                }
                ImportSite::Prebuilt(pb_olean) => {
                    if let Some(pin_spec) = recorded_pin_spec {
                        if !olean_digest_is(cfg, &pb_olean, pin_spec.full_pin) {
                            return None;
                        }
                    } else if manifest_entry.is_some() {
                        return None;
                    }
                    if collect_pairs {
                        local_pairs.push((sub_imp.module.clone(), pb_olean.clone()));
                    }
                    let sub_exp = prebuilt_closure_export_info(
                        cfg,
                        strict_policy,
                        &pb_olean,
                        cache,
                        visiting,
                        pb_visiting,
                        if collect_pairs {
                            Some(&mut local_pairs)
                        } else {
                            None
                        },
                    )?;
                    for e in lake_import_trace_entries(is_mod, sub_imp, &sub_exp) {
                        import_entries.push(e);
                    }
                    fold_lake_export_traces(
                        &mut trans_trace,
                        &mut meta_trans_trace,
                        &mut all_trans_trace,
                        &mut legacy_trans_trace,
                        sub_imp,
                        &sub_exp,
                    );
                }
                ImportSite::Module(sub_spec) => {
                    let sub_olean = spec_olean_path(&sub_spec);
                    if let Some(pin_spec) = recorded_pin_spec {
                        let pin_matches = if let Some(cutoff_ok) = cache.matches_cutoff_pin(
                            &sub_spec.pkg_root,
                            &sub_spec.module_name,
                            &pin_spec,
                        ) {
                            cutoff_ok
                        } else {
                            olean_digest_is(cfg, &sub_olean, pin_spec.full_pin)
                                || fs::read_to_string(&sub_spec.src_path)
                                    .ok()
                                    .map(|s| parse_header_info(&s))
                                    .filter(|sh| sh.header_error.is_none() && sh.is_module)
                                    .is_some_and(|_| match pin_spec.tier_pin {
                                        Some((DepImportVisibility::PublicExport, exp)) => {
                                            !exp.is_empty()
                                                && compute_dep_export_olean_digest_with_policy(
                                                    &sub_olean, true,
                                                )
                                                .is_ok_and(|d| d == exp)
                                        }
                                        Some((DepImportVisibility::MetaExport, meta)) => {
                                            !meta.is_empty()
                                                && compute_dep_meta_olean_digest_with_policy(
                                                    &sub_olean, true,
                                                )
                                                .is_ok_and(|d| d == meta)
                                        }
                                        _ => false,
                                    })
                        };
                        if !pin_matches {
                            return None;
                        }
                    } else if manifest_entry.is_some()
                        || cache.allows_cutoff_parsed_import(
                            &sub_spec.pkg_root,
                            &sub_spec.module_name,
                            is_mod,
                            sub_imp,
                        ) == Some(false)
                    {
                        return None;
                    }
                    if collect_pairs {
                        local_pairs.push((sub_imp.module.clone(), sub_olean));
                    }
                    let sub_exp = lake_closure_export_info_inner(
                        cfg,
                        &sub_spec,
                        strict_policy,
                        cache,
                        visiting,
                        pb_visiting,
                        if collect_pairs {
                            Some(&mut local_pairs)
                        } else {
                            None
                        },
                    )?;
                    for e in lake_import_trace_entries(is_mod, sub_imp, &sub_exp) {
                        import_entries.push(e);
                    }
                    fold_lake_export_traces(
                        &mut trans_trace,
                        &mut meta_trans_trace,
                        &mut all_trans_trace,
                        &mut legacy_trans_trace,
                        sub_imp,
                        &sub_exp,
                    );
                }
                ImportSite::Unresolved => return None,
            }
        }
        if let Some(ref entry) = manifest_entry {
            if !entry
                .import_olean_digests
                .keys()
                .all(|k| hdr.imports.contains(k))
                || !entry
                    .import_export_digests
                    .keys()
                    .all(|k| hdr.imports.contains(k))
                || !entry
                    .import_meta_digests
                    .keys()
                    .all(|k| hdr.imports.contains(k))
            {
                return None;
            }
        } else {
            let tv: serde_json::Value =
                serde_json::from_slice(&fs::read(olean_path.with_extension("trace")).ok()?).ok()?;
            let src_h = analysis.lake_text_hash;
            let candidates = resolve_trace_target_candidates(
                cfg,
                &spec.pkg_root,
                &spec.target_name,
                spec.is_exe_target,
                &spec.module_name,
                spec.platform_independent,
                &spec.lean_options,
                &spec.strong_args,
                &spec.target_needs,
            )?;
            if lake_trace_inputs(&tv).is_none() {
                let actual_dep_h = tv
                    .get("depHash")
                    .and_then(|v| v.as_str())
                    .filter(|s| is_valid_16hex_hash(s))
                    .and_then(|s| u64::from_str_radix(s, 16).ok())?;
                // A candidate with `target_needs` is accepted only by the module's one pinned
                // grant, which reads every candidate (a refused one included) and every library
                // that can build the module; the others are matched by hash, first, so the grant
                // is read only when none matches.
                let mut dep_matched = false;
                for cand in &candidates {
                    if !cand.matchable_by_hash() {
                        continue;
                    }
                    if compute_expected_lake_module_dep_hash_for_candidate(
                        cfg,
                        &spec.pkg_name,
                        &spec.pkg_base_name,
                        cand,
                        &spec.module_name,
                        is_mod,
                        &spec.src_path,
                        src_h,
                        import_entries.clone(),
                        &[],
                    ) == Some(actual_dep_h)
                    {
                        dep_matched = true;
                        break;
                    }
                }
                if !dep_matched && !pinned_trust_grant(cfg, spec, &candidates, cache) {
                    return None;
                }
            } else {
                let expected_gh = format!(
                    "{:016x}",
                    lake_hash_bytes(cfg.lean_githash.trim().as_bytes())
                );
                let expected_src = format!("{:016x}", src_h);
                let expected_is_mod =
                    format!("{:016x}", lake_mix_hash(1723, if is_mod { 11 } else { 13 }));
                let expected_mod_name = format!("{:016x}", lake_hash_name(&spec.module_name));
                let expected_pkg_id = format!("{:016x}", lake_hash_pkg_id(&spec.pkg_name));
                let expected_imports_h = if import_entries.is_empty() {
                    1723u64
                } else {
                    lake_input_hash(&serde_json::Value::Array(import_entries)).ok()?
                };
                let nested = lake_trace_uses_nested_mod_deps(&cfg.toolchain);
                let expected_first_tag = format!("{}:deps", spec.module_name);
                if tv.pointer("/inputs/0/0").and_then(|v| v.as_str())
                    != Some(if nested {
                        expected_first_tag.as_str()
                    } else {
                        "deps"
                    })
                {
                    return None;
                }
                let actual_imports_h = recorded_trace_imports_hash(&tv)?;
                if actual_imports_h != expected_imports_h {
                    return None;
                }
                let actual_extra_dep_h = tv
                    .pointer(if nested {
                        "/inputs/0/1/0/1/0/1"
                    } else {
                        "/inputs/0/1/0/1"
                    })
                    .and_then(|v| lake_input_hash(v).ok())?;
                let empty_libs = (0..4).fold(1723u64, |acc, _| lake_mix_hash(acc, 1723));
                let base_pkg_name = if spec.pkg_base_name.is_empty() {
                    &spec.pkg_name
                } else {
                    &spec.pkg_base_name
                };
                let pkg_base_ident = if base_pkg_name.contains('-') {
                    format!("«{}»", base_pkg_name)
                } else {
                    base_pkg_name.clone()
                };
                let inputs_arr = lake_trace_inputs(&tv).and_then(|v| v.as_array())?;
                // As in the `depHash` arm: the `extraDep` check of a candidate with
                // `target_needs` is the module's one pinned grant, read once, at the first such
                // candidate that reaches the check.
                let mut pinned = None;
                let mut trace_matched = false;
                for cand in &candidates {
                    let Some(base_idx) = verify_full_lake_trace_platform_entry(
                        cfg,
                        &tv,
                        nested,
                        cand.platform_independent,
                    ) else {
                        continue;
                    };
                    let libs_ok = if nested && cand.platform_independent == Some(true) {
                        true
                    } else {
                        tv.pointer(if nested { "/inputs/0/1/1" } else { "/inputs/1" })
                            .filter(|p| p.get(0).and_then(|v| v.as_str()) == Some("libs"))
                            .and_then(|p| p.get(1))
                            .and_then(|v| lake_input_hash(v).ok())
                            == Some(empty_libs)
                    };
                    if !libs_ok {
                        continue;
                    }
                    let extra_dep_ok = if cand.matchable_by_hash() {
                        expected_extra_dep_hash_for_candidate(&pkg_base_ident, cand)
                            == Some(actual_extra_dep_h)
                    } else {
                        *pinned.get_or_insert_with(|| {
                            pinned_trust_grant(cfg, spec, &candidates, cache)
                        })
                    };
                    if !extra_dep_ok
                        || inputs_arr.len() != base_idx + 7
                        || inputs_arr
                            .get(base_idx)
                            .and_then(|v| v.get(1))
                            .and_then(|v| v.as_str())
                            != Some(expected_gh.as_str())
                        || inputs_arr
                            .get(base_idx + 1)
                            .and_then(|v| v.get(1))
                            .and_then(|v| v.as_str())
                            != Some(expected_src.as_str())
                        || !verify_lake_trace_options_and_args_values(
                            &cand.lean_options,
                            &cand.strong_args,
                            &tv,
                            base_idx + 2,
                        )
                        || inputs_arr
                            .get(base_idx + 3)
                            .and_then(|v| v.get(1))
                            .and_then(|v| v.as_str())
                            != Some(expected_is_mod.as_str())
                        || inputs_arr
                            .get(base_idx + 4)
                            .and_then(|v| v.get(1))
                            .and_then(|v| v.as_str())
                            != Some(expected_mod_name.as_str())
                        || inputs_arr
                            .get(base_idx + 5)
                            .and_then(|v| v.get(1))
                            .and_then(|v| v.as_str())
                            != Some(expected_pkg_id.as_str())
                    {
                        continue;
                    }
                    trace_matched = true;
                    break;
                }
                if !trace_matched {
                    return None;
                }
            }
        }
        Some(LakeModuleExportInfo {
            arts_trace,
            meta_arts_trace,
            all_arts_trace,
            trans_trace,
            meta_trans_trace,
            all_trans_trace,
            legacy_trans_trace,
        })
    })();
    visiting.remove(&visit_key);
    if let Some(info) = res {
        cache.exp_memo.insert(memo_key, Some(info));
        if let Some(out_pairs) = out_closure_opt {
            out_pairs.extend(local_pairs);
        }
    } else if out_closure_opt.is_none() && !had_cycle_ancestor {
        cache.exp_memo.insert(memo_key, None);
    }
    res
}

/// Check-time counterpart of `collect_fresh_dep_pkg_closure` for a dependency-package module
/// pinned at `pin` (memoizing verified nodes in `memo`): every visited module's artifacts must
/// match its manifest entry (by stat fingerprint, else by re-hashing), its source must match the
/// entry, and every import of that source must be pinned to the current artifacts (root- and
/// dependency-package modules recursively, root ones kernel-audited under `strict_policy`;
/// prebuilt imports re-digested).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OwnedImportPinSpec {
    pub(crate) full_pin: String,
    pub(crate) tier_pin: Option<(DepImportVisibility, String)>,
}

impl OwnedImportPinSpec {
    pub(crate) fn from_spec(spec: ImportPinSpec<'_>) -> Self {
        Self {
            full_pin: spec.full_pin.to_string(),
            tier_pin: spec.tier_pin.map(|(v, d)| (v, d.to_string())),
        }
    }

    pub(crate) fn as_spec(&self) -> ImportPinSpec<'_> {
        ImportPinSpec {
            full_pin: &self.full_pin,
            tier_pin: self.tier_pin.as_ref().map(|(v, d)| (*v, d.as_str())),
        }
    }
}

pub(crate) fn dep_pkg_import_pins_consistent(
    cfg: &ProjectConfig,
    memo: &DepImportMemo,
    cache: &mut LakeClosureCache,
    spec: DiscoveredModuleSpec,
    pin_spec: ImportPinSpec<'_>,
    strict_policy: bool,
) -> bool {
    let Ok(expected_lake_inputs) = cache.workspace_lake_inputs_digest_cached(cfg) else {
        return false;
    };
    let worktree_opt_out = crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root);
    let mut seen: HashMap<(PathBuf, String), (String, Option<PinnedMemoRecord>)> = HashMap::new();
    // One traversal validates each lake-input closure memo once (as `ensure_project_imports_fresh`
    // does), instead of re-stat'ing a module's whole source closure for every module it reaches.
    let no_src = HashMap::new();
    let mut input_dep_verified: HashSet<(PathBuf, String)> = HashSet::new();
    let mut stack = vec![(spec, OwnedImportPinSpec::from_spec(pin_spec))];
    let use_global_memo = cache.cutoff_pins.is_empty()
        && !cache.post_lake_refresh
        && !cache.allow_stale_manifest_hydration;
    while let Some((cur, req)) = stack.pop() {
        let key = (cur.pkg_root.clone(), cur.module_name.clone());
        let req_spec = req.as_spec();
        if let Some(cutoff_ok) = cache.matches_cutoff_pin(&key.0, &key.1, &req_spec) {
            if !cutoff_ok {
                return false;
            }
            continue;
        }
        let rel_src = spec_rel_src(&cur);
        let closure_input_free = !cache
            .module_closure_depends_on_lake_inputs_with_src_cache_and_verified(
                cfg,
                &cur,
                &no_src,
                &mut input_dep_verified,
            );
        let dep_closure_input_free = !cur.is_root_pkg && closure_input_free;
        let (raw_has_entry, raw_is_some, raw_pkg_matched_entry, validated_entry) = {
            let Some(cached_manifest) = load_cached_pkg_manifest(
                &mut cache.manifests,
                cfg,
                &cur,
                strict_policy,
                &expected_lake_inputs,
            ) else {
                return false;
            };
            let raw_has = matches!(
                cached_manifest.raw.as_ref(),
                Some(Ok(m)) if m.modules.contains_key(&rel_src)
            );
            let raw_some = cached_manifest.raw.is_some();
            let raw_matched = if (!strict_policy && cache.allow_stale_manifest_hydration)
                || dep_closure_input_free
            {
                match (
                    cached_manifest.raw.as_ref(),
                    package_by_root(cfg, &cur.pkg_root),
                ) {
                    (Some(Ok(m)), Some(pkg))
                        if m.pkg_name == pkg.name
                            && m.toolchain == cfg.toolchain
                            && m.lean_githash == cfg.lean_githash
                            && m.pkg_config_digest == pkg.config_digest
                            && (!strict_policy
                                || (m.allowed_axioms == crate::splitter::allowed_axioms()
                                    && m.kernel_policy_digest
                                        == crate::splitter::current_policy_identity())) =>
                    {
                        m.modules.get(&rel_src).cloned()
                    }
                    _ => None,
                }
            } else {
                None
            };
            let val = cached_manifest
                .validated
                .as_ref()
                .and_then(|m| m.modules.get(&rel_src))
                .cloned();
            (raw_has, raw_some, raw_matched, val)
        };
        let entry_opt = match validated_entry {
            Some(e) => Some(e),
            None => match raw_pkg_matched_entry {
                Some(raw_e) if closure_input_free => Some(raw_e),
                _ => None,
            },
        };
        let Some(entry) = entry_opt else {
            let olean_path = spec_olean_path(&cur);
            let pin_matches_lake = olean_digest_is(cfg, &olean_path, &req.full_pin)
                || fs::read_to_string(&cur.src_path)
                    .ok()
                    .map(|s| parse_header_info(&s))
                    .filter(|sh| sh.header_error.is_none() && sh.is_module)
                    .is_some_and(|_| match req.tier_pin.as_ref() {
                        Some((DepImportVisibility::PublicExport, exp)) => {
                            !exp.is_empty()
                                && compute_dep_export_olean_digest_with_policy(&olean_path, true)
                                    .is_ok_and(|d| d == *exp)
                        }
                        Some((DepImportVisibility::MetaExport, meta)) => {
                            !meta.is_empty()
                                && compute_dep_meta_olean_digest_with_policy(&olean_path, true)
                                    .is_ok_and(|d| d == *meta)
                        }
                        _ => false,
                    });
            if (strict_policy && (cur.is_root_pkg || !is_git_pinned_manifest_package(cfg, &cur)))
                || (raw_has_entry && !cache.allow_stale_manifest_hydration)
                || (!cache.post_lake_refresh
                    && !cache.allow_stale_manifest_hydration
                    && !expected_lake_inputs.is_empty()
                    && ((cur.is_root_pkg && raw_is_some)
                        || (!is_git_pinned_manifest_package(cfg, &cur)
                            && package_by_root(cfg, &cur.pkg_root)
                                .is_some_and(|p| !p.inputs.is_empty()))))
                || !pin_matches_lake
            {
                return false;
            }
            let mut visiting = HashSet::new();
            if lake_closure_export_info(cfg, &cur, strict_policy, cache, &mut visiting).is_none() {
                return false;
            }
            if let Ok(actual_full) =
                compute_olean_artifact_set_digest_with_policy(&olean_path, true)
            {
                seen.insert(key, (actual_full, None));
            }
            continue;
        };
        let olean_path = spec_olean_path(&cur);
        let actual_pin = entry.olean_artifact_digest.clone();
        let memo_key = (key.0.clone(), key.1.clone(), actual_pin.clone());
        let cache_pin_key = (
            key.0.clone(),
            key.1.clone(),
            actual_pin.clone(),
            strict_policy,
            cache.allow_stale_manifest_hydration,
        );
        // Fast path BEFORE reading `.lean` or running comment-strip/hygiene/host-effect parsers:
        // verify fresh regular-file stat signatures on both source and `.olean` (C1) and match
        // the requested import pin against the cached `is_module` flag.
        if let Some(&rec) = cache.pinned_memo.get(&cache_pin_key) {
            let now_ns = crate::zygote::wall_clock_ns();
            if olean_stat_sig_trusted_at(&rec.src_stat, now_ns)
                && olean_stat_sig_trusted_at(&rec.olean_stat, now_ns)
                && path_regular_stat_sig_nofollow(&cur.src_path) == Some(rec.src_stat)
                && path_regular_stat_sig_nofollow(&olean_path) == Some(rec.olean_stat)
                && entry_matches_import_pin_spec(&olean_path, &entry, rec.is_module, &req.as_spec())
            {
                continue;
            }
            cache.pinned_memo.remove(&cache_pin_key);
        }
        let Ok(analysis) = load_source_analysis_cached(&cur.src_path) else {
            return false;
        };
        let hdr = &analysis.header;
        if source_ineligible_for_stamp_reuse_from_analysis(
            cfg,
            &cur.pkg_root,
            &cur.module_name,
            &cur.src_path,
            &analysis,
        ) || (!cache.post_lake_refresh
            && (strict_policy || worktree_opt_out)
            && spec_source_has_disallowed_elab_host_effects_from_analysis(cfg, &cur, &analysis))
        {
            return false;
        }
        if hdr.header_error.is_some()
            || !entry_matches_import_pin_spec(&olean_path, &entry, hdr.is_module, &req.as_spec())
        {
            return false;
        }
        if strict_policy
            && use_global_memo
            && memo.0.lock().is_ok_and(|m| m.contains(&memo_key))
        {
            continue;
        }
        if let Some((prev, _)) = seen.get(&key) {
            if *prev != actual_pin {
                return false;
            }
            continue;
        }
        let entry_inputs_ok = entry.lake_inputs_digest == expected_lake_inputs
            || dep_closure_input_free
            || (!strict_policy
                && cache.allow_stale_manifest_hydration
                && closure_input_free);
        let artifacts_ok = (!strict_policy || !cur.is_root_pkg || entry.kernel_audited)
            && entry_inputs_ok
            && entry_artifacts_current(cfg, &olean_path, &entry);
        let src_ok = blake3::Hash::from(analysis.blake3).to_hex().as_str() == entry.src_blake3;
        let cur_needs_c =
            cur.precompile_modules || cur.emit_c_default || cur.is_exe_target || hdr.has_c_export;
        let trace_path = olean_path.with_extension("trace");
        let sidecar_key = (olean_path.clone(), cur_needs_c, false);
        let sidecars_ok = if let Some(&(os, ts, sh)) = cache.verified_sidecars.get(&sidecar_key) {
            if sh == analysis.lake_text_hash
                && path_regular_stat_sig_nofollow(&olean_path) == Some(os)
                && path_regular_stat_sig_nofollow(&trace_path) == Some(ts)
            {
                true
            } else {
                cache.verified_sidecars.remove(&sidecar_key);
                false
            }
        } else {
            false
        } || {
            let ok = verify_module_lake_sidecars_with_src_hash_impl(
                &olean_path,
                Some(&cur.build_ir_dir),
                &module_name_to_rel_slash(&cur.module_name),
                Some(analysis.lake_text_hash),
                hdr.is_module,
                cur_needs_c,
                false,
                true,
                false,
                false,
            )
            .is_ok();
            if ok {
                if let (Some(os), Some(ts)) = (
                    path_regular_stat_sig_nofollow(&olean_path),
                    path_regular_stat_sig_nofollow(&trace_path),
                ) {
                    cache
                        .verified_sidecars
                        .insert(sidecar_key, (os, ts, analysis.lake_text_hash));
                }
            }
            ok
        };
        let pins_ok = sidecars_ok
            && verified_entry_imports_current_for_header(&entry, hdr, |imp, sub_pin| {
                let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, imp) {
                    Some(root_spec) => ImportSite::Module(Box::new(root_spec)),
                    None => cache.resolve_import_site_cached(cfg, imp),
                };
                match (site, sub_pin) {
                    (ImportSite::Toolchain, None) => true,
                    (ImportSite::Prebuilt(o), Some(p)) => {
                        olean_digest_is(cfg, &o, p.full_pin)
                            && prebuilt_olean_export_info(cfg, strict_policy, &o, cache).is_some()
                    }
                    (ImportSite::Module(sub), Some(p)) => {
                        stack.push((*sub, OwnedImportPinSpec::from_spec(p)));
                        true
                    }
                    _ => false,
                }
            });
        if !c_abi::verify_module_cache_key(true, true, src_ok, artifacts_ok && pins_ok, true) {
            return false;
        }
        let rec_opt = match (
            path_regular_stat_sig_nofollow(&cur.src_path),
            path_regular_stat_sig_nofollow(&olean_path),
        ) {
            (Some(ss), Some(os)) => Some(PinnedMemoRecord {
                is_module: hdr.is_module,
                src_stat: ss,
                olean_stat: os,
            }),
            _ => None,
        };
        seen.insert(key, (actual_pin, rec_opt));
    }
    for ((pkg, module), (pin, rec_opt)) in &seen {
        if let Some(rec) = *rec_opt {
            cache.pinned_memo.insert(
                (
                    pkg.clone(),
                    module.clone(),
                    pin.clone(),
                    strict_policy,
                    cache.allow_stale_manifest_hydration,
                ),
                rec,
            );
        }
    }
    if strict_policy && use_global_memo {
        if let Ok(mut m) = memo.0.lock() {
            m.extend(
                seen.into_iter()
                    .map(|((pkg, module), (pin, _))| (pkg, module, pin)),
            );
        }
    }
    true
}

pub(super) fn lean_version_requires_ir_sig(version: &str) -> bool {
    let mut parts = version.trim_start_matches('v').split('.');
    match (
        parts.next().and_then(|s| s.parse::<u32>().ok()),
        parts.next().and_then(|s| s.parse::<u32>().ok()),
    ) {
        (Some(major), Some(minor)) => (major, minor) >= (4, 33),
        _ => true,
    }
}

pub(crate) fn olean_requires_ir_sig(olean_path: &Path) -> bool {
    read_olean_header_version_and_githash(olean_path)
        .is_none_or(|(version, _)| lean_version_requires_ir_sig(&version))
}

pub(super) fn module_ir_sig_hash(olean_path: &Path, require_sidecars: bool) -> Result<Option<u64>> {
    if !olean_requires_ir_sig(olean_path) {
        return Ok(None);
    }
    verify_and_hash_artifact_bytes(
        &olean_path.with_extension("ir.sig"),
        require_sidecars,
        require_sidecars,
    )
    .map(Some)
}

pub(super) fn compute_module_arts_traces(
    olean_path: &Path,
    is_mod: bool,
    require_sidecars: bool,
) -> Result<(u64, u64, u64)> {
    let olean_h = verify_and_hash_artifact_bytes(olean_path, require_sidecars, require_sidecars)?;
    let arts_trace = lake_mix_hash(1723, olean_h);
    if !is_mod {
        return Ok((arts_trace, arts_trace, arts_trace));
    }
    let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
    let priv_path = PathBuf::from(format!("{}.private", olean_path.display()));
    let ir_path = olean_path.with_extension("ir");
    let srv_h = verify_and_hash_artifact_bytes(&srv_path, require_sidecars, require_sidecars)?;
    let priv_h = verify_and_hash_artifact_bytes(&priv_path, require_sidecars, require_sidecars)?;
    let ir_sig_h = module_ir_sig_hash(olean_path, require_sidecars)?;
    let ir_h = verify_and_hash_artifact_bytes(&ir_path, require_sidecars, require_sidecars)?;
    let Some(ir_sig_h) = ir_sig_h else {
        let meta_t = lake_mix_hash(arts_trace, ir_h);
        return Ok((
            arts_trace,
            meta_t,
            lake_mix_hash(lake_mix_hash(meta_t, srv_h), priv_h),
        ));
    };
    let meta_t = lake_mix_hash(lake_mix_hash(lake_mix_hash(1723, olean_h), ir_sig_h), ir_h);
    let all_t = lake_mix_hash(
        lake_mix_hash(
            lake_mix_hash(lake_mix_hash(lake_mix_hash(1723, olean_h), srv_h), priv_h),
            ir_sig_h,
        ),
        ir_h,
    );
    Ok((arts_trace, meta_t, all_t))
}

pub(super) fn verify_trace_outputs_against_artifacts_ext(
    olean_path: &Path,
    is_module: bool,
    c_req: Option<(&Path, bool)>,
    allow_stock_missing_c_outputs: bool,
) -> Result<serde_json::Value> {
    let olean_h = verify_and_hash_artifact_bytes(olean_path, true, true)?;
    let ilean_h = verify_and_hash_artifact_bytes(&olean_path.with_extension("ilean"), true, true)?;
    let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
    let priv_path = PathBuf::from(format!("{}.private", olean_path.display()));
    let ir_path = olean_path.with_extension("ir");
    let mod_comp_hashes = if is_module {
        Some((
            verify_and_hash_artifact_bytes(&srv_path, true, true)?,
            verify_and_hash_artifact_bytes(&priv_path, true, true)?,
            module_ir_sig_hash(olean_path, true)?,
            verify_and_hash_artifact_bytes(&ir_path, true, true)?,
        ))
    } else {
        None
    };
    let c_h_opt = match c_req {
        Some((cp, needs_c)) if cp.exists() || needs_c => {
            Some(verify_and_hash_artifact_bytes(cp, true, true)?)
        }
        _ => None,
    };
    let trace_path = olean_path.with_extension("trace");
    if !trace_path.is_file() {
        anyhow::bail!(
            "Required Lake module trace `{}` is missing",
            trace_path.display()
        );
    }
    let tb = fs::read(&trace_path)?;
    let tv: serde_json::Value = serde_json::from_slice(&tb).map_err(|_| {
        anyhow::anyhow!(
            "Malformed JSON in Lake module trace `{}`",
            trace_path.display()
        )
    })?;
    let expected_o = format!("{:016x}.olean", olean_h);
    let expected_i = format!("{:016x}.ilean", ilean_h);
    let dep_hash_ok = if let Some(inputs_val) = lake_trace_inputs(&tv) {
        let expected_dep_h = format!("{:016x}", lake_input_hash(inputs_val)?);
        tv.get("depHash").and_then(|v| v.as_str()) == Some(expected_dep_h.as_str())
    } else {
        tv.get("depHash")
            .and_then(|v| v.as_str())
            .is_some_and(is_valid_16hex_hash)
    };
    if tv.get("schemaVersion").and_then(|v| v.as_str()) != Some("2025-09-10") || !dep_hash_ok {
        anyhow::bail!(
            "Lake module trace `{}` failed integrity verification against artifacts",
            trace_path.display()
        );
    }
    if let Some(c_h) = c_h_opt {
        let expected_c = format!("{:016x}.c", c_h);
        let nil_c = format!("{LAKE_NIL_HASH:016x}.c");
        let c_out_ok = match tv.pointer("/outputs/c").and_then(|v| v.as_str()) {
            Some(s) => s == expected_c || (allow_stock_missing_c_outputs && s == nil_c),
            None => allow_stock_missing_c_outputs && tv.pointer("/outputs/o/0").is_some(),
        };
        if tv.pointer("/outputs/m").and_then(|v| v.as_bool()) != Some(is_module)
            || tv.pointer("/outputs/o/0").and_then(|v| v.as_str()) != Some(expected_o.as_str())
            || tv.pointer("/outputs/i").and_then(|v| v.as_str()) != Some(expected_i.as_str())
            || !c_out_ok
        {
            anyhow::bail!(
                "Lake module trace `{}` failed integrity verification against artifacts",
                trace_path.display()
            );
        }
        if let Some((srv_h, priv_h, ir_sig_h_opt, ir_h)) = mod_comp_hashes {
            let rs_ok = match (ir_sig_h_opt, tv.pointer("/outputs/rs")) {
                (Some(ir_sig_h), Some(rs_val)) => {
                    rs_val.as_str() == Some(format!("{:016x}.ir.sig", ir_sig_h).as_str())
                }
                (None, None) => true,
                _ => false,
            };
            if tv.pointer("/outputs/o/1").and_then(|v| v.as_str())
                != Some(format!("{:016x}.olean.server", srv_h).as_str())
                || tv.pointer("/outputs/o/2").and_then(|v| v.as_str())
                    != Some(format!("{:016x}.olean.private", priv_h).as_str())
                || !rs_ok
                || tv.pointer("/outputs/r").and_then(|v| v.as_str())
                    != Some(format!("{:016x}.ir", ir_h).as_str())
            {
                anyhow::bail!(
                    "Lake module trace `{}` module companion outputs do not match artifacts",
                    trace_path.display()
                );
            }
        }
    } else if allow_stock_missing_c_outputs && tv.get("outputs") != Some(&serde_json::Value::Null) {
        if tv.pointer("/outputs/m").and_then(|v| v.as_bool()) != Some(is_module)
            || tv.pointer("/outputs/o/0").and_then(|v| v.as_str()) != Some(expected_o.as_str())
            || tv.pointer("/outputs/i").and_then(|v| v.as_str()) != Some(expected_i.as_str())
        {
            anyhow::bail!(
                "Lake module trace `{}` failed integrity verification against artifacts",
                trace_path.display()
            );
        }
        if let Some((srv_h, priv_h, ir_sig_h_opt, ir_h)) = mod_comp_hashes {
            let rs_ok = match (ir_sig_h_opt, tv.pointer("/outputs/rs")) {
                (Some(ir_sig_h), Some(rs_val)) => {
                    rs_val.as_str() == Some(format!("{:016x}.ir.sig", ir_sig_h).as_str())
                }
                (None, None) => true,
                _ => false,
            };
            if tv.pointer("/outputs/o/1").and_then(|v| v.as_str())
                != Some(format!("{:016x}.olean.server", srv_h).as_str())
                || tv.pointer("/outputs/o/2").and_then(|v| v.as_str())
                    != Some(format!("{:016x}.olean.private", priv_h).as_str())
                || !rs_ok
                || tv.pointer("/outputs/r").and_then(|v| v.as_str())
                    != Some(format!("{:016x}.ir", ir_h).as_str())
            {
                anyhow::bail!(
                    "Lake module trace `{}` module companion outputs do not match artifacts",
                    trace_path.display()
                );
            }
        }
        if let Some((cp, _)) = c_req {
            if PathBuf::from(format!("{}.hash", cp.display())).exists() {
                anyhow::bail!(
                    "Stale `.c.hash` present without `.c` artifact alongside `{}`",
                    trace_path.display()
                );
            }
        }
    } else {
        if tv.get("outputs") != Some(&serde_json::Value::Null) {
            anyhow::bail!(
                "Lake module trace `{}` must record `\"outputs\": null` when `.c` is absent",
                trace_path.display()
            );
        }
        if let Some((cp, _)) = c_req {
            if PathBuf::from(format!("{}.hash", cp.display())).exists() {
                anyhow::bail!(
                    "Stale `.c.hash` present without `.c` artifact alongside `{}`",
                    trace_path.display()
                );
            }
        }
    }
    Ok(tv)
}

pub(super) fn verify_trace_outputs_against_artifacts_with_existing_c_ext(
    olean_path: &Path,
    is_module: bool,
    allow_stock_missing_c_outputs: bool,
) -> Result<serde_json::Value> {
    let olean_str = olean_path.to_string_lossy();
    let inferred_c = olean_str
        .rfind("/lib/lean/")
        .or_else(|| olean_str.rfind("\\lib\\lean\\"))
        .and_then(|idx| {
            let prefix = &olean_str[..idx];
            let sep = &olean_str[idx..idx + 1];
            let rest = &olean_str[idx + "/lib/lean/".len()..];
            let rel_no_ext = rest.strip_suffix(".olean")?;
            Some(PathBuf::from(format!("{prefix}{sep}ir{sep}{rel_no_ext}.c")))
        });
    verify_trace_outputs_against_artifacts_ext(
        olean_path,
        is_module,
        inferred_c.as_deref().map(|p| (p, false)),
        allow_stock_missing_c_outputs,
    )
}

pub(crate) fn custom_cc_env_digest_tag() -> String {
    let mut out = String::new();
    for var in ["LEAN_CC", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                let p = Path::new(trimmed);
                let canon = p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
                let meta_tag = fs::metadata(&canon)
                    .map(|m| {
                        let mtime = m
                            .modified()
                            .ok()
                            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                            .map(|d| format!("{}.{}", d.as_secs(), d.subsec_nanos()))
                            .unwrap_or_else(|| "0".to_string());
                        format!("len={}:mtime={}", m.len(), mtime)
                    })
                    .unwrap_or_else(|_| "missing".to_string());
                out.push_str(&format!("{var}={}:{meta_tag};", canon.to_string_lossy()));
            }
        }
    }
    out
}

pub(crate) fn verify_project_native_and_c_sidecars_up_to_date(
    cfg: &ProjectConfig,
    targets: &[String],
) -> bool {
    let Ok(dag) = build_module_dag_with_trust(cfg, targets, false) else {
        return false;
    };
    for node in dag.nodes.values() {
        if node.needs_c {
            if !is_regular_nonempty_file(&node.c_path) {
                return false;
            }
            let Ok(src_raw) = fs::read_to_string(&node.src_path) else {
                return false;
            };
            let rel_slash = module_name_to_rel_slash(&node.module_name);
            let ir_dir = node
                .c_path
                .to_string_lossy()
                .strip_suffix(&format!("{rel_slash}.c"))
                .map(|s| PathBuf::from(s.trim_end_matches('/')));
            if verify_module_lake_sidecars(
                &node.olean_path,
                ir_dir.as_deref(),
                &rel_slash,
                &src_raw,
                node.is_module,
                true,
            )
            .is_err()
            {
                return false;
            }
        }
        if node.needs_co_export {
            let co_p = module_co_export_path(node);
            if verify_native_facet_sidecar(&co_p).is_err() {
                return false;
            }
            let c_mtime = fs::metadata(&node.c_path).and_then(|m| m.modified()).ok();
            let co_mtime = fs::metadata(&co_p).and_then(|m| m.modified()).ok();
            if !matches!((c_mtime, co_mtime), (Some(cm), Some(om)) if om >= cm) {
                return false;
            }
        }
        if node.needs_dynlib || node.precompile_modules {
            let setup_p = module_setup_json_path(node);
            if !is_regular_nonempty_file(&setup_p) {
                return false;
            }
        }
        if node.needs_dynlib {
            let Some(so_p) = module_dynlib_so_path(node) else {
                return false;
            };
            if verify_native_facet_sidecar(&so_p).is_err() {
                return false;
            }
            let rsp_p = PathBuf::from(format!("{}.rsp", so_p.display()));
            if !is_regular_nonempty_file(&rsp_p) {
                return false;
            }
            let co_p = module_co_export_path(node);
            let co_mtime = fs::metadata(&co_p).and_then(|m| m.modified()).ok();
            let so_mtime = fs::metadata(&so_p).and_then(|m| m.modified()).ok();
            if !matches!((co_mtime, so_mtime), (Some(cm), Some(sm)) if sm >= cm) {
                return false;
            }
        }
    }
    for sl in &dag.shared_libs {
        if verify_native_facet_sidecar(&sl.path).is_err() {
            return false;
        }
        let rsp_p = PathBuf::from(format!("{}.rsp", sl.path.display()));
        if !is_regular_nonempty_file(&rsp_p) {
            return false;
        }
        let Some(sl_mtime) = fs::metadata(&sl.path).and_then(|m| m.modified()).ok() else {
            return false;
        };
        for m in &sl.local_modules {
            if let Some(ln) = dag.nodes.get(m) {
                let co_p = module_co_export_path(ln);
                if fs::metadata(&co_p)
                    .and_then(|md| md.modified())
                    .map_or(true, |cm| sl_mtime < cm)
                {
                    return false;
                }
            }
        }
    }
    if !crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root) {
        // An explicit request the resolver refuses (an `unsupported` executable) is not fresh;
        // the build path surfaces the reason.
        let Ok((exe_targets, _)) = resolve_requested_exe_link_targets(cfg, targets) else { return false };
        for exe_t in &exe_targets {
            if !is_regular_nonempty_file(&exe_t.binary_path) {
                return false;
            }
            let Some(bin_mtime) = fs::metadata(&exe_t.binary_path)
                .and_then(|m| m.modified())
                .ok()
            else {
                return false;
            };
            for node in dag.nodes.values() {
                if node.needs_c
                    && fs::metadata(&node.c_path)
                        .and_then(|m| m.modified())
                        .map_or(true, |cm| bin_mtime < cm)
                {
                    return false;
                }
            }
        }
    }
    true
}

pub(crate) fn verify_native_facet_sidecar(path: &Path) -> Result<()> {
    let h = verify_and_hash_artifact_bytes(path, true, true)?;
    let trace_path = PathBuf::from(format!("{}.trace", path.display()));
    if !is_regular_nonempty_file(&trace_path) {
        anyhow::bail!("Missing native facet trace `{}`", trace_path.display());
    }
    let tb = fs::read(&trace_path)?;
    let tv: serde_json::Value = serde_json::from_slice(&tb).with_context(|| {
        format!(
            "Malformed JSON in native facet trace `{}`",
            trace_path.display()
        )
    })?;
    let expected_dep_h = format!("{:016x}", lake_input_hash(&tv["inputs"])?);
    if tv.get("schemaVersion").and_then(|v| v.as_str()) != Some("2025-09-10")
        || tv.get("depHash").and_then(|v| v.as_str()) != Some(expected_dep_h.as_str())
    {
        anyhow::bail!(
            "Native facet trace `{}` failed depHash verification",
            trace_path.display()
        );
    }
    let expected_prefix = format!("{:016x}.", h);
    if !tv
        .get("outputs")
        .and_then(|v| v.as_str())
        .is_some_and(|s| s.starts_with(&expected_prefix))
    {
        anyhow::bail!(
            "Native facet trace `{}` outputs do not match `{}`",
            trace_path.display(),
            path.display()
        );
    }
    Ok(())
}

pub(crate) fn verify_module_lake_sidecars(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_raw: &str,
    is_module: bool,
    needs_c: bool,
) -> Result<()> {
    verify_module_lake_sidecars_inner_opts(
        olean_path, ir_dir_opt, rel_slash, src_raw, is_module, needs_c, false, true,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_module_lake_sidecars_inner_opts(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_raw: &str,
    is_module: bool,
    needs_c: bool,
    require_inputs: bool,
    check_src_hash: bool,
) -> Result<()> {
    verify_module_lake_sidecars_inner_opts_ext(
        olean_path,
        ir_dir_opt,
        rel_slash,
        src_raw,
        is_module,
        needs_c,
        require_inputs,
        check_src_hash,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_module_lake_sidecars_inner_opts_ext(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_raw: &str,
    is_module: bool,
    needs_c: bool,
    require_inputs: bool,
    check_src_hash: bool,
    allow_stock_missing_c_outputs: bool,
) -> Result<()> {
    verify_module_lake_sidecars_impl(
        olean_path,
        ir_dir_opt,
        rel_slash,
        src_raw,
        is_module,
        needs_c,
        require_inputs,
        check_src_hash,
        allow_stock_missing_c_outputs,
        false,
    )
}

/// `verify_module_lake_sidecars_inner_opts_ext` that also accepts a trace restored from Lake's
/// artifact cache (`lake_trace_is_synthetic`). Only for callers that then compare its `depHash`
/// with `compute_expected_lake_module_dep_hash` (or a manifest source pin): the sidecar check
/// alone validates only that hash's format.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_module_lake_sidecars_dep_hash_recomputed_ext(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_raw: &str,
    is_module: bool,
    needs_c: bool,
    require_inputs: bool,
    check_src_hash: bool,
    allow_stock_missing_c_outputs: bool,
) -> Result<()> {
    verify_module_lake_sidecars_impl(
        olean_path,
        ir_dir_opt,
        rel_slash,
        src_raw,
        is_module,
        needs_c,
        require_inputs,
        check_src_hash,
        allow_stock_missing_c_outputs,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_module_lake_sidecars_impl(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_raw: &str,
    is_module: bool,
    needs_c: bool,
    require_inputs: bool,
    check_src_hash: bool,
    allow_stock_missing_c_outputs: bool,
    allow_synthetic: bool,
) -> Result<()> {
    verify_module_lake_sidecars_with_src_hash_impl(
        olean_path,
        ir_dir_opt,
        rel_slash,
        check_src_hash.then(|| lake_hash_text(src_raw)),
        is_module,
        needs_c,
        require_inputs,
        check_src_hash,
        allow_stock_missing_c_outputs,
        allow_synthetic,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_module_lake_sidecars_with_src_hash_impl(
    olean_path: &Path,
    ir_dir_opt: Option<&Path>,
    rel_slash: &str,
    src_lake_hash_opt: Option<u64>,
    is_module: bool,
    needs_c: bool,
    require_inputs: bool,
    check_src_hash: bool,
    allow_stock_missing_c_outputs: bool,
    allow_synthetic: bool,
) -> Result<()> {
    let c_path = ir_dir_opt.map(|d| d.join(format!("{}.c", rel_slash)));
    let tv = verify_trace_outputs_against_artifacts_ext(
        olean_path,
        is_module,
        c_path.as_deref().map(|p| (p, needs_c)),
        allow_stock_missing_c_outputs,
    )?;
    if !allow_synthetic && lake_trace_is_synthetic(&tv) {
        anyhow::bail!(
            "Lake module trace `{}` was restored from Lake's artifact cache and its `depHash` is not recomputed here",
            olean_path.with_extension("trace").display()
        );
    }
    if require_inputs && lake_trace_inputs(&tv).is_none() {
        anyhow::bail!(
            "Lake module trace `{}` lacks full `inputs` array",
            olean_path.with_extension("trace").display()
        );
    }
    if check_src_hash && lake_trace_inputs(&tv).is_some() {
        let expected_src_h = format!("{:016x}", src_lake_hash_opt.unwrap_or(0));
        let src_matched = trace_recorded_src_hash(&tv) == Some(expected_src_h.as_str())
            || tv
                .pointer("/inputs/3/1")
                .and_then(|v| v.as_str())
                .is_some_and(|s| s == expected_src_h)
            || tv
                .pointer("/inputs/4/1")
                .and_then(|v| v.as_str())
                .is_some_and(|s| s == expected_src_h);
        if !src_matched {
            anyhow::bail!(
                "Lake module trace `{}` recorded source hash does not match source",
                olean_path.with_extension("trace").display()
            );
        }
    }
    Ok(())
}
/// Verify whether every module in `dag` already has up-to-date, Lake-trace-coherent artifacts
/// on disk (matching `cfg.lean_githash`, exact source hash, exact strong Lean options/args,
/// exact `needs` Lake input hashes, and exact transitive `LakeModuleExportInfo` import trace
/// hashes). Used by trusted `pr-verify` statement builds on a checkout already populated by
/// `lake build` or `turbo-lean build`; callers still enforce full source hygiene and Zygote
/// in-kernel replay/soundness audit afterward.
pub(crate) fn are_dag_modules_fresh_by_lake_trace(cfg: &ProjectConfig, dag: &ModuleDag) -> bool {
    let empty_proof_only = HashSet::new();
    find_dirty_modules_in_otherwise_fresh_dag(cfg, dag, 0, &empty_proof_only)
        .map(|dirty| dirty.is_empty())
        .unwrap_or(false)
}

/// Returns `Some(dirty_modules)` (in topological wave order) when at most `max_dirty` modules in
/// `dag` need recompilation, and **every** other module in `dag` has intact, Lake-trace-coherent
/// artifacts against the existing `.lake/build` tree.
///
/// Modules in `proof_only_src_hashes` map `mod_name -> expected_base_lake_src_hash_hex`: if a
/// module's on-disk `.trace` matches `expected_base_lake_src_hash_hex` and only theorem proof
/// bodies changed relative to that base source (verified by caller via splitter), the module itself
/// is added to `dirty_mods` so its new `.olean` is compiled into the overlay, while downstream
/// importers whose `.trace` still matches the pre-edit `.lake/build` exports do NOT need to be
/// recompiled (they are still kernel-replayed against the new overlay `.olean`).
pub(crate) fn find_dirty_modules_in_otherwise_fresh_dag(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    max_dirty: usize,
    proof_only_base_trace_src_hashes: &HashSet<(String, String)>,
) -> Option<Vec<String>> {
    find_dirty_modules_in_otherwise_fresh_dag_with_diag(
        cfg,
        dag,
        max_dirty,
        proof_only_base_trace_src_hashes,
    )
    .ok()
}

pub(crate) fn find_dirty_modules_in_otherwise_fresh_dag_with_diag(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    max_dirty: usize,
    proof_only_base_trace_src_hashes: &HashSet<(String, String)>,
) -> std::result::Result<Vec<String>, String> {
    let mut exp_memo: HashMap<(String, bool), LakeModuleExportInfo> = HashMap::new();
    let expected_lean_gh_h = format!("{:016x}", lake_hash_bytes(cfg.lean_githash.as_bytes()));
    let nested = lake_trace_uses_nested_mod_deps(&cfg.toolchain);
    let allow_dirty = max_dirty > 0;
    let mut dirty_mods: Vec<String> = Vec::new();
    let mut cascading_dirty_mods: HashSet<String> = HashSet::new();
    for wave in &dag.waves {
        for mod_name in wave {
            let Some(node) = dag.nodes.get(mod_name) else {
                return Err(format!("missing_dag_node(first_offending_file={mod_name})"));
            };
            let rel_mod = node
                .src_path
                .strip_prefix(&cfg.root_pkg.pkg_root)
                .map(|p| p.to_string_lossy().replace('\\', "/"))
                .unwrap_or_else(|_| mod_name.clone());
            let Ok(src_raw) = fs::read_to_string(&node.src_path) else {
                return Err(format!("unreadable_source(first_offending_file={rel_mod})"));
            };
            if blake3::hash(src_raw.as_bytes()).to_hex().as_str() != node.src_blake3 {
                return Err(format!(
                    "source_hash_changed(first_offending_file={rel_mod})"
                ));
            }
            let src_has_elab_host_effects =
                node_source_has_disallowed_elab_host_effects(cfg, node, &src_raw);
            let header = parse_header_info(&src_raw);
            if header.header_error.is_some() || header.is_module != node.is_module {
                return Err(format!(
                    "header_error_or_module_flip(first_offending_file={rel_mod})"
                ));
            }
            let rel_slash = module_name_to_rel_slash(mod_name);
            let sidecars_ok = verify_module_lake_sidecars_dep_hash_recomputed_ext(
                &node.olean_path,
                node.needs_c.then_some(node.build_ir_dir.as_path()),
                &rel_slash,
                &src_raw,
                node.is_module,
                node.needs_c,
                false,
                false,
                !node.needs_c,
            );
            let mark_dirty = |dirty_mods: &mut Vec<String>,
                              cascading: &mut HashSet<String>,
                              cascades: bool,
                              why: &str|
             -> std::result::Result<(), String> {
                if !allow_dirty || dirty_mods.len() >= max_dirty {
                    let first = dirty_mods
                        .first()
                        .cloned()
                        .unwrap_or_else(|| rel_mod.clone());
                    return Err(format!(
                        "dirty_limit_exceeded(dirty_count>{}, reason={why}, first_offending_file={first})",
                        dirty_mods.len()
                    ));
                }
                if !dirty_mods.iter().any(|m| m == mod_name) {
                    dirty_mods.push(mod_name.clone());
                }
                if cascades {
                    cascading.insert(mod_name.clone());
                }
                Ok(())
            };
            if src_has_elab_host_effects || sidecars_ok.is_err() {
                let why = if src_has_elab_host_effects {
                    "elab_host_effects"
                } else {
                    "missing_or_stale_sidecars"
                };
                mark_dirty(&mut dirty_mods, &mut cascading_dirty_mods, true, why)?;
                continue;
            }
            let Ok(tb) = fs::read(node.olean_path.with_extension("trace")) else {
                mark_dirty(
                    &mut dirty_mods,
                    &mut cascading_dirty_mods,
                    true,
                    "missing_trace",
                )?;
                continue;
            };
            let Ok(tv) = serde_json::from_slice::<serde_json::Value>(&tb) else {
                mark_dirty(
                    &mut dirty_mods,
                    &mut cascading_dirty_mods,
                    true,
                    "invalid_trace_json",
                )?;
                continue;
            };
            let mut import_entries = Vec::new();
            let mut visiting = HashSet::new();
            let mut imp_dirty = false;
            for imp in &header.import_specs {
                if cascading_dirty_mods.contains(&imp.module) {
                    imp_dirty = true;
                    break;
                }
                let is_ws_or_pkg = dag.nodes.contains_key(&imp.module)
                    || node
                        .external_olean_deps
                        .iter()
                        .any(|(m, _)| m == &imp.module)
                    || resolve_importable_module_in_package(&cfg.root_pkg, true, &imp.module).is_some()
                    || cfg
                        .dep_pkgs
                        .iter()
                        .any(|dp| resolve_importable_module_in_package(dp, false, &imp.module).is_some());
                if !is_ws_or_pkg {
                    if is_builtin_toolchain_module(
                        &cfg.toolchain_lib_lean,
                        Some(&cfg.lean_githash),
                        &imp.module,
                    ) {
                        continue;
                    }
                    return Err(format!(
                        "unresolved_import(import={}, first_offending_file={rel_mod})",
                        imp.module
                    ));
                }
                let exp_res = compute_lake_export_info_opts(
                    cfg,
                    dag,
                    node,
                    &imp.module,
                    &mut exp_memo,
                    &mut visiting,
                    allow_dirty,
                );
                let Ok(exp_info) = exp_res else {
                    imp_dirty = true;
                    break;
                };
                import_entries.extend(lake_import_trace_entries(node.is_module, imp, &exp_info));
            }
            if imp_dirty {
                mark_dirty(
                    &mut dirty_mods,
                    &mut cascading_dirty_mods,
                    true,
                    "import_dirty",
                )?;
                continue;
            }
            let src_h = lake_hash_text(&src_raw);
            let Some(candidates) = resolve_trace_target_candidates(
                cfg,
                &node.pkg_root,
                &node.target_name,
                node.is_exe_target,
                &node.module_name,
                node.platform_independent,
                &node.lean_options,
                &node.strong_args,
                &[],
            ) else {
                return Err(format!(
                    "no_trace_target_candidates(first_offending_file={rel_mod})"
                ));
            };
            if lake_trace_inputs(&tv).is_none() {
                let raw_imp_dynlibs = compute_module_raw_import_dynlibs(dag, node);
                let actual_dep_h = tv
                    .get("depHash")
                    .and_then(|v| v.as_str())
                    .filter(|s| is_valid_16hex_hash(s))
                    .and_then(|s| u64::from_str_radix(s, 16).ok());
                let dep_matched = actual_dep_h.is_some_and(|actual| {
                    candidates.iter().any(|cand| {
                        cand.matchable_by_hash()
                            && compute_expected_lake_module_dep_hash_for_candidate(
                                cfg,
                                &node.pkg_name,
                                &node.pkg_base_name,
                                cand,
                                &node.module_name,
                                node.is_module,
                                &node.src_path,
                                src_h,
                                import_entries.clone(),
                                &raw_imp_dynlibs,
                            ) == Some(actual)
                    })
                });
                if !dep_matched {
                    mark_dirty(
                        &mut dirty_mods,
                        &mut cascading_dirty_mods,
                        true,
                        "dep_hash_mismatch",
                    )?;
                }
                continue;
            }
            let expected_src_h = format!("{:016x}", src_h);
            let recorded_src_h = trace_recorded_src_hash(&tv);
            let mut src_is_proof_only_dirty = false;
            if recorded_src_h != Some(expected_src_h.as_str()) {
                let matches_proof_only_base = recorded_src_h.is_some_and(|rec| {
                    proof_only_base_trace_src_hashes.contains(&(mod_name.clone(), rec.to_string()))
                });
                if !matches_proof_only_base {
                    mark_dirty(
                        &mut dirty_mods,
                        &mut cascading_dirty_mods,
                        true,
                        "src_hash_mismatch",
                    )?;
                    continue;
                }
                src_is_proof_only_dirty = true;
            }
            let expected_is_mod_h = format!(
                "{:016x}",
                lake_mix_hash(LAKE_NIL_HASH, if node.is_module { 11 } else { 13 })
            );
            let base_pkg_name = if node.pkg_base_name.is_empty() {
                &node.pkg_name
            } else {
                &node.pkg_base_name
            };
            let pkg_base_ident = if base_pkg_name.contains('-') {
                format!("«{}»", base_pkg_name)
            } else {
                base_pkg_name.clone()
            };
            let actual_extra_ptr = if nested {
                "/inputs/0/1/0/1/0/1"
            } else {
                "/inputs/0/1/0/1"
            };
            let Some(actual_extra_h) = tv
                .pointer(actual_extra_ptr)
                .and_then(|v| lake_input_hash(v).ok())
            else {
                return Err(format!(
                    "missing_trace_extra_hash(first_offending_file={rel_mod})"
                ));
            };
            let cand_matched = candidates.iter().any(|cand| {
                if !cand.matchable_by_hash() {
                    return false;
                }
                let Some(base_idx) = verify_full_lake_trace_platform_entry(
                    cfg,
                    &tv,
                    nested,
                    cand.platform_independent,
                ) else {
                    return false;
                };
                if tv
                    .pointer(&format!("/inputs/{}/1", base_idx))
                    .and_then(|v| v.as_str())
                    != Some(expected_lean_gh_h.as_str())
                {
                    return false;
                }
                if tv
                    .pointer(&format!("/inputs/{}/0", base_idx + 2))
                    .and_then(|v| v.as_str())
                    != Some("options")
                    || tv
                        .pointer(&format!("/inputs/{}/1", base_idx + 2))
                        .is_none_or(|v| !verify_trace_options_value(&cand.lean_options, v))
                {
                    return false;
                }
                if tv
                    .pointer(&format!("/inputs/{}/1", base_idx + 3))
                    .and_then(|v| v.as_str())
                    != Some(expected_is_mod_h.as_str())
                {
                    return false;
                }
                let expected_lean_args_h = format!(
                    "{:016x}",
                    cand.strong_args.iter().fold(LAKE_NIL_HASH, |acc, a| {
                        lake_mix_hash(acc, lake_hash_bytes(a.as_bytes()))
                    })
                );
                if tv
                    .pointer(&format!("/inputs/{}/1", base_idx + 6))
                    .and_then(|v| v.as_str())
                    != Some(expected_lean_args_h.as_str())
                {
                    return false;
                }
                expected_extra_dep_hash_for_candidate(&pkg_base_ident, cand)
                    == Some(actual_extra_h)
            });
            if !cand_matched {
                return Err(format!(
                    "trace_candidate_mismatch(first_offending_file={rel_mod})"
                ));
            }
            let expected_imps_val = if import_entries.is_empty() {
                serde_json::json!("00000000000006bb")
            } else {
                serde_json::Value::Array(import_entries)
            };
            let expected_imps_h = lake_input_hash(&expected_imps_val).ok();
            let actual_imps_h = recorded_trace_imports_hash(&tv);
            if expected_imps_h.is_none() || expected_imps_h != actual_imps_h {
                mark_dirty(
                    &mut dirty_mods,
                    &mut cascading_dirty_mods,
                    true,
                    "imports_trace_mismatch",
                )?;
                continue;
            }
            if src_is_proof_only_dirty {
                mark_dirty(
                    &mut dirty_mods,
                    &mut cascading_dirty_mods,
                    false,
                    "proof_only_dirty",
                )?;
                continue;
            }
        }
    }
    Ok(dirty_mods)
}

pub(super) fn is_clean_git_pinned_pkg(
    cfg: &ProjectConfig,
    is_root_pkg: bool,
    pkg_name: &str,
    pkg_base_name: &str,
    pkg_root: &Path,
) -> bool {
    !is_root_pkg
        && manifest_pinned_git_rev_for_pkg(cfg, pkg_name, pkg_base_name, pkg_root).is_some_and(
            |rev| is_clean_pinned_git_checkout(pkg_root, rev, package_by_root(cfg, pkg_root)),
        )
}

pub(super) fn is_git_pinned_manifest_package(cfg: &ProjectConfig, spec: &DiscoveredModuleSpec) -> bool {
    is_clean_git_pinned_pkg(
        cfg,
        spec.is_root_pkg,
        &spec.pkg_name,
        &spec.pkg_base_name,
        &spec.pkg_root,
    )
}

#[allow(clippy::type_complexity)]
pub(super) struct DepClosureMemo {
    pub(super) expected_lake_inputs: Option<String>,
    pub(super) manifests: HashMap<(PathBuf, bool), CachedPkgManifest>,
    pub(super) lake_closure_cache: LakeClosureCache,
    pub(super) search_dirs: Vec<PathBuf>,
    pub(super) fresh_closure: HashMap<(PathBuf, String, bool), Result<Option<Vec<(String, PathBuf)>>, String>>,
    pub(super) prebuilt_closure:
        HashMap<(PathBuf, String, bool, bool), Result<Option<Vec<(String, PathBuf)>>, String>>,
    pub(super) pb_olean_closure: HashMap<(String, PathBuf), Option<Vec<(String, PathBuf)>>>,
    pub(super) unshadowed_tc: HashMap<String, bool>,
    pub(super) dep_mod_memo: HashMap<String, Vec<DiscoveredModuleSpec>>,
    pub(super) root_mod_memo: HashMap<String, Option<DiscoveredModuleSpec>>,
    pub(super) prebuilt_unit_memo:
        HashMap<(PathBuf, String, bool, bool), Result<Option<(PathBuf, Vec<String>)>, String>>,
    /// `(module, .olean)` closures of dependency-cone modules (see `dep_cone`).
    pub(super) dep_cone_closure: HashMap<String, Option<Vec<(String, PathBuf)>>>,
    /// The search path Lean resolves cone modules along in this build's trust mode.
    pub(super) dep_cone_search_dirs: Option<Vec<PathBuf>>,
}

impl DepClosureMemo {
    pub(super) fn new(cfg: &ProjectConfig) -> Self {
        let (eff_lp, _) = build_lean_search_path(cfg, false);
        Self {
            expected_lake_inputs: workspace_lake_inputs_digest(cfg).ok(),
            manifests: HashMap::new(),
            lake_closure_cache: LakeClosureCache {
                ignore_mtime_skew: true,
                ..Default::default()
            },
            search_dirs: std::env::split_paths(&eff_lp).collect(),
            fresh_closure: HashMap::new(),
            prebuilt_closure: HashMap::new(),
            pb_olean_closure: HashMap::new(),
            unshadowed_tc: HashMap::new(),
            dep_mod_memo: HashMap::new(),
            root_mod_memo: HashMap::new(),
            prebuilt_unit_memo: HashMap::new(),
            dep_cone_closure: HashMap::new(),
            dep_cone_search_dirs: None,
        }
    }

    pub(super) fn resolve_dep_pkg_matches(
        &mut self,
        cfg: &ProjectConfig,
        imp: &str,
    ) -> &[DiscoveredModuleSpec] {
        if !self.dep_mod_memo.contains_key(imp) {
            let matches: Vec<DiscoveredModuleSpec> = cfg
                .dep_pkgs
                .iter()
                .filter_map(|dp| resolve_importable_module_in_package(dp, false, imp))
                .collect();
            self.dep_mod_memo.insert(imp.to_string(), matches);
        }
        self.dep_mod_memo.get(imp).map(Vec::as_slice).unwrap_or(&[])
    }

    pub(super) fn resolve_root_pkg_importable(
        &mut self,
        cfg: &ProjectConfig,
        imp: &str,
    ) -> Option<DiscoveredModuleSpec> {
        if let Some(cached) = self.root_mod_memo.get(imp) {
            return cached.clone();
        }
        let spec = resolve_importable_module_in_package(&cfg.root_pkg, true, imp);
        self.root_mod_memo.insert(imp.to_string(), spec.clone());
        spec
    }

    pub(super) fn is_unshadowed_toolchain(&mut self, cfg: &ProjectConfig, imp: &str) -> bool {
        if let Some(&v) = self.unshadowed_tc.get(imp) {
            return v;
        }
        let v = is_unshadowed_toolchain_olean_import(cfg, &self.search_dirs, imp, false);
        self.unshadowed_tc.insert(imp.to_string(), v);
        v
    }

    pub(super) fn collect_prebuilt_olean_closure(
        &mut self,
        cfg: &ProjectConfig,
        imp: &str,
        pb_path: &Path,
    ) -> Option<Vec<(String, PathBuf)>> {
        let key = (imp.to_string(), pb_path.to_path_buf());
        if let Some(res) = self.pb_olean_closure.get(&key) {
            return res.clone();
        }
        let mut mod_visiting = HashSet::new();
        let mut pb_visiting = HashSet::new();
        let mut pairs = vec![(imp.to_string(), pb_path.to_path_buf())];
        let res = prebuilt_closure_export_info(
            cfg,
            false,
            pb_path,
            &mut self.lake_closure_cache,
            &mut mod_visiting,
            &mut pb_visiting,
            Some(&mut pairs),
        )
        .and_then(|_| {
            let allowed = crate::splitter::allowed_axioms();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            pairs.dedup_by(|a, b| a.0 == b.0);
            pairs
                .iter()
                .all(|(m, p)| verify_imported_package_module_source_hygiene(cfg, m, p, &allowed).is_ok())
                .then_some(pairs)
        });
        self.pb_olean_closure.insert(key, res.clone());
        res
    }
}

pub(super) fn is_dep_olean_fresh(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    src_content: &str,
    is_module: bool,
    imports: &[String],
    olean_path: &Path,
    memo: &mut DepClosureMemo,
) -> Option<std::time::SystemTime> {
    let pkg_root = &spec.pkg_root;
    let src_path = &spec.src_path;
    if !is_regular_nonempty_file(olean_path) {
        return None;
    }
    if !cfg.lean_githash.is_empty() && cfg.lean_githash != "lean-not-installed" {
        let (_, actual_bgh) = read_olean_header_version_and_githash(olean_path)?;
        if !actual_bgh.eq_ignore_ascii_case(cfg.lean_githash.trim()) {
            return None;
        }
    } else if cfg.lean_bin.as_os_str().is_empty() || cfg.lean_githash == "lean-not-installed" {
        return None;
    }
    let om = fs::metadata(olean_path).ok()?;
    if is_module {
        let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
        let priv_path = PathBuf::from(format!("{}.private", olean_path.display()));
        if !is_regular_nonempty_file(&srv_path) || !is_regular_nonempty_file(&priv_path) {
            return None;
        }
    }
    let ot = om.modified().ok()?;
    let opt_out = crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root);
    if opt_out {
        if let Ok(sm) = fs::metadata(src_path) {
            if let Ok(st) = sm.modified() {
                if ot < st {
                    return None;
                }
            }
        }
        for cfg_file in ["lakefile.toml", "lakefile.lean", "lean-toolchain"] {
            if let Ok(cm) = fs::metadata(pkg_root.join(cfg_file)) {
                if let Ok(ct) = cm.modified() {
                    if ot < ct {
                        return None;
                    }
                }
            }
        }
    }
    // Local coherence manifest verification via `.lake/build/.turbo_verified_sources.json`
    // (trusted mode only; untrusted builds never call `collect_fresh_dep_pkg_closure` and never
    // accept pre-existing checkout `.olean` files without host `TurboStore` CAS verification).
    // Fail closed (`None`) when the manifest or audited module entry is absent or stale.
    let expected_lake_inputs = memo.expected_lake_inputs.as_deref()?;
    let dep_closure_input_free = !spec.is_root_pkg
        && !memo
            .lake_closure_cache
            .module_closure_depends_on_lake_inputs(cfg, spec);
    let cached_manifest =
        load_cached_pkg_manifest(&mut memo.manifests, cfg, spec, true, expected_lake_inputs)?;
    let manifest = if let Some(ref m) = cached_manifest.validated {
        m
    } else if dep_closure_input_free {
        match cached_manifest.raw.as_ref() {
            Some(Ok(m))
                if m.pkg_name == spec.pkg_name
                    && m.toolchain == cfg.toolchain
                    && m.lean_githash == cfg.lean_githash
                    && m.pkg_config_digest == spec.pkg_config_digest
                    && m.allowed_axioms == crate::splitter::allowed_axioms()
                    && m.kernel_policy_digest
                        == crate::splitter::current_policy_identity() =>
            {
                m
            }
            _ => return None,
        }
    } else {
        return None;
    };
    let rel_src = src_path
        .strip_prefix(pkg_root)
        .unwrap_or(src_path)
        .to_string_lossy()
        .replace('\\', "/");
    let entry = manifest.modules.get(&rel_src)?;
    // The entry answers for itself, so re-stamping the header above cannot promote an entry
    // recorded against older input bytes unless `spec` is a non-root dependency package whose
    // entire transitive import closure is independent of Lake `input_file` / `input_dir` / `include_str`.
    if entry.lake_inputs_digest != expected_lake_inputs && !dep_closure_input_free {
        return None;
    }
    let actual_src_hash = blake3::hash(src_content.as_bytes()).to_hex().to_string();
    if entry.src_blake3 != actual_src_hash {
        return None;
    }
    let preserve = crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root);
    let actual_olean_digest =
        compute_olean_artifact_set_digest_with_policy(olean_path, preserve).ok()?;
    if entry.olean_artifact_digest != actual_olean_digest {
        return None;
    }
    // Same-package pins compare against `manifest`; other packages' against their on-disk
    // artifacts. `collect_fresh_dep_pkg_closure` verifies every visited module the same way.
    let lake_closure_cache = &mut memo.lake_closure_cache;
    let pins_ok = verified_entry_imports_current(entry, imports, |imp, pin| {
        if resolve_module_in_package(&cfg.root_pkg, true, imp).is_some() {
            return false;
        }
        match (resolve_import_site(cfg, imp), pin) {
            (ImportSite::Toolchain, None) => true,
            (ImportSite::Module(d), Some(pin)) if d.pkg_root == spec.pkg_root => manifest
                .modules
                .get(&spec_rel_src(&d))
                .is_some_and(|e| e.olean_artifact_digest == pin),
            (ImportSite::Module(d), Some(pin)) => {
                compute_olean_artifact_set_digest_with_policy(&spec_olean_path(&d), preserve)
                    .is_ok_and(|dig| dig == pin)
            }
            (ImportSite::Prebuilt(olean), Some(pin)) => {
                compute_olean_artifact_set_digest_with_policy(&olean, preserve)
                    .is_ok_and(|dig| dig == pin)
                    && prebuilt_olean_export_info(cfg, false, &olean, lake_closure_cache).is_some()
            }
            _ => false,
        }
    });
    // Toolchain, configuration, and source were matched above.
    if !c_abi::verify_module_cache_key(true, true, true, pins_ok, true) {
        return None;
    }
    let rel_slash = module_name_to_rel_slash(&spec.module_name);
    let hdr = parse_header_info(src_content);
    if verify_module_lake_sidecars(
        olean_path,
        Some(&spec.build_ir_dir),
        &rel_slash,
        src_content,
        is_module,
        spec.precompile_modules || spec.emit_c_default || spec.is_exe_target || hdr.has_c_export,
    )
    .is_err()
    {
        return None;
    }
    Some(ot)
}

/// Inspect a dependency package module and its transitive imports across `dep_pkgs` in trusted mode.
/// Returns `Ok(Some(transitive_olean_pairs))` only if every module in the dependency closure
/// has a fresh `.olean` verified against the local coherence manifest `.turbo_verified_sources.json`
/// and `olean_mtime(parent) >= olean_mtime(child)` holds along every import edge.
/// Returns `Ok(None)` if any module in the closure is missing or unverified.
/// Returns `Err` if a module import resolves ambiguously across multiple dependency packages.
pub(super) fn collect_fresh_dep_pkg_closure(
    cfg: &ProjectConfig,
    initial_spec: &DiscoveredModuleSpec,
    importer_needs_import_dynlibs: bool,
    importer_needs_c: bool,
    memo: &mut DepClosureMemo,
) -> Result<Option<Vec<(String, PathBuf)>>> {
    if initial_spec.precompile_modules || importer_needs_import_dynlibs {
        return Ok(None);
    }
    let memo_key = (
        initial_spec.pkg_root.clone(),
        initial_spec.module_name.clone(),
        importer_needs_c,
    );
    if let Some(cached) = memo.fresh_closure.get(&memo_key) {
        return match cached {
            Ok(v) => Ok(v.clone()),
            Err(msg) => anyhow::bail!("{msg}"),
        };
    }
    let res: Result<Option<Vec<(String, PathBuf)>>> = (|| {
        let mut visited: HashSet<(PathBuf, String)> = HashSet::new();
        let mut queue: VecDeque<(DiscoveredModuleSpec, Option<std::time::SystemTime>)> =
            VecDeque::new();
        let mut olean_pairs = Vec::new();
        visited.insert((
            initial_spec.pkg_root.clone(),
            initial_spec.module_name.clone(),
        ));
        queue.push_back((initial_spec.clone(), None));
        while let Some((cur, parent_olean_mtime)) = queue.pop_front() {
            let Ok(src) = fs::read_to_string(&cur.src_path) else {
                return Ok(None);
            };
            if !cur.is_root_pkg && is_git_pinned_manifest_package(cfg, &cur) {
                splitter::reject_git_pinned_dep_checking_weakening(&src).with_context(|| {
                    format!("Module {} ({})", cur.module_name, cur.src_path.display())
                })?;
            } else {
                splitter::reject_checking_weakening_for_module(&cur.module_name, &src).with_context(
                    || format!("Module {} ({})", cur.module_name, cur.src_path.display()),
                )?;
            }
            if spec_source_has_disallowed_elab_host_effects(cfg, &cur, &src) {
                return Ok(None);
            }
            let hdr = parse_header_info(&src);
            if hdr.header_error.is_some() {
                return Ok(None);
            }
            let rel_slash = module_name_to_rel_slash(&cur.module_name);
            let olean_path = cur.build_lib_lean_dir.join(format!("{}.olean", rel_slash));
            let Some(cur_olean_mtime) = is_dep_olean_fresh(
                cfg,
                &cur,
                &src,
                hdr.is_module,
                &hdr.imports,
                &olean_path,
                memo,
            ) else {
                return Ok(None);
            };
            if importer_needs_c
                && verify_module_lake_sidecars(
                    &olean_path,
                    Some(&cur.build_ir_dir),
                    &rel_slash,
                    &src,
                    hdr.is_module,
                    true,
                )
                .is_err()
            {
                return Ok(None);
            }
            // Verify parent `.olean` is at least as new as child `.olean` when opt-out requires raw mtime parity;
            // otherwise `is_dep_olean_fresh` already cryptographically verified `import_olean_digests` pins across every edge.
            if crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root) {
                if let Some(parent_mt) = parent_olean_mtime {
                    if parent_mt < cur_olean_mtime {
                        return Ok(None);
                    }
                }
            }
            if cur.pkg_root != initial_spec.pkg_root || cur.module_name != initial_spec.module_name
            {
                let sub_key = (
                    cur.pkg_root.clone(),
                    cur.module_name.clone(),
                    importer_needs_c,
                );
                if let Some(sub_cached) = memo.fresh_closure.get(&sub_key) {
                    match sub_cached {
                        Ok(Some(sub_pairs)) => {
                            olean_pairs.extend(sub_pairs.iter().cloned());
                            continue;
                        }
                        Ok(None) => return Ok(None),
                        Err(msg) => anyhow::bail!("{msg}"),
                    }
                }
            }
            olean_pairs.push((cur.module_name.clone(), olean_path));
            for imp in hdr.imports {
                let matches = memo.resolve_dep_pkg_matches(cfg, &imp);
                if matches.len() > 1 {
                    let pkg_names: Vec<String> =
                        matches.iter().map(|m| m.pkg_name.clone()).collect();
                    anyhow::bail!(
                        "Ambiguous module import `{}` (imported by `{}`) resolved in multiple dependency packages: {:?}",
                        imp,
                        cur.module_name,
                        pkg_names
                    );
                }
                if let Some(sub_spec) = matches.first().cloned() {
                    if sub_spec.precompile_modules
                        || earlier_pkg_lib_shadows(cfg, Some(&sub_spec.build_lib_lean_dir), &imp)
                            .is_some()
                    {
                        return Ok(None);
                    }
                    let key = (sub_spec.pkg_root.clone(), sub_spec.module_name.clone());
                    if visited.insert(key) {
                        queue.push_back((sub_spec, Some(cur_olean_mtime)));
                    }
                    continue;
                }
                if memo.resolve_root_pkg_importable(cfg, &imp).is_some() {
                    return Ok(None);
                }
                match resolve_import_site(cfg, &imp) {
                    ImportSite::Toolchain if memo.is_unshadowed_toolchain(cfg, &imp) => {
                        continue;
                    }
                    ImportSite::Prebuilt(pb_path) => {
                        if let Some(pb_closure) =
                            memo.collect_prebuilt_olean_closure(cfg, &imp, &pb_path)
                        {
                            olean_pairs.extend(pb_closure);
                            continue;
                        }
                    }
                    _ => {}
                }
                // Unresolved or shadowed import inside dependency closure: force native DAG traversal so
                // root-package/LEAN_PATH imports or missing-module errors are handled deterministically.
                return Ok(None);
            }
        }
        olean_pairs.sort_by(|a, b| a.0.cmp(&b.0));
        olean_pairs.dedup_by(|a, b| a.0 == b.0);
        Ok(Some(olean_pairs))
    })();
    memo.fresh_closure.insert(
        memo_key,
        match &res {
            Ok(v) => Ok(v.clone()),
            Err(e) => Err(format!("{e:#}")),
        },
    );
    res
}

pub(super) fn update_lp(h: &mut blake3::Hasher, tag: &[u8], data: &[u8]) {
    h.update(&(tag.len() as u64).to_le_bytes());
    h.update(tag);
    h.update(&(data.len() as u64).to_le_bytes());
    h.update(data);
}

pub(super) fn infer_pkg_root_from_artifact_path(artifact_path: &Path) -> Option<PathBuf> {
    let mut cur = artifact_path.parent();
    while let Some(dir) = cur {
        if dir.file_name().and_then(|s| s.to_str()) == Some("build") {
            if let Some(lake_dir) = dir.parent() {
                if lake_dir.file_name().and_then(|s| s.to_str()) == Some(".lake") {
                    return lake_dir.parent().map(|p| p.to_path_buf());
                }
            }
        }
        cur = dir.parent();
    }
    None
}

/// Compute combined BLAKE3 artifact digest for an `.olean` and any companion `.olean.server`,
/// `.olean.private`, `.ilean`, `.ir`, and `.ir.sig`, encoding explicit presence/absence markers,
/// acquiring the shared package publication flock (`LOCK_SH`) so readers never observe a mid-commit
/// state, and propagating I/O errors if an existing companion file cannot be read.
pub fn compute_olean_artifact_set_digest(olean_path: &Path) -> Result<String> {
    compute_olean_artifact_set_digest_with_policy(olean_path, false)
}

pub(crate) fn compute_olean_artifact_set_digest_preserve_lake(olean_path: &Path) -> Result<String> {
    compute_olean_artifact_set_digest_with_policy(olean_path, true)
}

pub(crate) fn compute_olean_artifact_set_digest_with_policy(
    olean_path: &Path,
    preserve_caller: bool,
) -> Result<String> {
    let window = current_memo_window();
    let art_paths = olean_artifact_paths(olean_path);
    let cur_stats = [
        path_regular_stat_sig_nofollow(&art_paths[0].1),
        path_regular_stat_sig_nofollow(&art_paths[1].1),
        path_regular_stat_sig_nofollow(&art_paths[2].1),
        path_regular_stat_sig_nofollow(&art_paths[3].1),
        path_regular_stat_sig_nofollow(&art_paths[4].1),
        path_regular_stat_sig_nofollow(&art_paths[5].1),
    ];
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(olean_path);
    let memo = OLEAN_ARTIFACT_SET_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if olean_stat_bundle6_trusted_for_reuse(&cur_stats) {
        if let Ok(g) = memo.lock() {
            if let Some((w, cached_stats, hit)) = g.get(olean_path) {
                if *w == window && *cached_stats == cur_stats {
                    return Ok(hit.clone());
                }
            }
        }
        // Compose from in-process `PER_FILE_ARTIFACT_HASH_MEMO` before touching `olean_artset_v1`
        // shm (eliminates redundant shm dir/file opens & statx when per-file hashes are already warm).
        let mut in_proc_hashes: Vec<Option<[u8; 32]>> = Vec::with_capacity(6);
        let mut all_in_proc = cur_stats[0].is_some();
        if all_in_proc {
            for (idx, (_, p)) in art_paths.iter().enumerate() {
                match cur_stats[idx] {
                    None => in_proc_hashes.push(None),
                    Some(st) => {
                        if let Some(fh) = lookup_cached_artifact_file_hash(p, st, false, false) {
                            in_proc_hashes.push(Some(fh.blake3));
                        } else {
                            all_in_proc = false;
                            break;
                        }
                    }
                }
            }
        }
        if all_in_proc {
            let hit = compose_tagged_artifact_digest(
                b"olean-art-v2\n",
                &art_paths,
                &in_proc_hashes,
                &[0, 1, 2, 3, 4, 5],
            );
            let now_ns = crate::zygote::wall_clock_ns();
            if allow_shm && olean_stat_bundle6_trusted_to_store(&cur_stats, now_ns) {
                let shm_file = shm_olean_artifact_set_cache_file_name(olean_path);
                let shm_path = crate::shm_cache::staging_shm_dir()
                    .join(SHM_OLEAN_ARTSET_NAMESPACE)
                    .join(&shm_file);
                if fs::symlink_metadata(&shm_path).is_err() {
                    write_shm_olean_artifact_set_digest(olean_path, &cur_stats, &hit);
                }
            }
            if let Ok(mut g) = memo.lock() {
                if current_memo_window() == window {
                    if g.len() >= 65_536 {
                        g.clear();
                    }
                    g.insert(olean_path.to_path_buf(), (window, cur_stats, hit.clone()));
                }
            }
            return Ok(hit);
        }
        if allow_shm {
            if let Some(hit) = read_shm_olean_artifact_set_digest(olean_path, &cur_stats) {
                if let Ok(mut g) = memo.lock() {
                    if current_memo_window() == window {
                        if g.len() >= 65_536 {
                            g.clear();
                        }
                        g.insert(olean_path.to_path_buf(), (window, cur_stats, hit.clone()));
                    }
                }
                return Ok(hit);
            }
        }
    }
    let read_started_ns = crate::zygote::wall_clock_ns();
    let specs: Vec<(&'static str, PathBuf, bool)> = art_paths
        .iter()
        .map(|(tag, p)| (*tag, p.clone(), *tag == "olean"))
        .collect();
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        false,
        false,
        preserve_caller,
        None,
        true,
        !crate::shm_cache::is_untrusted_shm_bypass_active(),
    )?;
    let res = compose_tagged_artifact_digest(
        b"olean-art-v2\n",
        &art_paths,
        &hashes,
        &[0, 1, 2, 3, 4, 5],
    );
    let post_stats = [
        path_regular_stat_sig_nofollow(&art_paths[0].1),
        path_regular_stat_sig_nofollow(&art_paths[1].1),
        path_regular_stat_sig_nofollow(&art_paths[2].1),
        path_regular_stat_sig_nofollow(&art_paths[3].1),
        path_regular_stat_sig_nofollow(&art_paths[4].1),
        path_regular_stat_sig_nofollow(&art_paths[5].1),
    ];
    if post_stats == cur_stats && olean_stat_bundle6_trusted_to_store(&post_stats, read_started_ns) {
        if let Ok(mut g) = memo.lock() {
            if current_memo_window() == window {
                if g.len() >= 65_536 {
                    g.clear();
                }
                g.insert(olean_path.to_path_buf(), (window, post_stats, res.clone()));
            }
        }
        if allow_shm {
            write_shm_olean_artifact_set_digest(olean_path, &post_stats, &res);
        }
    }
    Ok(res)
}

/// Cross-process shm namespace for per-file artifact content hashes (`P4-H3` Slice A).
pub(crate) const SHM_FILE_HASH_NAMESPACE: &str = "file_hash_v1";

/// Cross-process shm namespace for [`compute_olean_artifact_set_digest_with_policy`].
#[allow(dead_code)]
pub(crate) const SHM_OLEAN_ARTSET_NAMESPACE: &str = "olean_artset_v1";

/// Cross-process shm namespace for [`compute_module_artifact_tier_digests_locked`].
#[allow(dead_code)]
pub(crate) const SHM_OLEAN_TIER_NAMESPACE: &str = "olean_tier_v1";

/// Directory-only canonicalization memo (P4-H3 Slice C / C1): NEVER memoizes file stats or file
/// absence; cleared on memo-window reset, publication, exclusive publication flock, and foreign
/// code execution (`invalidate_git_filter_memo`).
static SEARCH_DIR_CANON_MEMO: OnceLock<Mutex<HashMap<PathBuf, (u64, PathBuf)>>> = OnceLock::new();

pub(crate) fn clear_search_dir_canonical_memo() {
    // Advance the memo window before clearing so any in-flight computation started before this
    // invalidation observes a mismatched window and never stores stale entries on completion.
    LAKE_INPUTS_TAG_MEMO_WINDOW.fetch_add(1, Ordering::SeqCst);
    if let Some(m) = LIB_CLAIMS.get() {
        m.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(m) = SEARCH_DIR_CANON_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    clear_shared_lake_closure_cache();
}

/// Canonicalize a directory path with per-window in-process memoization. Never caches negative
/// results and never caches regular-file stats.
pub(crate) fn canonicalize_dir_cached(dir: &Path) -> Option<PathBuf> {
    let window = current_memo_window();
    let memo = SEARCH_DIR_CANON_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(g) = memo.lock() {
        if let Some((w, canon)) = g.get(dir) {
            if *w == window {
                return Some(canon.clone());
            }
        }
    }
    let canon = fs::canonicalize(dir).ok()?;
    if !canon.is_dir() {
        return None;
    }
    if let Ok(mut g) = memo.lock() {
        if current_memo_window() == window {
            if g.len() >= 4096 {
                g.clear();
            }
            g.insert(dir.to_path_buf(), (window, canon.clone()));
        }
    }
    Some(canon)
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct CachedArtifactFileHash {
    pub(crate) canon_path_bytes: Vec<u8>,
    pub(crate) stat: crate::zygote::OleanFileStatSig,
    pub(crate) blake3: [u8; 32],
    #[serde(default)]
    pub(crate) lake_hash: u64,
    #[serde(default)]
    pub(crate) olean_magic_ok: bool,
    #[serde(default)]
    pub(crate) olean_imports: Option<(Vec<ParsedImport>, bool)>,
    #[serde(default)]
    pub(crate) sample_key: Option<[u8; 32]>,
    #[serde(default)]
    pub(crate) epoch: String,
}

#[allow(clippy::type_complexity)]
pub(super) static PER_FILE_ARTIFACT_HASH_MEMO: OnceLock<
    Mutex<HashMap<Vec<u8>, (u64, CachedArtifactFileHash)>>,
> = OnceLock::new();

#[allow(clippy::type_complexity)]
static SOURCE_HYGIENE_MEMO: OnceLock<
    Mutex<HashMap<Vec<u8>, (u64, crate::zygote::OleanFileStatSig, splitter::HygieneReport)>>,
> = OnceLock::new();

pub(crate) const SHM_SRC_ANALYSIS_NAMESPACE: &str = "src_analysis_v1";

/// Pure, policy-independent per-file `.lean` analysis cached across processes in private shm
/// (`src_analysis_v1`) and in-process (`SOURCE_ANALYSIS_MEMO`). Every field is a deterministic
/// function of the `.lean` file's bytes alone — policy allowlists (`allowed_axioms`,
/// `TURBO_LEAN_ALLOWED_CSIMP`, `TURBO_LEAN_ALLOWED_IMPLEMENTED_BY`, `host_effects.trust`) are
/// ALWAYS evaluated live against these raw facts (C8/M12).
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct CachedSourceAnalysis {
    pub(crate) canon_path_bytes: Vec<u8>,
    pub(crate) stat: crate::zygote::OleanFileStatSig,
    pub(crate) blake3: [u8; 32],
    pub(crate) lake_text_hash: u64,
    pub(crate) header: HeaderInfo,
    pub(crate) hygiene: splitter::HygieneReport,
    pub(crate) csimp_decls: Vec<(String, bool)>,
    pub(crate) root_runtime_flags: splitter::RawRootRuntimeReplacementFlags,
    pub(crate) elab_host_effects_allow_pure_macros: bool,
    pub(crate) elab_host_effects_reject_pure_macros: bool,
    pub(crate) reads_host_state: bool,
    pub(crate) pinned_reads_host_state: bool,
    pub(crate) uses_include_str: bool,
    #[serde(default)]
    pub(crate) public_export_digest: String,
    #[serde(default)]
    pub(crate) private_body_digest: String,
    #[serde(default)]
    pub(crate) sample_key: Option<[u8; 32]>,
    #[serde(default)]
    pub(crate) epoch: String,
}

#[allow(clippy::type_complexity)]
static SOURCE_ANALYSIS_MEMO: OnceLock<
    Mutex<HashMap<Vec<u8>, (u64, std::sync::Arc<CachedSourceAnalysis>)>>,
> = OnceLock::new();

pub(crate) fn clear_per_file_artifact_hash_memo() {
    if let Some(m) = EXT_MODULE_SETUP_INFO_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = PER_FILE_ARTIFACT_HASH_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = SOURCE_HYGIENE_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = SOURCE_ANALYSIS_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    crate::lake_build::clear_source_text_memo();
    clear_project_config_memo();
    clear_search_dir_canonical_memo();
}

/// Fresh non-following regular-file stat signature (NEVER memoized; rejects symlinks fail-closed).
#[inline]
pub(crate) fn path_regular_stat_sig_nofollow(
    path: &Path,
) -> Option<crate::zygote::OleanFileStatSig> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return None;
    }
    Some(crate::zygote::OleanFileStatSig::from_meta(&meta))
}

pub(crate) fn canon_artifact_path_bytes(path: &Path) -> Option<Vec<u8>> {
    if let (Some(parent), Some(fname)) = (path.parent(), path.file_name()) {
        if !parent.as_os_str().is_empty() {
            if let Some(cparent) = canonicalize_dir_cached(parent) {
                return Some(cparent.join(fname).as_os_str().as_encoded_bytes().to_vec());
            }
        }
    }
    let canon = fs::canonicalize(path).ok()?;
    Some(canon.as_os_str().as_encoded_bytes().to_vec())
}

pub(crate) fn shm_file_hash_cache_file_name(canon_path_bytes: &[u8]) -> String {
    let key = blake3::hash(canon_path_bytes).to_hex().to_string();
    format!("fh_{}.json", &key[..28])
}

pub(crate) fn compute_single_file_sample_key_bytes(bytes: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"file-sample-v1\n");
    h.update(&(bytes.len() as u64).to_le_bytes());
    let head_end = bytes.len().min(4096);
    h.update(&bytes[..head_end]);
    if bytes.len() > 8192 {
        h.update(&bytes[bytes.len() - 4096..]);
    }
    *h.finalize().as_bytes()
}

pub(crate) fn compute_single_file_sample_key_nofollow(path: &Path, size: u64) -> Option<[u8; 32]> {
    use std::io::{Read, Seek, SeekFrom};
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut f = opts.open(path).ok()?;
    let meta = f.metadata().ok()?;
    if !meta.is_file() || meta.len() != size {
        return None;
    }
    let mut h = blake3::Hasher::new();
    h.update(b"file-sample-v1\n");
    h.update(&size.to_le_bytes());
    let mut buf = [0u8; 4096];
    let n = f.read(&mut buf).ok()?;
    h.update(&buf[..n]);
    if size > 8192 && f.seek(SeekFrom::End(-4096)).is_ok() {
        let n2 = f.read(&mut buf).ok()?;
        h.update(&buf[..n2]);
    }
    Some(*h.finalize().as_bytes())
}

pub(crate) fn lookup_cached_artifact_file_hash(
    path: &Path,
    cur_sig: crate::zygote::OleanFileStatSig,
    need_imports: bool,
    allow_shm: bool,
) -> Option<CachedArtifactFileHash> {
    if !crate::zygote::dev_records_subsecond_timestamps(&cur_sig) {
        return None;
    }
    let canon_bytes = canon_artifact_path_bytes(path)?;
    let window = current_memo_window();
    let memo = PER_FILE_ARTIFACT_HASH_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    let hit = if let Ok(g) = memo.lock() {
        g.get(&canon_bytes).and_then(|(w, entry)| {
            if entry.stat == cur_sig && (!need_imports || entry.olean_imports.is_some()) {
                Some((*w, entry.clone()))
            } else {
                None
            }
        })
    } else {
        None
    };
    if let Some((w, entry)) = hit {
        // Keyed like the shm entry below (canonical path and a fresh, never memoized stat
        // signature with subsecond timestamps), which already outlives memo windows and
        // processes. Requiring the current window as well sent every lookup after a module
        // publication (each bumps the window) back to the verified shm read, once per dependency
        // file per module of a cached build. Outside the current window, require a local FS and
        // a stat ctime outside the same-tick trust window (fail-closed on same-tick in-place
        // overwrites or non-local filesystems).
        if w == window
            || (olean_stat_sig_trusted_at(&cur_sig, crate::zygote::wall_clock_ns())
                && crate::shm_cache::path_is_on_local_fs(path))
        {
            return Some(entry);
        }
    }
    if allow_shm
        && !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(path)
    {
        let fname = shm_file_hash_cache_file_name(&canon_bytes);
        if let Some(shm_bytes) =
            crate::shm_cache::read_verified_private_shm_file(SHM_FILE_HASH_NAMESPACE, &fname)
        {
            if let Ok(entry) = serde_json::from_slice::<CachedArtifactFileHash>(&shm_bytes) {
                if entry.epoch == crate::TURBO_LEAN_BUILD_EPOCH
                    && entry.canon_path_bytes == canon_bytes
                    && entry.stat == cur_sig
                    && (!need_imports || entry.olean_imports.is_some())
                {
                    if let Ok(mut g) = memo.lock() {
                        if current_memo_window() == window {
                            if g.len() >= 65_536 {
                                g.clear();
                            }
                            g.insert(canon_bytes, (window, entry.clone()));
                        }
                    }
                    return Some(entry);
                }
            }
        }
    }
    None
}

pub(crate) fn store_cached_artifact_file_hash(
    path: &Path,
    entry: CachedArtifactFileHash,
    read_started_ns: i128,
    allow_shm: bool,
) {
    if !olean_stat_sig_trusted_at(&entry.stat, read_started_ns) {
        return;
    }
    if path_regular_stat_sig_nofollow(path) != Some(entry.stat) {
        return;
    }
    let window = current_memo_window();
    let memo = PER_FILE_ARTIFACT_HASH_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(mut g) = memo.lock() {
        if current_memo_window() == window {
            if g.len() >= 65_536 {
                g.clear();
            }
            // Preserve parsed imports if an earlier entry for the exact same stat already had them.
            let merged = if entry.olean_imports.is_none() {
                if let Some((prev_w, prev)) = g.get(&entry.canon_path_bytes) {
                    if *prev_w == window && prev.stat == entry.stat && prev.olean_imports.is_some()
                    {
                        let mut m = entry.clone();
                        m.olean_imports = prev.olean_imports.clone();
                        m
                    } else {
                        entry.clone()
                    }
                } else {
                    entry.clone()
                }
            } else {
                entry.clone()
            };
            g.insert(merged.canon_path_bytes.clone(), (window, merged.clone()));
            drop(g);
            if allow_shm
                && !crate::shm_cache::is_untrusted_shm_bypass_active()
                && crate::shm_cache::path_is_on_local_fs(path)
            {
                let fname = shm_file_hash_cache_file_name(&merged.canon_path_bytes);
                if let Ok(bytes) = serde_json::to_vec(&merged) {
                    let _ = crate::shm_cache::write_verified_private_shm_file(
                        SHM_FILE_HASH_NAMESPACE,
                        &fname,
                        &bytes,
                    );
                }
            }
        }
    }
}

pub(crate) fn hash_single_artifact_file_cached(
    path: &Path,
    parse_imports: bool,
    allow_shm: bool,
) -> Result<CachedArtifactFileHash> {
    let sym = fs::symlink_metadata(path)
        .with_context(|| format!("Failed to stat artifact `{}`", path.display()))?;
    anyhow::ensure!(
        !sym.file_type().is_symlink() && sym.file_type().is_file(),
        "Artifact path `{}` is not a regular file",
        path.display()
    );
    let cur_sig = crate::zygote::OleanFileStatSig::from_meta(&sym);
    if let Some(hit) = lookup_cached_artifact_file_hash(path, cur_sig, parse_imports, allow_shm) {
        return Ok(hit);
    }
    let read_started_ns = crate::zygote::wall_clock_ns();
    let (fd_pre, bytes, fd_post) = read_regular_file_bound_stat(path)
        .with_context(|| format!("Failed to read artifact `{}`", path.display()))?;
    let canon_bytes = canon_artifact_path_bytes(path)
        .unwrap_or_else(|| path.as_os_str().as_encoded_bytes().to_vec());
    let blake3_hash = *blake3::hash(&bytes).as_bytes();
    let lake_hash = lake_hash_bytes(&bytes);
    let olean_magic_ok = bytes.len() >= 32 && bytes.starts_with(b"olean");
    let olean_imports = if parse_imports
        || path.extension().and_then(|s| s.to_str()) == Some("olean")
    {
        parse_olean_binary_imports(&bytes)
    } else {
        None
    };
    let sample_key = Some(compute_single_file_sample_key_bytes(&bytes));
    let entry = CachedArtifactFileHash {
        canon_path_bytes: canon_bytes,
        stat: fd_post,
        blake3: blake3_hash,
        lake_hash,
        olean_magic_ok,
        olean_imports,
        sample_key,
        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
    };
    if fd_pre == fd_post && fd_pre == cur_sig {
        store_cached_artifact_file_hash(path, entry.clone(), read_started_ns, allow_shm);
    }
    Ok(entry)
}

pub(super) fn compose_tagged_artifact_digest(
    domain: &[u8],
    artifacts: &[(&'static str, PathBuf)],
    present_hashes: &[Option<[u8; 32]>],
    indices: &[usize],
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(domain);
    for &idx in indices {
        let tag = artifacts[idx].0;
        let hash_opt = present_hashes[idx].as_ref();
        if tag != "olean" {
            h.update(&[u8::from(hash_opt.is_some())]);
        }
        if let Some(raw_hash) = hash_opt {
            update_lp(&mut h, tag.as_bytes(), raw_hash);
        } else {
            update_lp(&mut h, tag.as_bytes(), b"");
        }
    }
    h.finalize().to_hex().to_string()
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(super) fn resolve_artifact_bundle_hashes(
    olean_path: &Path,
    specs: &[(&'static str, PathBuf, bool)],
    need_olean_imports: bool,
    require_nonempty_olean: bool,
    preserve_caller: bool,
    existing_guard: Option<&crate::shm_cache::PublishFlockGuard>,
    acquire_publish_locks: bool,
    allow_shm: bool,
) -> Result<(Vec<Option<[u8; 32]>>, Option<(Vec<ParsedImport>, bool)>)> {
    let paths: Vec<PathBuf> = specs.iter().map(|(_, p, _)| p.clone()).collect();
    // Fast path: fresh non-following stat of every file; if ALL present files hit the per-file
    // hash cache (and guard consistency holds when a guard is held), skip reading any file bytes.
    let try_fast_lookup = || -> Result<Option<(Vec<Option<[u8; 32]>>, Option<(Vec<ParsedImport>, bool)>)>> {
        let mut hashes: Vec<Option<[u8; 32]>> = Vec::with_capacity(specs.len());
        let mut olean_imps: Option<(Vec<ParsedImport>, bool)> = None;
        for (tag, p, required) in specs {
            match fs::symlink_metadata(p) {
                Ok(meta) => {
                    anyhow::ensure!(
                        !meta.file_type().is_symlink() && meta.file_type().is_file(),
                        "Artifact path `{}` is not a regular file",
                        p.display()
                    );
                    if require_nonempty_olean && *required && meta.len() == 0 {
                        anyhow::bail!(
                            "Replay-verified artifact `{}` is not a non-empty regular file",
                            p.display()
                        );
                    }
                    let cur_sig = crate::zygote::OleanFileStatSig::from_meta(&meta);
                    let want_imp = need_olean_imports && *tag == "olean";
                    let Some(hit) =
                        lookup_cached_artifact_file_hash(p, cur_sig, want_imp, allow_shm)
                    else {
                        return Ok(None);
                    };
                    if *tag == "olean" && olean_imps.is_none() {
                        olean_imps = hit.olean_imports;
                    }
                    hashes.push(Some(hit.blake3));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound && !*required => {
                    hashes.push(None);
                }
                Err(e) => {
                    return Err(e)
                        .with_context(|| format!("Failed to stat artifact {}", p.display()));
                }
            }
        }
        Ok(Some((hashes, olean_imps)))
    };

    let fast_res = match existing_guard {
        Some(g) => g.read_consistent(&paths, try_fast_lookup)?,
        None => try_fast_lookup()?,
    };
    if let Some(hit) = fast_res {
        return Ok(hit);
    }

    // Miss path: hold PUBLISH_LOCK + shared package publication flock ONLY when requested by an
    // unlocked caller (`acquire_publish_locks`) and not already held by the caller. Locked callers
    // (`_locked`, e.g., when holding an external or legacy publication flock with `guard = None`)
    // pass `acquire_publish_locks = false` so we never self-deadlock on `.turbo_publish.lock`.
    let _mutex_guard = if acquire_publish_locks && existing_guard.is_none() {
        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
        Some(
            lock.lock()
                .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?,
        )
    } else {
        None
    };
    let owned_flock = if acquire_publish_locks && existing_guard.is_none() {
        if let Some(pkg_root) = infer_pkg_root_from_artifact_path(olean_path) {
            Some(acquire_publish_flock_mode(
                &pkg_root,
                false,
                preserve_caller || crate::lake_build::worktree_auto_link_disabled(&pkg_root),
            )?)
        } else {
            None
        }
    } else {
        None
    };
    let active_guard = existing_guard.or(owned_flock.as_ref());
    let read_started_ns = crate::zygote::wall_clock_ns();

    let read_all = || -> Result<(
        Vec<Option<[u8; 32]>>,
        Option<(Vec<ParsedImport>, bool)>,
        Vec<(PathBuf, CachedArtifactFileHash)>,
    )> {
        let mut hashes: Vec<Option<[u8; 32]>> = Vec::with_capacity(specs.len());
        let mut olean_imps: Option<(Vec<ParsedImport>, bool)> = None;
        let mut to_store: Vec<(PathBuf, CachedArtifactFileHash)> = Vec::new();
        for (tag, p, required) in specs {
            match fs::symlink_metadata(p) {
                Ok(meta) => {
                    anyhow::ensure!(
                        !meta.file_type().is_symlink() && meta.file_type().is_file(),
                        "Artifact path `{}` is not a regular file",
                        p.display()
                    );
                    let cur_sig = crate::zygote::OleanFileStatSig::from_meta(&meta);
                    let want_imp = need_olean_imports && *tag == "olean";
                    if let Some(hit) =
                        lookup_cached_artifact_file_hash(p, cur_sig, want_imp, allow_shm)
                    {
                        if require_nonempty_olean && *required && cur_sig.size == 0 {
                            anyhow::bail!(
                                "Replay-verified artifact `{}` is not a non-empty regular file",
                                p.display()
                            );
                        }
                        if *tag == "olean" && olean_imps.is_none() {
                            olean_imps = hit.olean_imports;
                        }
                        hashes.push(Some(hit.blake3));
                        continue;
                    }
                    let (fpre, bytes, fpost) = read_regular_file_bound_stat(p).map_err(|e| {
                        if e.kind() == std::io::ErrorKind::InvalidInput {
                            anyhow::anyhow!(
                                "Replay-verified artifact `{}` is not a non-empty regular file",
                                p.display()
                            )
                        } else {
                            anyhow::Error::new(e)
                                .context(format!("Failed to read artifact {}", p.display()))
                        }
                    })?;
                    if require_nonempty_olean && *required && bytes.is_empty() {
                        anyhow::bail!(
                            "Replay-verified artifact `{}` is not a non-empty regular file",
                            p.display()
                        );
                    }
                    let h32 = *blake3::hash(&bytes).as_bytes();
                    let lh = lake_hash_bytes(&bytes);
                    let magic_ok = bytes.len() >= 32 && bytes.starts_with(b"olean");
                    let parsed_imp = if *tag == "olean" {
                        parse_olean_binary_imports(&bytes)
                    } else {
                        None
                    };
                    if *tag == "olean" {
                        olean_imps = parsed_imp.clone();
                    }
                    hashes.push(Some(h32));
                    if fpre == fpost && fpre == cur_sig {
                        if let Some(canon_bytes) = canon_artifact_path_bytes(p) {
                            to_store.push((
                                p.clone(),
                                CachedArtifactFileHash {
                                    canon_path_bytes: canon_bytes,
                                    stat: fpost,
                                    blake3: h32,
                                    lake_hash: lh,
                                    olean_magic_ok: magic_ok,
                                    olean_imports: parsed_imp,
                                    sample_key: Some(compute_single_file_sample_key_bytes(&bytes)),
                                    epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                                },
                            ));
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound && !*required => {
                    hashes.push(None);
                }
                Err(e) => {
                    return Err(e)
                        .with_context(|| format!("Failed to stat artifact {}", p.display()));
                }
            }
        }
        Ok((hashes, olean_imps, to_store))
    };

    let (hashes, olean_imps, to_store) = match active_guard {
        Some(g) => g.read_consistent(&paths, read_all)?,
        None => read_all()?,
    };
    for (p, entry) in to_store {
        store_cached_artifact_file_hash(&p, entry, read_started_ns, allow_shm);
    }
    Ok((hashes, olean_imps))
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ShmStat6Entry<P> {
    stats: [Option<crate::zygote::OleanFileStatSig>; 6],
    #[serde(default)]
    epoch: String,
    #[serde(flatten)]
    payload: P,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ShmDigestPayload {
    digest: String,
}

fn shm_stat6_cache_file_name(prefix: &str, olean_path: &Path) -> String {
    let key = blake3::hash(olean_path.to_string_lossy().as_bytes())
        .to_hex()
        .to_string();
    format!("{prefix}_{}.json", &key[..28])
}

pub(crate) fn shm_olean_artifact_set_cache_file_name(olean_path: &Path) -> String {
    shm_stat6_cache_file_name("oa", olean_path)
}

pub(crate) fn shm_olean_tier_cache_file_name(olean_path: &Path) -> String {
    shm_stat6_cache_file_name("ot", olean_path)
}

fn is_blake3_hex_digest(d: &str) -> bool {
    d.len() == 64 && d.bytes().all(|b| b.is_ascii_hexdigit())
}

fn read_shm_stat6_entry<P: serde::de::DeserializeOwned>(
    namespace: &str,
    file_name: &str,
    cur_stats: &[Option<crate::zygote::OleanFileStatSig>; 6],
) -> Option<P> {
    if !olean_stat_bundle6_trusted_for_reuse(cur_stats) {
        return None;
    }
    let bytes = crate::shm_cache::read_verified_private_shm_file(namespace, file_name)?;
    let entry = serde_json::from_slice::<ShmStat6Entry<P>>(&bytes).ok()?;
    (entry.epoch == crate::TURBO_LEAN_BUILD_EPOCH
        && entry.stats == *cur_stats
        && olean_stat_bundle6_trusted_for_reuse(&entry.stats))
    .then_some(entry.payload)
}

fn write_shm_stat6_entry<P: serde::Serialize>(
    namespace: &str,
    file_name: &str,
    stats: &[Option<crate::zygote::OleanFileStatSig>; 6],
    payload: P,
) {
    let entry = ShmStat6Entry {
        stats: *stats,
        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
        payload,
    };
    if let Ok(bytes) = serde_json::to_vec(&entry) {
        let _ = crate::shm_cache::write_verified_private_shm_file(namespace, file_name, &bytes);
    }
}

fn read_shm_olean_artifact_set_digest(
    olean_path: &Path,
    cur_stats: &[Option<crate::zygote::OleanFileStatSig>; 6],
) -> Option<String> {
    read_shm_stat6_entry::<ShmDigestPayload>(
        SHM_OLEAN_ARTSET_NAMESPACE,
        &shm_olean_artifact_set_cache_file_name(olean_path),
        cur_stats,
    )
    .map(|p| p.digest)
    .filter(|d| is_blake3_hex_digest(d))
}

fn write_shm_olean_artifact_set_digest(
    olean_path: &Path,
    stats: &[Option<crate::zygote::OleanFileStatSig>; 6],
    digest: &str,
) {
    write_shm_stat6_entry(
        SHM_OLEAN_ARTSET_NAMESPACE,
        &shm_olean_artifact_set_cache_file_name(olean_path),
        stats,
        ShmDigestPayload {
            digest: digest.to_string(),
        },
    );
}

pub(crate) fn olean_artifact_paths(olean_path: &Path) -> [(&'static str, PathBuf); 6] {
    let suffixed = |p: &Path, sfx: &str| PathBuf::from(format!("{}{}", p.display(), sfx));
    let ir = olean_path.with_extension("ir");
    [
        ("olean", olean_path.to_path_buf()),
        ("srv", suffixed(olean_path, ".server")),
        ("priv", suffixed(olean_path, ".private")),
        ("ilean", olean_path.with_extension("ilean")),
        ("ir", ir.clone()),
        ("ir_sig", suffixed(&ir, ".sig")),
    ]
}

pub(super) fn dep_export_olean_artifact_paths(olean_path: &Path) -> [(&'static str, PathBuf); 3] {
    let ir_path = olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    [
        ("olean", olean_path.to_path_buf()),
        ("ir", ir_path),
        ("ir_sig", ir_sig_path),
    ]
}

pub(super) fn dep_meta_olean_artifact_paths(olean_path: &Path) -> [(&'static str, PathBuf); 3] {
    let ir_path = olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    [
        ("olean", olean_path.to_path_buf()),
        ("ir", ir_path),
        ("ir_sig", ir_sig_path),
    ]
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum DepImportVisibility {
    PublicExport,
    MetaExport,
    All,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct ModuleArtifactTierDigests {
    pub(crate) full: String,
    pub(crate) dep_export: String,
    pub(crate) dep_meta: String,
}

impl ModuleArtifactTierDigests {
    pub(crate) fn for_visibility(&self, vis: DepImportVisibility, dep_is_module: bool) -> String {
        if !dep_is_module {
            return self.full.clone();
        }
        match vis {
            DepImportVisibility::PublicExport => self.dep_export.clone(),
            DepImportVisibility::MetaExport => self.dep_meta.clone(),
            DepImportVisibility::All => self.full.clone(),
        }
    }
}

pub fn compute_dep_export_olean_digest(olean_path: &Path) -> Result<String> {
    compute_dep_export_olean_digest_with_policy(olean_path, false)
}

pub fn compute_dep_meta_olean_digest(olean_path: &Path) -> Result<String> {
    compute_dep_meta_olean_digest_with_policy(olean_path, false)
}

pub(crate) fn compute_dep_export_olean_digest_with_policy(
    olean_path: &Path,
    preserve_caller: bool,
) -> Result<String> {
    let art_paths = dep_export_olean_artifact_paths(olean_path);
    let specs: Vec<(&'static str, PathBuf, bool)> = art_paths
        .iter()
        .map(|(tag, p)| (*tag, p.clone(), *tag == "olean"))
        .collect();
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        false,
        false,
        preserve_caller,
        None,
        true,
        !crate::shm_cache::is_untrusted_shm_bypass_active(),
    )?;
    Ok(compose_tagged_artifact_digest(
        b"olean-export-v2\n",
        &art_paths,
        &hashes,
        &[0, 1, 2],
    ))
}

pub(crate) fn compute_dep_meta_olean_digest_with_policy(
    olean_path: &Path,
    preserve_caller: bool,
) -> Result<String> {
    let art_paths = dep_meta_olean_artifact_paths(olean_path);
    let specs: Vec<(&'static str, PathBuf, bool)> = art_paths
        .iter()
        .map(|(tag, p)| (*tag, p.clone(), *tag == "olean"))
        .collect();
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        false,
        false,
        preserve_caller,
        None,
        true,
        !crate::shm_cache::is_untrusted_shm_bypass_active(),
    )?;
    Ok(compose_tagged_artifact_digest(
        b"olean-meta-v1\n",
        &art_paths,
        &hashes,
        &[0, 1, 2],
    ))
}

pub(crate) fn compute_module_artifact_tier_digests_with_policy(
    olean_path: &Path,
    preserve_caller: bool,
) -> Result<ModuleArtifactTierDigests> {
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock
        .lock()
        .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let _flock_guard = if let Some(pkg_root) = infer_pkg_root_from_artifact_path(olean_path) {
        Some(acquire_publish_flock_mode(
            &pkg_root,
            false,
            preserve_caller || crate::lake_build::worktree_auto_link_disabled(&pkg_root),
        )?)
    } else {
        None
    };
    compute_module_artifact_tier_digests_locked(olean_path, _flock_guard.as_ref())
}

pub(crate) fn compute_module_artifact_tier_digests_parallel_safe(
    olean_path: &Path,
    preserve_caller: bool,
) -> Result<ModuleArtifactTierDigests> {
    let _flock_guard = if let Some(pkg_root) = infer_pkg_root_from_artifact_path(olean_path) {
        Some(acquire_publish_flock_mode(
            &pkg_root,
            false,
            preserve_caller || crate::lake_build::worktree_auto_link_disabled(&pkg_root),
        )?)
    } else {
        None
    };
    compute_module_artifact_tier_digests_locked(olean_path, _flock_guard.as_ref())
}

pub(super) fn compute_module_artifact_tier_digests_locked(
    olean_path: &Path,
    guard: Option<&crate::shm_cache::PublishFlockGuard>,
) -> Result<ModuleArtifactTierDigests> {
    let art_paths = olean_artifact_paths(olean_path);
    let paths: Vec<_> = art_paths.iter().map(|(_, p)| p.clone()).collect();
    let path_stats = || std::array::from_fn(|i| path_regular_stat_sig_nofollow(&paths[i]));
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(olean_path);
    let shm_file = shm_olean_tier_cache_file_name(olean_path);
    if allow_shm {
        let lookup = || {
            Ok(read_shm_stat6_entry::<ModuleArtifactTierDigests>(
                SHM_OLEAN_TIER_NAMESPACE,
                &shm_file,
                &path_stats(),
            )
            .filter(|t| {
                [&t.full, &t.dep_export, &t.dep_meta]
                    .iter()
                    .all(|d| is_blake3_hex_digest(d))
            }))
        };
        if let Some(hit) = match guard {
            Some(g) => g.read_consistent(&paths, lookup),
            None => lookup(),
        }? {
            return Ok(hit);
        }
    }
    let pre_stats = path_stats();
    let read_started_ns = crate::zygote::wall_clock_ns();
    let specs: Vec<(&'static str, PathBuf, bool)> = art_paths
        .iter()
        .map(|(tag, p)| (*tag, p.clone(), *tag == "olean"))
        .collect();
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        false,
        false,
        false,
        guard,
        false,
        !crate::shm_cache::is_untrusted_shm_bypass_active(),
    )?;
    let res = ModuleArtifactTierDigests {
        full: compose_tagged_artifact_digest(b"olean-art-v2\n", &art_paths, &hashes, &[0, 1, 2, 3, 4, 5]),
        dep_export: compose_tagged_artifact_digest(b"olean-export-v2\n", &art_paths, &hashes, &[0, 4, 5]),
        dep_meta: compose_tagged_artifact_digest(b"olean-meta-v1\n", &art_paths, &hashes, &[0, 4, 5]),
    };
    if allow_shm {
        let post_stats = path_stats();
        if post_stats == pre_stats
            && olean_stat_bundle6_trusted_to_store(&post_stats, read_started_ns)
        {
            write_shm_stat6_entry(SHM_OLEAN_TIER_NAMESPACE, &shm_file, &post_stats, &res);
        }
    }
    Ok(res)
}

/// Compute `ModuleArtifactTierDigests` directly from already-read, lock-consistent staged CAS
/// blob items (`read_consistent_module_cas_blobs_locked`) while pre-populating each hashed
/// blob's BLAKE3 hex string in `raw_items[i].0` so the background `CasHashJob` skips re-hashing
/// already-digested blobs. Returns `None` if `.olean` is missing from `raw_items`.
pub(super) fn compute_module_artifact_tier_digests_from_staged_blobs(
    olean_path: &Path,
    raw_items: &mut [(String, Vec<u8>, String, String, u64)],
) -> Option<ModuleArtifactTierDigests> {
    let art_paths = olean_artifact_paths(olean_path);
    let mut hashes: [Option<[u8; 32]>; 6] = [None; 6];
    let mut has_olean = false;
    for item in raw_items.iter_mut() {
        let slot_idx = match item.2.as_str() {
            "olean" => Some(0),
            "olean_server" => Some(1),
            "olean_private" => Some(2),
            "ilean" => Some(3),
            "ir" => Some(4),
            "ir_sig" => Some(5),
            _ => None,
        };
        if let Some(idx) = slot_idx {
            let h = blake3::hash(&item.1);
            if item.0.is_empty() {
                item.0 = h.to_hex().to_string();
            }
            if idx == 0 {
                has_olean = true;
            }
            hashes[idx] = Some(*h.as_bytes());
        }
    }
    if !has_olean {
        return None;
    }
    Some(ModuleArtifactTierDigests {
        full: compose_tagged_artifact_digest(
            b"olean-art-v2\n",
            &art_paths,
            &hashes,
            &[0, 1, 2, 3, 4, 5],
        ),
        dep_export: compose_tagged_artifact_digest(
            b"olean-export-v2\n",
            &art_paths,
            &hashes,
            &[0, 4, 5],
        ),
        dep_meta: compose_tagged_artifact_digest(
            b"olean-meta-v1\n",
            &art_paths,
            &hashes,
            &[0, 4, 5],
        ),
    })
}

pub(crate) fn compute_olean_artifact_set_digest_locked(
    olean_path: &Path,
    guard: Option<&crate::shm_cache::PublishFlockGuard>,
) -> Result<String> {
    let art_paths = olean_artifact_paths(olean_path);
    let specs: Vec<(&'static str, PathBuf, bool)> = art_paths
        .iter()
        .map(|(tag, p)| (*tag, p.clone(), *tag == "olean"))
        .collect();
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active();
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        false,
        false,
        false,
        guard,
        false,
        allow_shm,
    )?;
    Ok(compose_tagged_artifact_digest(
        b"olean-art-v2\n",
        &art_paths,
        &hashes,
        &[0, 1, 2, 3, 4, 5],
    ))
}

#[cfg(test)]
#[allow(clippy::type_complexity)]
pub(super) fn read_olean_artifact_set_digest_bound_with(
    olean_path: &Path,
    guard: Option<&crate::shm_cache::PublishFlockGuard>,
    mut read_bound: impl FnMut(
        &Path,
    ) -> std::io::Result<(
        crate::zygote::OleanFileStatSig,
        Vec<u8>,
        crate::zygote::OleanFileStatSig,
    )>,
) -> Result<(String, Option<[Option<crate::zygote::OleanFileStatSig>; 6]>)> {
    let artifacts = olean_artifact_paths(olean_path);
    let paths: Vec<_> = artifacts.iter().map(|(_, p)| p.clone()).collect();
    let mut digest = || {
        let mut h = blake3::Hasher::new();
        h.update(b"olean-art-v2\n");
        let mut stats: [Option<crate::zygote::OleanFileStatSig>; 6] = [None; 6];
        let mut all_fd_stable = true;
        for (idx, (tag, path)) in artifacts.iter().enumerate() {
            match read_bound(path) {
                Ok((pre, bytes, post)) => {
                    if pre == post {
                        stats[idx] = Some(post);
                    } else {
                        all_fd_stable = false;
                    }
                    if *tag != "olean" {
                        h.update(&[1u8]);
                    }
                    update_lp(&mut h, tag.as_bytes(), blake3::hash(&bytes).as_bytes());
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound && *tag != "olean" => {
                    h.update(&[0u8]);
                    update_lp(&mut h, tag.as_bytes(), b"");
                }
                Err(e) => {
                    return Err(e)
                        .with_context(|| format!("Failed to read artifact {}", path.display()))
                }
            }
        }
        Ok((
            h.finalize().to_hex().to_string(),
            all_fd_stable.then_some(stats),
        ))
    };
    match guard {
        Some(guard) => guard.read_consistent(&paths, digest),
        None => digest(),
    }
}


/// Wrap a [`workspace_lake_inputs_digest`] into the synthetic dependency-interface-hash entry.
/// The `NUL` prefix cannot collide with a `"<Module>:<hex>"` entry and sorts the tag first.
pub(crate) fn lake_inputs_tag_from_digest(digest: &str) -> Option<String> {
    (!digest.is_empty()).then(|| format!("\u{0}lake-inputs:{}", blake3::hash(digest.as_bytes())))
}

/// The workspace's Lake file inputs as a synthetic *dependency interface hash* entry, to be mixed
/// into the per-file dependency list that seeds [`crate::splitter::split_lean_source`] and
/// [`crate::lake_build::compute_file_split_key_with_deps`].
///
/// This is the single place that makes the content-derived caches input-aware. Those caches key a
/// file's splits, its theorem shards (through `prefix_env_hash`) and its proof-fission entries on
/// the `.lean` bytes plus the digests of what it imports -- none of which move when an `input_dir`
/// file is edited, so `check` on a module whose `rfl` reads that file reported `all_shards_cached`
/// and exited 0 against the old bytes. Adding one entry here moves `prefix_env_hash`, and with it
/// every key derived from it, for every reader and writer at once; threading a separate argument
/// through the ~20 call sites would have left any site that was missed silently serving the stale
/// result rather than merely missing the cache.
///
/// Deliberately workspace-wide rather than per-module. [`module_lake_input_digest`] is the precise
/// answer, but it needs a resolved [`ModuleNode`] that these paths do not have, and the cost of
/// being coarse is re-splitting and re-checking files that could not have read the input -- which
/// the project-wide rule ("a changed input never yields a cache hit") explicitly prefers to the
/// alternative.
///
/// `None` for a workspace that declares no inputs, so those keys are untouched.
///
/// Memoized per top-level command / request, keyed on the project directory *and the memo window
/// it was computed in*. This runs once per `.lean` file, and resolving the workspace re-reads every
/// declared input byte: measured at 33 ms per call for a 200-file `input_dir`, i.e. ~16 s on a
/// 500-module project, down to 0.4 ms amortized with the memo (and 104 µs → 3.5 µs for a project
/// that declares no inputs, where only the config scan runs). The memo is the form the reverted
/// `hash_input_target` memo's docstring identified as the safe one, and it is safe for the reason
/// that one was not: there is no `(len, mtime)` in the key, so a same-length write with a restored
/// mtime cannot be served a stale digest -- the only thing the memo asserts is that the inputs are
/// read once per window, which is already how every other config resolution behaves.
///
/// The window id is what makes the memo safe in a process that serves *concurrent* requests.
/// `serve` runs up to 64 handlers at once and `reset_lake_inputs_tag_memo` is called by each; a
/// handler that is still mid-request when the next one resets would otherwise publish the digest it
/// read before the reset into the new request's window, which is a hit against bytes that may no
/// longer exist. Every entry therefore records the window it was computed in,
/// [`project_lake_inputs_tag`] reads only entries from the window it entered, and
/// [`publish_lake_inputs_tag`] refuses to store one whose window has been superseded.
///
/// The price is that a superseded in-flight request stops memoizing and recomputes per `.lean`
/// file. That is the over-invalidating side of the trade the project-wide rule asks for, and it is
/// bounded to the overlap between two concurrent requests on the same project; the one-shot CLI
/// path, where the figures above were measured, has a single window and is unaffected.
pub(super) type LakeInputsTagMemoEntry = (u64, Option<String>);

pub(super) static LAKE_INPUTS_TAG_MEMO: OnceLock<Mutex<HashMap<PathBuf, LakeInputsTagMemoEntry>>> =
    OnceLock::new();

/// Counter for unique per-call nonces emitted when a non-`Result` caller asks for a Lake inputs
/// tag on a workspace whose Lake inputs are unsupported or unresolvable, guaranteeing zero cross-run
/// or cross-edit cache key collisions.
pub(super) static LAKE_INPUTS_UNRESOLVED_NONCE: AtomicU64 = AtomicU64::new(1);

pub(crate) fn fresh_unresolved_lake_inputs_tag(err: &str) -> String {
    let seq = LAKE_INPUTS_UNRESOLVED_NONCE.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-unresolved-lake-inputs-nonce-v1:");
    h.update(&std::process::id().to_le_bytes());
    h.update(&seq.to_le_bytes());
    h.update(&nanos.to_le_bytes());
    h.update(err.as_bytes());
    format!("\u{0}lake-inputs-uncacheable:{}", h.finalize().to_hex())
}

/// Current memo window. Bumped by [`reset_lake_inputs_tag_memo`] before it takes the memo lock, so
/// a publication that observes the old value under that lock is necessarily one that started before
/// the reset.
pub(super) static LAKE_INPUTS_TAG_MEMO_WINDOW: AtomicU64 = AtomicU64::new(0);

pub(crate) fn current_memo_window() -> u64 {
    LAKE_INPUTS_TAG_MEMO_WINDOW.load(Ordering::SeqCst)
}

pub(crate) type FileStatFingerprint = Option<(i64, i64, i64)>;

#[inline]
pub(crate) fn path_stat_fingerprint(path: &Path) -> FileStatFingerprint {
    let meta = fs::metadata(path).ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(TurboStore::extract_file_stat_tuple(&meta))
}

#[inline]
pub(crate) fn path_olean_stat_sig(path: &Path) -> Option<crate::zygote::OleanFileStatSig> {
    let meta = fs::metadata(path).ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(crate::zygote::OleanFileStatSig::from_meta(&meta))
}

#[inline]
pub(crate) fn read_regular_file_bound_stat(
    path: &Path,
) -> std::io::Result<(
    crate::zygote::OleanFileStatSig,
    Vec<u8>,
    crate::zygote::OleanFileStatSig,
)> {
    use std::io::Read;
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut f = opts.open(path)?;
    let pre_meta = f.metadata()?;
    if !pre_meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("`{}` is not a regular file", path.display()),
        ));
    }
    let pre = crate::zygote::OleanFileStatSig::from_meta(&pre_meta);
    let mut bytes = Vec::with_capacity(pre.size as usize);
    f.read_to_end(&mut bytes)?;
    let post = crate::zygote::OleanFileStatSig::from_meta(&f.metadata()?);
    Ok((pre, bytes, post))
}

#[inline]
pub(crate) fn olean_stat_sig_trusted_at(
    sig: &crate::zygote::OleanFileStatSig,
    read_started_ns: i128,
) -> bool {
    crate::zygote::dev_records_subsecond_timestamps(sig)
        && read_started_ns > 0
        && sig.ctime_ns() < read_started_ns - crate::zygote::STAT_TRUST_WINDOW_NS
}

#[inline]
pub(crate) fn olean_stat_bundle6_trusted_for_reuse(
    sigs: &[Option<crate::zygote::OleanFileStatSig>; 6],
) -> bool {
    sigs[0].is_some_and(|s| s.size > 0)
        && sigs
            .iter()
            .flatten()
            .all(crate::zygote::dev_records_subsecond_timestamps)
}

#[inline]
pub(crate) fn olean_stat_bundle6_trusted_to_store(
    sigs: &[Option<crate::zygote::OleanFileStatSig>; 6],
    read_started_ns: i128,
) -> bool {
    sigs[0].is_some_and(|s| s.size > 0)
        && sigs
            .iter()
            .flatten()
            .all(|s| olean_stat_sig_trusted_at(s, read_started_ns))
}

#[allow(clippy::type_complexity)]
pub(super) static REPLAYED_OLEAN_DIGEST_MEMO: OnceLock<
    Mutex<HashMap<PathBuf, (u64, [Option<crate::zygote::OleanFileStatSig>; 4], String)>>,
> = OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) static OLEAN_BINARY_IMPORTS_MEMO: OnceLock<
    Mutex<
        HashMap<
            PathBuf,
            (
                u64,
                crate::zygote::OleanFileStatSig,
                Vec<ParsedImport>,
                bool,
            ),
        >,
    >,
> = OnceLock::new();

#[cfg(test)]
#[allow(clippy::type_complexity)]
pub(super) struct OleanImportClosureEntry {
    pub(super) window: u64,
    pub(super) tracked_stats: Arc<Vec<(PathBuf, FileStatFingerprint)>>,
    pub(super) resolved_tc: Arc<BTreeSet<String>>,
    pub(super) resolved_non_tc: Arc<BTreeMap<String, String>>,
}

#[cfg(test)]
pub(super) fn closure_entry_stats_valid(
    entry: &OleanImportClosureEntry,
    window: u64,
    stat_memo: &mut HashMap<PathBuf, FileStatFingerprint>,
) -> bool {
    if entry.window != window {
        return false;
    }
    entry.tracked_stats.iter().all(|(p, expected_st)| {
        let cur = *stat_memo
            .entry(p.clone())
            .or_insert_with(|| path_stat_fingerprint(p));
        cur == *expected_st
    })
}

#[cfg(test)]
#[allow(clippy::type_complexity)]
pub(super) static OLEAN_IMPORT_CLOSURE_MEMO: OnceLock<
    Mutex<HashMap<(String, String, PathBuf), OleanImportClosureEntry>>,
> = OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) static ARTIFACT_LAKE_HASH_MEMO: OnceLock<
    Mutex<
        HashMap<
            PathBuf,
            (
                u64,
                crate::zygote::OleanFileStatSig,
                Option<crate::zygote::OleanFileStatSig>,
                u64,
            ),
        >,
    >,
> = OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) static OLEAN_ARTIFACT_SET_MEMO: OnceLock<
    Mutex<HashMap<PathBuf, (u64, [Option<crate::zygote::OleanFileStatSig>; 6], String)>>,
> = OnceLock::new();

#[cfg(test)]
#[allow(clippy::type_complexity)]
pub(super) static OLEAN_TRANSITIVE_ENV_MEMO: OnceLock<
    Mutex<
        HashMap<(String, String, PathBuf), (u64, Arc<Vec<(PathBuf, FileStatFingerprint)>>, String)>,
    >,
> = OnceLock::new();

/// End the memo window above and open the next one. Called once per CLI command and once per
/// `serve` / MCP request, so a process that outlives a single command never answers from a previous
/// request's input bytes.
pub fn reset_lake_inputs_tag_memo() {
    // Bump first: a concurrent `publish_lake_inputs_tag` either already holds the lock (and this
    // clear removes its entry) or takes it after this store and sees its own window superseded.
    LAKE_INPUTS_TAG_MEMO_WINDOW.fetch_add(1, Ordering::SeqCst);
    if let Some(m) = LAKE_INPUTS_TAG_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = REPLAYED_OLEAN_DIGEST_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = OLEAN_BINARY_IMPORTS_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    #[cfg(test)]
    if let Some(m) = OLEAN_IMPORT_CLOSURE_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = OLEAN_ARTIFACT_SET_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = ARTIFACT_LAKE_HASH_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = CLEAN_GIT_PIN_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    #[cfg(test)]
    if let Some(m) = OLEAN_TRANSITIVE_ENV_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    clear_per_file_artifact_hash_memo();
    crate::lake_build::clear_worktree_auto_link_memo();
    crate::lake_build::clear_olean_interface_memo();
}

/// Store positive `tag` for `project_dir` as a caller that entered in `window` computed it.
/// Errors are never memoized (positive-only memoization). Returns `false` when the window has been
/// superseded, i.e. another command or request reset the memo while this caller was reading input bytes.
pub(super) fn publish_lake_inputs_tag(project_dir: &Path, window: u64, tag: &Option<String>) -> bool {
    let memo = LAKE_INPUTS_TAG_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    let Ok(mut g) = memo.lock() else {
        return false;
    };
    if LAKE_INPUTS_TAG_MEMO_WINDOW.load(Ordering::SeqCst) != window {
        return false;
    }
    // Bounded: one entry per project directory seen, cleared at every window boundary.
    if g.len() >= 256 {
        g.clear();
    }
    g.insert(project_dir.to_path_buf(), (window, tag.clone()));
    true
}

/// Fallible version of [`project_lake_inputs_tag`]: returns `Err` when the workspace may declare
/// Lake file inputs (`input_dir` / `input_file`) or has an unparseable manifest/config, and either
/// [`resolve_project_config`] or [`workspace_lake_inputs_digest`] fails (for instance on an
/// unreadable input path, escaping symlink, non-regular file, or unsupported `filter` / field in a
/// root or dependency package). Top-level commands call this to fail closed before consulting any
/// content-addressed or `/dev/shm` cache.
pub(crate) fn try_project_lake_inputs_tag(project_dir: &Path) -> Result<Option<String>> {
    if project_dir.as_os_str().is_empty() {
        return Ok(None);
    }
    let memo = LAKE_INPUTS_TAG_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    // Read *before* any input byte is, and re-checked by `publish_lake_inputs_tag` afterwards.
    let window = LAKE_INPUTS_TAG_MEMO_WINDOW.load(Ordering::SeqCst);
    if let Ok(g) = memo.lock() {
        if let Some((w, hit)) = g.get(project_dir) {
            if *w == window {
                return Ok(hit.clone());
            }
        }
    }
    let tag = if workspace_may_declare_lake_inputs(project_dir) {
        let cfg = resolve_project_config(project_dir)?;
        let digest = workspace_lake_inputs_digest(&cfg)?;
        lake_inputs_tag_from_digest(&digest)
    } else {
        None
    };
    let _ = publish_lake_inputs_tag(project_dir, window, &tag);
    Ok(tag)
}

pub(crate) fn project_lake_inputs_tag(project_dir: &Path) -> Option<String> {
    match try_project_lake_inputs_tag(project_dir) {
        Ok(tag) => tag,
        // Never emit a deterministic tag for an unresolvable or unsupported workspace: two runs
        // with different underlying input bytes would produce the same error string and collide on
        // every shard, split, and zygote cache key. Each call gets a fresh unrepeatable nonce.
        Err(e) => Some(fresh_unresolved_lake_inputs_tag(&e.to_string())),
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct ShmSourceHygieneEntry {
    pub(super) stat: crate::zygote::OleanFileStatSig,
    pub(super) hygiene: splitter::HygieneReport,
    #[serde(default)]
    pub(super) epoch: String,
}

pub(crate) fn load_source_analysis_cached(
    src_path: &Path,
) -> Result<std::sync::Arc<CachedSourceAnalysis>> {
    let window = current_memo_window();
    let cur_stat = path_regular_stat_sig_nofollow(src_path).ok_or_else(|| {
        anyhow::anyhow!(
            "Source `{}` is missing or not a regular file",
            src_path.display()
        )
    })?;
    let canon_bytes_opt = canon_artifact_path_bytes(src_path);
    let allow_shm = std::cell::LazyCell::new(|| !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(src_path));
    let now_ns = crate::zygote::wall_clock_ns();
    let shm_file_opt = if let Some(ref canon_bytes) = canon_bytes_opt {
        if crate::zygote::dev_records_subsecond_timestamps(&cur_stat) {
            let memo = SOURCE_ANALYSIS_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
            if let Ok(g) = memo.lock() {
                if let Some((w, cached)) = g.get(canon_bytes) {
                    if *w == window && cached.stat == cur_stat {
                        return Ok(std::sync::Arc::clone(cached));
                    }
                }
            }
            let key = blake3::hash(canon_bytes).to_hex().to_string();
            let file_name = format!("sa_{}.json", &key[..28]);
            if *allow_shm && olean_stat_sig_trusted_at(&cur_stat, now_ns) {
                if let Some(bytes) = crate::shm_cache::read_verified_private_shm_file(
                    SHM_SRC_ANALYSIS_NAMESPACE,
                    &file_name,
                ) {
                    if let Ok(entry) = serde_json::from_slice::<CachedSourceAnalysis>(&bytes) {
                        let sample_ok = if cur_stat.size > 65536 {
                            entry.sample_key.is_some()
                                && compute_single_file_sample_key_nofollow(src_path, cur_stat.size)
                                    == entry.sample_key
                        } else {
                            true
                        };
                        if entry.epoch == crate::TURBO_LEAN_BUILD_EPOCH
                            && entry.canon_path_bytes == *canon_bytes
                            && entry.stat == cur_stat
                            && sample_ok
                        {
                            let arc = std::sync::Arc::new(entry);
                            if let Ok(mut g) = memo.lock() {
                                if current_memo_window() == window {
                                    if g.len() >= 16_384 {
                                        g.clear();
                                    }
                                    g.insert(canon_bytes.clone(), (window, std::sync::Arc::clone(&arc)));
                                }
                            }
                            let hyg_memo = SOURCE_HYGIENE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                            if let Ok(mut hg) = hyg_memo.lock() {
                                if current_memo_window() == window {
                                    if hg.len() >= 65_536 {
                                        hg.clear();
                                    }
                                    hg.insert(canon_bytes.clone(), (window, cur_stat, arc.hygiene.clone()));
                                }
                            }
                            return Ok(arc);
                        }
                    }
                }
            }
            Some(file_name)
        } else {
            None
        }
    } else {
        None
    };

    let read_started_ns = crate::zygote::wall_clock_ns();
    let (fd_pre, raw_bytes, fd_post) = read_regular_file_bound_stat(src_path)?;
    let b3 = *blake3::hash(&raw_bytes).as_bytes();
    let sample_key = (raw_bytes.len() > 65536)
        .then(|| compute_single_file_sample_key_bytes(&raw_bytes));
    let src = String::from_utf8(raw_bytes)
        .map_err(|e| anyhow::anyhow!("Invalid UTF-8 in `{}`: {e}", src_path.display()))?;
    let lake_text_hash = lake_hash_text(&src);
    let header = parse_header_info(&src);
    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(&src));
    let csimp_decls = crate::lake_build::scrape_raw_csimp_decls(&src);
    let root_runtime_flags = splitter::scan_raw_root_runtime_replacement_flags(&src);
    let elab_host_effects_allow_pure_macros =
        splitter::source_may_execute_elab_host_effects(&src, false);
    let elab_host_effects_reject_pure_macros =
        splitter::source_may_execute_elab_host_effects(&src, true);
    let reads_host_state = splitter::source_may_read_host_state(&src);
    let pinned_reads_host_state = splitter::pinned_dep_source_may_read_host_state(&src);
    let uses_include_str = source_uses_include_str(&src);
    let b3_hex = blake3::Hash::from(b3).to_hex().to_string();
    let (public_export_digest, private_body_digest) =
        compute_module_source_split_digests(&src, &header, &b3_hex);

    let entry = CachedSourceAnalysis {
        canon_path_bytes: canon_bytes_opt.clone().unwrap_or_default(),
        stat: fd_post,
        blake3: b3,
        lake_text_hash,
        header,
        hygiene,
        csimp_decls,
        root_runtime_flags,
        elab_host_effects_allow_pure_macros,
        elab_host_effects_reject_pure_macros,
        reads_host_state,
        pinned_reads_host_state,
        uses_include_str,
        public_export_digest,
        private_body_digest,
        sample_key,
        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
    };
    let arc = std::sync::Arc::new(entry);
    if let Some(post_st) = path_regular_stat_sig_nofollow(src_path) {
        if fd_pre == fd_post
            && fd_pre == cur_stat
            && post_st == fd_post
            && olean_stat_sig_trusted_at(&post_st, read_started_ns)
        {
            if let Some(canon_bytes) = canon_bytes_opt {
                let memo = SOURCE_ANALYSIS_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut g) = memo.lock() {
                    if current_memo_window() == window {
                        if g.len() >= 16_384 {
                            g.clear();
                        }
                        g.insert(canon_bytes.clone(), (window, std::sync::Arc::clone(&arc)));
                    }
                }
                let hyg_memo = SOURCE_HYGIENE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut hg) = hyg_memo.lock() {
                    if current_memo_window() == window {
                        if hg.len() >= 65_536 {
                            hg.clear();
                        }
                        hg.insert(canon_bytes, (window, post_st, arc.hygiene.clone()));
                    }
                }
            }
            if *allow_shm {
                if let Some(file_name) = shm_file_opt {
                    if let Ok(bytes) = serde_json::to_vec(&*arc) {
                        let _ = crate::shm_cache::write_verified_private_shm_file(
                            SHM_SRC_ANALYSIS_NAMESPACE,
                            &file_name,
                            &bytes,
                        );
                    }
                }
            }
        }
    }
    Ok(arc)
}

pub(crate) fn load_source_hygiene_cached(src_path: &Path) -> Result<splitter::HygieneReport> {
    let window = current_memo_window();
    let cur_stat = path_regular_stat_sig_nofollow(src_path);
    let canon_bytes_opt = cur_stat.and_then(|_| canon_artifact_path_bytes(src_path));
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(src_path);
    let cache_file_name = if let (Some(st), Some(ref canon_bytes)) = (cur_stat, &canon_bytes_opt) {
        if crate::zygote::dev_records_subsecond_timestamps(&st) {
            let memo = SOURCE_HYGIENE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
            if let Ok(g) = memo.lock() {
                if let Some((w, cached_st, hyg)) = g.get(canon_bytes) {
                    if *w == window && *cached_st == st {
                        return Ok(hyg.clone());
                    }
                }
            }
            let key = blake3::hash(src_path.to_string_lossy().as_bytes())
                .to_hex()
                .to_string();
            let file_name = format!("sh_{}.json", &key[..28]);
            if allow_shm {
                if let Some(bytes) =
                    crate::shm_cache::read_verified_private_shm_file("src_hygiene_v2", &file_name)
                {
                    if let Ok(entry) = serde_json::from_slice::<ShmSourceHygieneEntry>(&bytes) {
                        if entry.epoch == crate::TURBO_LEAN_BUILD_EPOCH && entry.stat == st {
                            if let Ok(mut g) = memo.lock() {
                                if current_memo_window() == window {
                                    if g.len() >= 65_536 {
                                        g.clear();
                                    }
                                    g.insert(
                                        canon_bytes.clone(),
                                        (window, st, entry.hygiene.clone()),
                                    );
                                }
                            }
                            return Ok(entry.hygiene);
                        }
                    }
                }
            }
            Some(file_name)
        } else {
            None
        }
    } else {
        None
    };
    let read_started_ns = crate::zygote::wall_clock_ns();
    let (src_holder, fd_stable, fd_post_opt) =
        if let Some((src_arc, _, _)) = crate::lake_build::read_source_text_blake3_and_header_cached(src_path) {
            let post = path_regular_stat_sig_nofollow(src_path);
            let stable = cur_stat.is_some() && post == cur_stat;
            (src_arc, stable, post)
        } else {
            let (fd_pre, raw_bytes, fd_post) = read_regular_file_bound_stat(src_path)?;
            let src = String::from_utf8(raw_bytes)
                .map_err(|e| anyhow::anyhow!("Invalid UTF-8 in `{}`: {e}", src_path.display()))?;
            let post = path_regular_stat_sig_nofollow(src_path);
            let stable = fd_pre == fd_post && Some(fd_pre) == cur_stat && post == Some(fd_post);
            (std::sync::Arc::from(src), stable, post)
        };
    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(src_holder.as_ref()));
    if let Some(post_st) = fd_post_opt {
        if fd_stable && olean_stat_sig_trusted_at(&post_st, read_started_ns) {
            if let Some(canon_bytes) = canon_bytes_opt {
                let memo = SOURCE_HYGIENE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut g) = memo.lock() {
                    if current_memo_window() == window {
                        if g.len() >= 65_536 {
                            g.clear();
                        }
                        g.insert(canon_bytes, (window, post_st, hygiene.clone()));
                    }
                }
            }
            if allow_shm {
                if let Some(file_name) = cache_file_name {
                    let entry = ShmSourceHygieneEntry {
                        stat: post_st,
                        hygiene: hygiene.clone(),
                        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                    };
                    if let Ok(bytes) = serde_json::to_vec(&entry) {
                        let _ = crate::shm_cache::write_verified_private_shm_file(
                            "src_hygiene_v2",
                            &file_name,
                            &bytes,
                        );
                    }
                }
            }
        }
    }
    Ok(hygiene)
}

/// Compute BLAKE3 digest of on-disk `.olean` + `.ilean` bytes (plus `module` companion `.olean.server`
/// / `.olean.private` when present) under a read-only shared package publication flock (never creating
/// `.lake/build/.turbo_publish.lock` inside external/opted-out worktrees), failing closed if
/// `.olean` is missing, unreadable, or non-regular, and binding `.ilean` presence + bytes (`1` + hash
/// when present, `0` when absent).
#[allow(clippy::type_complexity)]
pub(crate) fn compute_replayed_olean_ilean_digest(olean_path: &Path) -> Result<String> {
    let ilean_path = olean_path.with_extension("ilean");
    let srv_path = olean_path.with_extension("olean.server");
    let priv_path = olean_path.with_extension("olean.private");
    let specs = [
        ("olean", olean_path.to_path_buf(), true),
        ("ilean", ilean_path, false),
        ("srv", srv_path, false),
        ("priv", priv_path, false),
    ];
    let (hashes, _) = resolve_artifact_bundle_hashes(
        olean_path,
        &specs,
        true,
        true,
        true,
        None,
        true,
        artifact_hash_shm_allowed(),
    )?;
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-replayed-olean-ilean-v1\n");
    for ((tag, _, _), hash_opt) in specs.iter().zip(hashes.iter()) {
        if let Some(raw_hash) = hash_opt {
            h.update(&[1u8]);
            update_lp(&mut h, tag.as_bytes(), raw_hash);
        } else {
            h.update(&[0u8]);
            update_lp(&mut h, tag.as_bytes(), b"");
        }
    }
    Ok(h.finalize().to_hex().to_string())
}

/// Whether the replay walks' per-file artifact hashes may use the shm cache on this thread.
pub(crate) fn artifact_hash_shm_allowed() -> bool {
    !crate::shm_cache::is_untrusted_shm_bypass_active()
}

pub(crate) fn read_olean_binary_imports_cached(
    olean_path: &Path,
) -> Result<(Vec<ParsedImport>, bool)> {
    let entry = hash_single_artifact_file_cached(olean_path, true, artifact_hash_shm_allowed())
    .with_context(|| {
        format!(
            "Failed to read `.olean` `{}` for binary import header",
            olean_path.display()
        )
    })?;
    entry.olean_imports.ok_or_else(|| {
        anyhow::anyhow!(
            "Failed to parse binary `.olean` header of `{}`: fail-closed",
            olean_path.display()
        )
    })
}

pub(crate) fn project_disallowed_replay_store_roots(cfg: &ProjectConfig) -> Vec<PathBuf> {
    let mut roots = Vec::with_capacity(1 + cfg.dep_pkgs.len() + cfg.manifest_packages.len());
    roots.push(cfg.root_pkg.pkg_root.clone());
    for dp in &cfg.dep_pkgs {
        roots.push(dp.pkg_root.clone());
    }
    for mp in &cfg.manifest_packages {
        roots.push(mp.dir.clone());
    }
    roots
}

/// Compute the deterministic transitive binary import environment digest for `olean_path` along
/// `lean_path_env` (plus `cfg.toolchain_lib_lean`), binding every reachable non-toolchain `.olean`
/// (with `.ilean`/companion files via `compute_replayed_olean_ilean_digest`) and marking verified
/// toolchain modules by `(module_name, cfg.lean_githash)` while failing closed (`Err`) if any
/// binary import is unresolvable or unreadable. Because every imported non-toolchain artifact's
/// full content digest is folded into `environment_digest`, modifying a child module's interface
/// immediately invalidates the parent module's replay authority even when the parent `.olean` bytes
/// were left untouched on disk.
#[cfg(test)]
pub(crate) fn is_root_project_olean_path(cfg: &ProjectConfig, olean_path: &Path) -> bool {
    let canon_olean = olean_path
        .canonicalize()
        .unwrap_or_else(|_| olean_path.to_path_buf());
    let canon_root_lib = {
        let p = cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir);
        canonicalize_dir_cached(&p).unwrap_or(p)
    };
    let canon_root_pkg = canonicalize_dir_cached(&cfg.root_pkg.pkg_root)
        .unwrap_or_else(|| cfg.root_pkg.pkg_root.clone());
    let canon_packages = {
        let p = cfg.root_pkg.pkg_root.join(&cfg.root_pkg.packages_dir);
        canonicalize_dir_cached(&p).unwrap_or(p)
    };
    canon_olean.starts_with(&canon_root_lib)
        || (canon_olean.starts_with(&canon_root_pkg) && !canon_olean.starts_with(&canon_packages))
}

#[cfg(test)]
#[allow(clippy::type_complexity)]
pub(super) fn resolve_olean_import_closure_cached_with_stat_memo(
    cfg: &ProjectConfig,
    dirs: &[PathBuf],
    lean_path_env: &str,
    olean_path: &Path,
    stat_memo: &mut HashMap<PathBuf, FileStatFingerprint>,
    path_memo: &mut HashMap<String, PathBuf>,
    valid_closures: &mut HashSet<PathBuf>,
) -> Result<(
    Arc<Vec<(PathBuf, FileStatFingerprint)>>,
    Arc<BTreeSet<String>>,
    Arc<BTreeMap<String, String>>,
)> {
    let window = current_memo_window();
    let closure_memo = OLEAN_IMPORT_CLOSURE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    let ckey = (
        cfg.lean_githash.clone(),
        lean_path_env.to_string(),
        olean_path.to_path_buf(),
    );
    if let Ok(g) = closure_memo.lock() {
        if let Some(entry) = g.get(&ckey) {
            if entry.window == window
                && (valid_closures.contains(olean_path)
                    || closure_entry_stats_valid(entry, window, stat_memo))
            {
                valid_closures.insert(olean_path.to_path_buf());
                return Ok((
                    entry.tracked_stats.clone(),
                    entry.resolved_tc.clone(),
                    entry.resolved_non_tc.clone(),
                ));
            }
        }
    }
    enum ClosureFrame {
        Enter(PathBuf),
        Exit(PathBuf, Vec<(String, PathBuf, Option<String>)>),
    }
    let mut stack = vec![ClosureFrame::Enter(olean_path.to_path_buf())];
    let mut visiting: HashSet<PathBuf> = HashSet::new();
    while let Some(frame) = stack.pop() {
        match frame {
            ClosureFrame::Enter(cur_path) => {
                let cur_ckey = (
                    cfg.lean_githash.clone(),
                    lean_path_env.to_string(),
                    cur_path.clone(),
                );
                if let Ok(g) = closure_memo.lock() {
                    if let Some(entry) = g.get(&cur_ckey) {
                        if entry.window == window
                            && (valid_closures.contains(&cur_path)
                                || closure_entry_stats_valid(entry, window, stat_memo))
                        {
                            valid_closures.insert(cur_path);
                            continue;
                        }
                    }
                }
                if !visiting.insert(cur_path.clone()) {
                    continue;
                }
                let (imps, _) = read_olean_binary_imports_cached(&cur_path).with_context(|| {
                    format!(
                        "Failed to parse binary `.olean` header of `{}`: fail-closed",
                        cur_path.display()
                    )
                })?;
                let mut direct: Vec<(String, PathBuf, Option<String>)> =
                    Vec::with_capacity(imps.len());
                let mut children_to_visit: Vec<PathBuf> = Vec::new();
                for imp in imps {
                    let m = imp.module;
                    let path = if let Some(cached_p) = path_memo.get(&m) {
                        cached_p.clone()
                    } else {
                        let resolved = resolve_olean_along_search_dirs(dirs, &m).ok_or_else(
                            || {
                                anyhow::anyhow!(
                                    "Unresolvable binary import `{}` required by `{}` along LEAN_PATH: fail-closed",
                                    m,
                                    cur_path.display()
                                )
                            },
                        )?;
                        path_memo.insert(m.clone(), resolved.clone());
                        resolved
                    };
                    if is_verified_toolchain_olean_file(
                        &cfg.toolchain_lib_lean,
                        Some(&cfg.lean_githash),
                        &path,
                    ) {
                        direct.push((m, path, None));
                        continue;
                    }
                    let dep_dig = compute_replayed_olean_ilean_digest(&path)?;
                    children_to_visit.push(path.clone());
                    direct.push((m, path, Some(dep_dig)));
                }
                stack.push(ClosureFrame::Exit(cur_path, direct));
                for ch in children_to_visit.into_iter().rev() {
                    stack.push(ClosureFrame::Enter(ch));
                }
            }
            ClosureFrame::Exit(cur_path, direct) => {
                visiting.remove(&cur_path);
                let mut stats_map: BTreeMap<PathBuf, FileStatFingerprint> = BTreeMap::new();
                let cur_st = *stat_memo
                    .entry(cur_path.clone())
                    .or_insert_with(|| path_stat_fingerprint(&cur_path));
                stats_map.insert(cur_path.clone(), cur_st);
                let mut tc_set: BTreeSet<String> = BTreeSet::new();
                let mut non_tc_map: BTreeMap<String, String> = BTreeMap::new();
                for (m, path, dep_dig_opt) in direct {
                    match dep_dig_opt {
                        None => {
                            tc_set.insert(m);
                        }
                        Some(dep_dig) => {
                            for comp in [
                                path.clone(),
                                path.with_extension("ilean"),
                                path.with_extension("olean.server"),
                                path.with_extension("olean.private"),
                            ] {
                                let st = *stat_memo
                                    .entry(comp.clone())
                                    .or_insert_with(|| path_stat_fingerprint(&comp));
                                stats_map.insert(comp, st);
                            }
                            non_tc_map.insert(m, dep_dig);
                            let ch_ckey =
                                (cfg.lean_githash.clone(), lean_path_env.to_string(), path);
                            if let Ok(g) = closure_memo.lock() {
                                if let Some(ch_entry) = g.get(&ch_ckey) {
                                    if ch_entry.window == window {
                                        for (p, st) in ch_entry.tracked_stats.iter() {
                                            stats_map.entry(p.clone()).or_insert(*st);
                                        }
                                        for tm in ch_entry.resolved_tc.iter() {
                                            tc_set.insert(tm.clone());
                                        }
                                        for (dm, dd) in ch_entry.resolved_non_tc.iter() {
                                            non_tc_map
                                                .entry(dm.clone())
                                                .or_insert_with(|| dd.clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let tracked_vec: Vec<(PathBuf, FileStatFingerprint)> =
                    stats_map.into_iter().collect();
                let entry = OleanImportClosureEntry {
                    window,
                    tracked_stats: Arc::new(tracked_vec),
                    resolved_tc: Arc::new(tc_set),
                    resolved_non_tc: Arc::new(non_tc_map),
                };
                if let Ok(mut g) = closure_memo.lock() {
                    if current_memo_window() == window {
                        if g.len() >= 16384 {
                            g.clear();
                            valid_closures.clear();
                        }
                        let cur_ckey = (
                            cfg.lean_githash.clone(),
                            lean_path_env.to_string(),
                            cur_path.clone(),
                        );
                        g.insert(cur_ckey, entry);
                        valid_closures.insert(cur_path);
                    }
                }
            }
        }
    }
    if let Ok(g) = closure_memo.lock() {
        if let Some(entry) = g.get(&ckey) {
            if entry.window == window {
                return Ok((
                    entry.tracked_stats.clone(),
                    entry.resolved_tc.clone(),
                    entry.resolved_non_tc.clone(),
                ));
            }
        }
    }
    anyhow::bail!(
        "Failed to memoize binary import closure for `{}`: fail-closed",
        olean_path.display()
    )
}

/// Per-node replay memo (#835): only the node's *direct* imports plus a reachability bitset over
/// node ids. Transitive closures are assembled on demand from the set bits, so memory is
/// O(edges + nodes^2/8 bytes) instead of one owned copy of every closure per DAG node.
pub(super) struct NodeMeta {
    /// Strictly increasing per memoized node; a closure is consistent only while no node it
    /// reaches carries a newer generation than its own (see `replay_closure_of`).
    pub(super) generation: u64,
    /// Set once the entry's resolution and replay digests have been re-verified; afterwards only
    /// the stat signatures of its reach are re-checked (see `closure_memo_is_fresh`).
    pub(super) digests_verified: std::cell::Cell<bool>,
    /// Bit `i` is set iff node `i` is this node or a non-toolchain `.olean` it imports transitively.
    pub(super) reach_bits: Vec<u64>,
    pub(super) direct_resolved: Vec<(String, PathBuf)>,
    pub(super) direct_tc: Vec<String>,
    pub(super) direct_non_tc: Vec<(String, PathBuf, String)>,
}

/// Transitive closure of one memoized node, borrowed from `node_meta`: `reach` ascending, module
/// lists sorted and deduplicated by module name (the order the env digest binds).
#[derive(Default)]
pub(super) struct ReplayClosure<'a> {
    pub(super) reach: Vec<usize>,
    pub(super) resolved_mods: Vec<&'a (String, PathBuf)>,
    pub(super) tc_mods: Vec<&'a str>,
    pub(super) non_tc_mods: Vec<&'a (String, PathBuf, String)>,
}

pub(super) fn reach_bit_ids(bits: &[u64]) -> impl Iterator<Item = usize> + '_ {
    bits.iter().enumerate().flat_map(|(w, &word)| {
        let mut rest = word;
        std::iter::from_fn(move || {
            (rest != 0).then(|| {
                let bit = rest.trailing_zeros() as usize;
                rest &= rest - 1;
                w * 64 + bit
            })
        })
    })
}

/// Reach bitset of `uid`: itself plus the union of its children's reach bitsets.
pub(super) fn merge_reach_bits<'a>(
    uid: usize,
    children: impl Iterator<Item = &'a [u64]>,
) -> Vec<u64> {
    let mut bits = vec![0u64; uid / 64 + 1];
    bits[uid / 64] |= 1 << (uid % 64);
    for child in children {
        if child.len() > bits.len() {
            bits.resize(child.len(), 0);
        }
        for (dst, src) in bits.iter_mut().zip(child) {
            *dst |= *src;
        }
    }
    bits
}

/// Closure of `root`, or `None` when any reached node is missing or was re-memoized after `root`
/// (then the caller must recompute: fail closed instead of mixing metadata generations).
pub(super) fn replay_closure_of(
    node_meta: &[Option<NodeMeta>],
    root: usize,
) -> Option<ReplayClosure<'_>> {
    let entry = node_meta.get(root)?.as_ref()?;
    let mut closure = ReplayClosure {
        reach: reach_bit_ids(&entry.reach_bits).collect(),
        ..Default::default()
    };
    for &nid in &closure.reach {
        let meta = node_meta.get(nid)?.as_ref()?;
        if meta.generation > entry.generation {
            return None;
        }
        closure.resolved_mods.extend(meta.direct_resolved.iter());
        closure
            .tc_mods
            .extend(meta.direct_tc.iter().map(String::as_str));
        closure.non_tc_mods.extend(meta.direct_non_tc.iter());
    }
    closure.resolved_mods.sort_unstable();
    closure.resolved_mods.dedup_by(|a, b| a.0 == b.0);
    closure.tc_mods.sort_unstable();
    closure.tc_mods.dedup();
    closure.non_tc_mods.sort_unstable();
    closure.non_tc_mods.dedup_by(|a, b| a.0 == b.0);
    Some(closure)
}

/// `turbo-lean-olean-transitive-env-v1` digest over a closure's sorted module lists.
pub(super) fn transitive_env_digest(
    githash: &str,
    policy_dig: &str,
    closure: &ReplayClosure<'_>,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-olean-transitive-env-v1\n");
    update_lp(&mut h, b"githash", githash.as_bytes());
    if !policy_dig.is_empty() {
        update_lp(&mut h, b"kernel_policy", policy_dig.as_bytes());
    }
    h.update(&(closure.tc_mods.len() as u64).to_le_bytes());
    for tc_m in &closure.tc_mods {
        update_lp(&mut h, b"tc", tc_m.as_bytes());
    }
    h.update(&(closure.non_tc_mods.len() as u64).to_le_bytes());
    for (dep_m, _, dep_dig) in &closure.non_tc_mods {
        update_lp(&mut h, b"dep_mod", dep_m.as_bytes());
        update_lp(&mut h, b"dep_dig", dep_dig.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

/// Every 1024th call, fail closed when this process's private RSS exceeds `TURBO_LEAN_MAX_MEMORY_MB`
/// (#835/#794): a clear error instead of a silent kernel OOM-kill of the host process.
pub(crate) fn host_rss_guard(tick: &mut u32, what: &str) -> Result<()> {
    *tick = tick.wrapping_add(1);
    if *tick % 1024 != 0 {
        return Ok(());
    }
    let Some(budget_mb) = std::env::var("TURBO_LEAN_MAX_MEMORY_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
    else {
        return Ok(());
    };
    let rss_mb = crate::zygote::measure_private_rss_mb(std::process::id());
    anyhow::ensure!(
        rss_mb <= budget_mb,
        "turbo-lean host process reached {rss_mb} MiB private RSS during {what}, above `--max-memory-mb {budget_mb}` (`TURBO_LEAN_MAX_MEMORY_MB`): aborting before the kernel OOM-kills it. Raise `--max-memory-mb`, or narrow the build/check to fewer modules"
    );
    Ok(())
}

#[cfg(test)]
mod replay_closure_tests {
    use super::*;

    /// 2,500-node dense diamond DAG (#835): node `i` imports `i+1..=i+3` plus one toolchain
    /// module. Closures built from reach bitsets must hash exactly like a reference walk that
    /// recomputes each closure from scratch with the pre-#835 sort/dedup/digest encoding.
    #[test]
    fn dense_diamond_closure_digests_match_reference_walk_with_bounded_heap() {
        const N: usize = 2500;
        let name = |i: usize| format!("Dep.M{i:04}");
        let path =
            |i: usize| PathBuf::from(format!("/pkgs/dep/.lake/build/lib/lean/Dep/M{i:04}.olean"));
        let children = |i: usize| (i + 1..=(i + 3).min(N - 1)).filter(move |&c| c != i);
        let mut meta: Vec<Option<NodeMeta>> = (0..N).map(|_| None).collect();
        for (generation, uid) in (0..N).rev().enumerate() {
            let tc = format!("Init.T{}", uid % 7);
            let mut direct_resolved = vec![(tc.clone(), PathBuf::from(format!("/tc/{tc}.olean")))];
            let mut direct_non_tc = Vec::new();
            for c in children(uid) {
                direct_resolved.push((name(c), path(c)));
                direct_non_tc.push((name(c), path(c), format!("dig{c}")));
            }
            let reach_bits = merge_reach_bits(
                uid,
                children(uid).map(|c| meta[c].as_ref().unwrap().reach_bits.as_slice()),
            );
            meta[uid] = Some(NodeMeta {
                generation: generation as u64 + 1,
                digests_verified: std::cell::Cell::new(true),
                reach_bits,
                direct_resolved,
                direct_tc: vec![tc],
                direct_non_tc,
            });
        }
        let reference = |root: usize, policy: &str| -> (Vec<usize>, String) {
            let mut seen = vec![false; N];
            let mut stack = vec![root];
            let (mut tc, mut non_tc) = (Vec::new(), Vec::new());
            while let Some(u) = stack.pop() {
                if std::mem::replace(&mut seen[u], true) {
                    continue;
                }
                tc.push(format!("Init.T{}", u % 7));
                for c in children(u) {
                    non_tc.push((name(c), format!("dig{c}")));
                    stack.push(c);
                }
            }
            tc.sort_unstable();
            tc.dedup();
            non_tc.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            non_tc.dedup_by(|a, b| a.0 == b.0);
            let mut h = blake3::Hasher::new();
            h.update(b"turbo-lean-olean-transitive-env-v1\n");
            update_lp(&mut h, b"githash", b"abc123");
            if !policy.is_empty() {
                update_lp(&mut h, b"kernel_policy", policy.as_bytes());
            }
            h.update(&(tc.len() as u64).to_le_bytes());
            for m in &tc {
                update_lp(&mut h, b"tc", m.as_bytes());
            }
            h.update(&(non_tc.len() as u64).to_le_bytes());
            for (m, d) in &non_tc {
                update_lp(&mut h, b"dep_mod", m.as_bytes());
                update_lp(&mut h, b"dep_dig", d.as_bytes());
            }
            let reach = (0..N).filter(|&i| seen[i]).collect();
            (reach, h.finalize().to_hex().to_string())
        };
        for root in (0..N).step_by(97).chain([N - 1, N - 2, N - 3]) {
            let closure = replay_closure_of(&meta, root).unwrap();
            for policy in ["", "policy-digest"] {
                let (reach, digest) = reference(root, policy);
                assert_eq!(closure.reach, reach, "reach of node {root}");
                assert_eq!(
                    transitive_env_digest("abc123", policy, &closure),
                    digest,
                    "node {root}"
                );
            }
            assert_eq!(closure.non_tc_mods.len(), N - 1 - root);
            assert_eq!(
                closure.resolved_mods.len(),
                closure.non_tc_mods.len() + closure.tc_mods.len()
            );
        }
        // O(N^2 / 8) bitset bytes and O(edges) direct entries, never a closure copy per node.
        let bitset_bytes: usize = meta.iter().flatten().map(|m| m.reach_bits.len() * 8).sum();
        assert!(
            bitset_bytes <= N * N.div_ceil(64) * 8,
            "{bitset_bytes} bitset bytes"
        );
        let direct_entries: usize = meta.iter().flatten().map(|m| m.direct_non_tc.len()).sum();
        assert_eq!(
            direct_entries,
            (0..N).map(|i| children(i).count()).sum::<usize>()
        );
        // A reached node re-memoized after its parent invalidates the parent's closure.
        meta[N - 1].as_mut().unwrap().generation = u64::MAX;
        assert!(replay_closure_of(&meta, 0).is_none());
    }

    /// Pseudo-random DAGs: bitset closures equal the pre-#835 per-node clone/sort/dedup memo.
    #[test]
    fn random_dag_closures_match_pre_835_clone_memo() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |m: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % m
        };
        const N: usize = 400;
        // Children have larger ids: memoized in reverse id order like a post-order walk.
        let kids: Vec<Vec<usize>> = (0..N)
            .map(|u| {
                (0..next(6))
                    .map(|_| u + 1 + next(N - u))
                    .filter(|&c| c < N)
                    .collect()
            })
            .collect();
        type Old = (Vec<usize>, Vec<String>, Vec<(String, PathBuf, String)>);
        let mut old: Vec<Option<Old>> = (0..N).map(|_| None).collect();
        let mut meta: Vec<Option<NodeMeta>> = (0..N).map(|_| None).collect();
        for (generation, uid) in (0..N).rev().enumerate() {
            let tc: Vec<String> = (0..next(3)).map(|_| format!("T{}", next(20))).collect();
            let dep = |c| {
                (
                    format!("D.M{c}"),
                    PathBuf::from(format!("/d/M{c}")),
                    format!("h{c}"),
                )
            };
            let non_tc: Vec<(String, PathBuf, String)> = kids[uid].iter().map(dep).collect();
            let (mut reach, mut tc_v, mut non_v) = (vec![uid], tc.clone(), non_tc.clone());
            for &c in &kids[uid] {
                let (r, t, n) = old[c].as_ref().unwrap();
                reach.extend_from_slice(r);
                tc_v.extend(t.iter().cloned());
                non_v.extend(n.iter().cloned());
            }
            reach.sort_unstable();
            reach.dedup();
            tc_v.sort_unstable();
            tc_v.dedup();
            non_v.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            non_v.dedup_by(|a, b| a.0 == b.0);
            old[uid] = Some((reach, tc_v, non_v));
            let bits = kids[uid]
                .iter()
                .map(|&c| meta[c].as_ref().unwrap().reach_bits.as_slice());
            let reach_bits = merge_reach_bits(uid, bits);
            meta[uid] = Some(NodeMeta {
                generation: generation as u64 + 1,
                digests_verified: std::cell::Cell::new(true),
                reach_bits,
                direct_resolved: Vec::new(),
                direct_tc: tc,
                direct_non_tc: non_tc,
            });
        }
        for uid in 0..N {
            let (reach, tc, non_tc) = old[uid].as_ref().unwrap();
            let c = replay_closure_of(&meta, uid).unwrap();
            assert_eq!(&c.reach, reach);
            assert_eq!(c.tc_mods, tc.iter().map(String::as_str).collect::<Vec<_>>());
            assert_eq!(c.non_tc_mods, non_tc.iter().collect::<Vec<_>>());
        }
    }
}

#[derive(Clone)]
pub(crate) struct VerifiedFastStoreAuthority {
    pub(crate) artifact_digest: String,
    pub(super) reach_sigs: Vec<(PathBuf, crate::zygote::OleanFileStatSig)>,
    pub(super) resolved_mods: Vec<(String, PathBuf)>,
    pub(super) non_tc_mods: Vec<(PathBuf, String)>,
}

#[allow(clippy::type_complexity)]
pub(crate) struct ReplayLookupBatchCache {
    pub(super) path_memo: HashMap<String, PathBuf>,
    pub(super) env_memo: HashMap<(bool, PathBuf), (u64, String)>,
    pub(super) next_closure_gen: u64,
    pub(super) node_pool: Vec<PathBuf>,
    pub(super) node_ids: HashMap<PathBuf, usize>,
    pub(super) node_meta: Vec<Option<NodeMeta>>,
    pub(super) rss_tick: u32,
    pub(super) node_header_sigs: Vec<Option<crate::zygote::OleanFileStatSig>>,
    pub(super) batch_read_only: bool,
    /// Opt-in (`reuse_verified_closures`): a closure entry verified since the last
    /// `invalidate_memo` re-checks only the `.olean` stat signatures of its reach. Only for
    /// callers that re-verify full authority before accepting a module (the native module
    /// builder, through `verify_fast_store_authority`): the shortcut does not see companion
    /// files (`.ilean`, `.olean.server`, `.olean.private`) or a new `.olean` shadowing one along
    /// LEAN_PATH.
    pub(super) reuse_verified_closures: bool,
    pub(super) batch_resolved_memo: HashMap<String, Option<PathBuf>>,
    pub(super) batch_digest_memo: HashMap<PathBuf, String>,
    /// Winning `findOLean` directory for a package root, valid only while that directory still
    /// contains `<pkg>/` or `<pkg>.olean`. A new shadowing directory is found by re-walking
    /// `dirs` when the recorded winner no longer qualifies.
    pub(super) pkg_search_root: HashMap<String, PathBuf>,
    /// Replay digests verified since the last `invalidate_memo`, keyed by the `.olean` stat
    /// signature they were read under. Shared across the batch so each non-toolchain dependency
    /// is hashed once instead of once per module that imports it. Cleared on artifact mutation.
    pub(super) verified_dep_digests:
        std::cell::RefCell<HashMap<PathBuf, (crate::zygote::OleanFileStatSig, String)>>,
    /// Artifact-set digest just computed for `path` in this batch, reused by the post-check of
    /// the same `audit_fast_store_hit` only while the file's stat signature is unchanged.
    pub(super) fresh_artifact_digest: std::cell::RefCell<
        Option<(PathBuf, bool, crate::zygote::OleanFileStatSig, String)>,
    >,
    pub(super) verified_tc_paths: HashMap<PathBuf, crate::zygote::OleanFileStatSig>,
    pub(super) dirs: Vec<PathBuf>,
    pub(super) disallowed_roots: Vec<PathBuf>,
    pub(super) store_outside_disallowed: bool,
    pub(super) replay_hmac_key: Option<[u8; 32]>,
    pub(super) policy_dig: String,
    pub(super) canon_root_lib: PathBuf,
    pub(super) canon_extra_root_lib: Option<PathBuf>,
    pub(super) canon_root_pkg: PathBuf,
    pub(super) canon_packages: PathBuf,
}

impl ReplayLookupBatchCache {
    pub(crate) fn new(store: &TurboStore, cfg: &ProjectConfig, lean_path_env: &str) -> Self {
        Self::new_with_extra_root_lib(store, cfg, lean_path_env, None)
    }

    pub(crate) fn new_with_extra_root_lib(
        store: &TurboStore,
        cfg: &ProjectConfig,
        lean_path_env: &str,
        extra_root_lib: Option<&Path>,
    ) -> Self {
        store.reset_authority_snapshot();
        let dirs = olean_search_dirs(lean_path_env, &cfg.toolchain_lib_lean);
        let disallowed_roots = project_disallowed_replay_store_roots(cfg);
        let store_outside_disallowed = store.is_store_outside_disallowed_roots(&disallowed_roots);
        let replay_hmac_key = if store_outside_disallowed {
            store.load_verified_replay_hmac_key(&disallowed_roots)
        } else {
            None
        };
        let policy_dig = crate::splitter::current_policy_identity();
        let canon_root_lib = {
            let p = cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir);
            canonicalize_dir_cached(&p).unwrap_or(p)
        };
        let canon_root_pkg = canonicalize_dir_cached(&cfg.root_pkg.pkg_root)
            .unwrap_or_else(|| cfg.root_pkg.pkg_root.clone());
        let canon_packages = {
            let p = cfg.root_pkg.pkg_root.join(&cfg.root_pkg.packages_dir);
            canonicalize_dir_cached(&p).unwrap_or(p)
        };
        let canon_extra_root_lib = extra_root_lib
            .map(|p| canonicalize_dir_cached(p).unwrap_or_else(|| p.to_path_buf()));
        Self {
            path_memo: HashMap::new(),
            env_memo: HashMap::new(),
            next_closure_gen: 1,
            node_pool: Vec::new(),
            node_ids: HashMap::new(),
            node_meta: Vec::new(),
            rss_tick: 0,
            node_header_sigs: Vec::new(),
            batch_read_only: false,
            reuse_verified_closures: false,
            batch_resolved_memo: HashMap::new(),
            batch_digest_memo: HashMap::new(),
            pkg_search_root: HashMap::new(),
            verified_dep_digests: std::cell::RefCell::new(HashMap::new()),
            fresh_artifact_digest: std::cell::RefCell::new(None),
            verified_tc_paths: HashMap::new(),
            dirs,
            disallowed_roots,
            store_outside_disallowed,
            replay_hmac_key,
            policy_dig,
            canon_root_lib,
            canon_extra_root_lib,
            canon_root_pkg,
            canon_packages,
        }
    }

    /// Enable single-shot read-only batch mode (used exclusively by
    /// `ensure_imported_oleans_replayed_with_roots_and_axioms` for a single read-only loop over
    /// the imported cone with zero intervening disk mutations). Every module is freshly resolved,
    /// stat-checked, and digested on first encounter within this batch, eliminating O(|E|·|V|)
    /// redundant re-verification across the cone.
    /// See `reuse_verified_closures`.
    pub(crate) fn set_reuse_verified_closures(&mut self, v: bool) {
        self.reuse_verified_closures = v;
    }

    pub(crate) fn set_batch_read_only(&mut self, v: bool) {
        self.batch_read_only = v;
        if !v {
            self.batch_resolved_memo.clear();
            self.batch_digest_memo.clear();
        }
    }

    fn pkg_winner_still_holds(root: &Path, pkg: &str) -> bool {
        root.join(pkg).is_dir() || root.join(format!("{pkg}.olean")).is_file()
    }

    /// `findOLean` using a remembered winning directory. Does not update the memo: a stale winner
    /// that no longer holds `<pkg>/` or `<pkg>.olean` falls through to a full walk.
    fn resolve_module_along_dirs_memoized(&self, m: &str) -> Option<PathBuf> {
        let rel = module_name_to_rel_slash(m);
        let pkg = rel.split('/').next().unwrap_or_default();
        if pkg.is_empty() {
            return None;
        }
        if let Some(root) = self.pkg_search_root.get(pkg) {
            if Self::pkg_winner_still_holds(root, pkg) {
                let p = root.join(format!("{rel}.olean"));
                return p.is_file().then_some(p);
            }
        }
        resolve_olean_along_search_dirs(&self.dirs, m)
    }

    pub(super) fn resolve_module_along_dirs(&mut self, m: &str) -> Option<PathBuf> {
        let rel = module_name_to_rel_slash(m);
        let pkg = rel.split('/').next().unwrap_or_default();
        if pkg.is_empty() {
            return None;
        }
        if let Some(root) = self.pkg_search_root.get(pkg).cloned() {
            if Self::pkg_winner_still_holds(&root, pkg) {
                let p = root.join(format!("{rel}.olean"));
                return p.is_file().then_some(p);
            }
            self.pkg_search_root.remove(pkg);
        }
        let root = self
            .dirs
            .iter()
            .find(|d| Self::pkg_winner_still_holds(d, pkg))?
            .clone();
        self.pkg_search_root.insert(pkg.to_string(), root.clone());
        let p = root.join(format!("{rel}.olean"));
        p.is_file().then_some(p)
    }

    pub(super) fn resolve_module_along_dirs_cached(&mut self, m: &str) -> Option<PathBuf> {
        if self.batch_read_only {
            if let Some(hit) = self.batch_resolved_memo.get(m) {
                return hit.clone();
            }
            let res = resolve_olean_along_search_dirs(&self.dirs, m);
            self.batch_resolved_memo.insert(m.to_string(), res.clone());
            return res;
        }
        resolve_olean_along_search_dirs(&self.dirs, m)
    }

    pub(super) fn is_tc_olean_cached(&mut self, cfg: &ProjectConfig, path: &Path) -> bool {
        if let Some(&sig) = self.verified_tc_paths.get(path) {
            if self.batch_read_only {
                return true;
            }
            let now_ns = crate::zygote::wall_clock_ns();
            if olean_stat_sig_trusted_at(&sig, now_ns)
                && path_regular_stat_sig_nofollow(path) == Some(sig)
            {
                return true;
            }
            self.verified_tc_paths.remove(path);
        }
        if is_verified_toolchain_olean_file(
            &cfg.toolchain_lib_lean,
            Some(&cfg.lean_githash),
            path,
        ) {
            let now_ns = crate::zygote::wall_clock_ns();
            if let Some(sig) = path_regular_stat_sig_nofollow(path) {
                if self.batch_read_only || olean_stat_sig_trusted_at(&sig, now_ns) {
                    self.verified_tc_paths.insert(path.to_path_buf(), sig);
                }
            }
            return true;
        }
        false
    }

    pub(super) fn intern_node(&mut self, path: &Path) -> usize {
        if let Some(&id) = self.node_ids.get(path) {
            return id;
        }
        let id = self.node_pool.len();
        let owned = path.to_path_buf();
        self.node_pool.push(owned.clone());
        self.node_ids.insert(owned, id);
        self.node_meta.push(None);
        self.node_header_sigs.push(None);
        id
    }

    pub(super) fn replay_closure(&self, id: usize) -> Option<ReplayClosure<'_>> {
        replay_closure_of(&self.node_meta, id)
    }

    pub(super) fn closure_memo_is_fresh(&self, id: usize) -> bool {
        let Some(entry) = self.node_meta.get(id).and_then(Option::as_ref) else {
            return false;
        };
        if self.batch_read_only {
            return true;
        }
        for nid in reach_bit_ids(&entry.reach_bits) {
            let Some(expected_sig) = self.node_header_sigs[nid] else {
                return false;
            };
            if self.node_meta[nid]
                .as_ref()
                .is_none_or(|m| m.generation > entry.generation)
                || !crate::zygote::dev_records_subsecond_timestamps(&expected_sig)
                || path_olean_stat_sig(&self.node_pool[nid]) != Some(expected_sig)
            {
                return false;
            }
        }
        // With `reuse_verified_closures`: the entry's module resolution and replay digests were
        // computed (or re-verified) since the last `invalidate_memo`, which every artifact
        // mutation of this build calls, and every `.olean` of its reach still has the stat
        // signature it was read with (checked above).
        // Re-resolving and re-digesting the whole closure on every query made a fully cached
        // build quadratic in the dependency cone (minutes for a Mathlib project).
        if self.reuse_verified_closures && entry.digests_verified.get() {
            return true;
        }
        let Some(closure) = self.replay_closure(id) else {
            return false;
        };
        for (m, cached_p) in closure.resolved_mods {
            if self.resolve_module_along_dirs_memoized(m).as_ref() != Some(cached_p) {
                return false;
            }
        }
        for (_, dep_p, expected_dig) in closure.non_tc_mods {
            let Some(cur_dig) = self.verified_dep_digest(dep_p) else {
                return false;
            };
            if &cur_dig != expected_dig {
                return false;
            }
        }
        entry.digests_verified.set(true);
        true
    }

    pub(super) fn ensure_node_closure(&mut self, cfg: &ProjectConfig, olean_path: &Path) -> Result<usize> {
        let mut root_id = self.intern_node(olean_path);
        if self.node_meta[root_id].is_some() {
            if self.closure_memo_is_fresh(root_id) {
                return Ok(root_id);
            }
            self.invalidate_memo();
            root_id = self.intern_node(olean_path);
        }
        enum Frame {
            Enter(usize),
            Exit(
                usize,
                Vec<usize>,
                Vec<(String, PathBuf)>,
                Vec<String>,
                Vec<(String, PathBuf, String)>,
            ),
        }
        let mut stack = vec![Frame::Enter(root_id)];
        let mut visiting: HashSet<usize> = HashSet::new();
        let mut fresh_this_call: HashSet<usize> = HashSet::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(uid) => {
                    if self.node_meta[uid].is_some() {
                        if fresh_this_call.contains(&uid) || self.closure_memo_is_fresh(uid) {
                            fresh_this_call.insert(uid);
                            continue;
                        }
                        self.node_meta[uid] = None;
                        self.node_header_sigs[uid] = None;
                    }
                    // Every frame above an unfinished node's `Exit` descends from it, so meeting it
                    // again is a back-edge: a cyclic import graph has no topological closure
                    // (H-C3a-03). Only `Exit` memoizes a node, after all its children completed,
                    // so a failed walk leaves no partial closure behind for later reuse.
                    if !visiting.insert(uid) {
                        anyhow::bail!(
                            "Cyclic binary import closure: `{}` transitively imports itself: fail-closed",
                            self.node_pool[uid].display()
                        );
                    }
                    let cur_path = self.node_pool[uid].clone();
                    let pre_sig = path_olean_stat_sig(&cur_path);
                    let (imps, _) =
                        read_olean_binary_imports_cached(&cur_path).with_context(|| {
                            format!(
                                "Failed to parse binary `.olean` header of `{}`: fail-closed",
                                cur_path.display()
                            )
                        })?;
                    let post_sig = path_olean_stat_sig(&cur_path);
                    self.node_header_sigs[uid] = if pre_sig.is_some() && pre_sig == post_sig {
                        post_sig
                    } else {
                        None
                    };
                    let mut direct_resolved = Vec::with_capacity(imps.len());
                    let mut direct_tc = Vec::new();
                    let mut direct_non_tc = Vec::new();
                    let mut child_ids = Vec::new();
                    for imp in imps {
                        let m = imp.module;
                        let path = self.resolve_module_along_dirs_cached(&m).ok_or_else(|| {
                            anyhow::anyhow!(
                                "Unresolvable binary import `{}` required by `{}` along LEAN_PATH: fail-closed",
                                m,
                                cur_path.display()
                            )
                        })?;
                        self.path_memo.insert(m.clone(), path.clone());
                        direct_resolved.push((m.clone(), path.clone()));
                        if self.is_tc_olean_cached(cfg, &path) {
                            direct_tc.push(m);
                            continue;
                        }
                        let dep_dig = self.verified_dep_digest(&path).ok_or_else(|| {
                            anyhow::anyhow!(
                                "Failed to digest non-toolchain import `{}`: fail-closed",
                                path.display()
                            )
                        })?;
                        let cid = self.intern_node(&path);
                        child_ids.push(cid);
                        direct_non_tc.push((m, path, dep_dig));
                    }
                    let mut to_visit: Vec<usize> = Vec::new();
                    for &cid in &child_ids {
                        if fresh_this_call.contains(&cid) {
                            continue;
                        }
                        if self.closure_memo_is_fresh(cid) {
                            fresh_this_call.insert(cid);
                            continue;
                        }
                        to_visit.push(cid);
                    }
                    stack.push(Frame::Exit(
                        uid,
                        child_ids,
                        direct_resolved,
                        direct_tc,
                        direct_non_tc,
                    ));
                    for cid in to_visit.into_iter().rev() {
                        stack.push(Frame::Enter(cid));
                    }
                }
                Frame::Exit(uid, child_ids, direct_resolved, direct_tc, direct_non_tc) => {
                    visiting.remove(&uid);
                    if let Some(&cid) = child_ids.iter().find(|&&cid| self.node_meta[cid].is_none()) {
                        anyhow::bail!(
                            "Incomplete binary import closure: `{}` finished before its import `{}`: fail-closed",
                            self.node_pool[uid].display(),
                            self.node_pool[cid].display()
                        );
                    }
                    let reach_bits = merge_reach_bits(
                        uid,
                        child_ids
                            .iter()
                            .filter_map(|&cid| self.node_meta[cid].as_ref())
                            .map(|m| m.reach_bits.as_slice()),
                    );
                    let generation = self.next_closure_gen;
                    self.next_closure_gen += 1;
                    self.node_meta[uid] = Some(NodeMeta {
                        generation,
                        digests_verified: std::cell::Cell::new(true),
                        reach_bits,
                        direct_resolved,
                        direct_tc,
                        direct_non_tc,
                    });
                    fresh_this_call.insert(uid);
                    host_rss_guard(&mut self.rss_tick, "replay closure memoization")?;
                }
            }
        }
        Ok(root_id)
    }

    pub(super) fn is_root_olean(&self, olean_path: &Path) -> bool {
        if olean_path.starts_with(&self.canon_packages) {
            return false;
        }
        if olean_path.starts_with(&self.canon_root_lib) {
            return true;
        }
        if let Some(ref extra) = self.canon_extra_root_lib {
            if olean_path.starts_with(extra) {
                return true;
            }
        }
        let canon_olean = olean_path
            .canonicalize()
            .unwrap_or_else(|_| olean_path.to_path_buf());
        canon_olean.starts_with(&self.canon_root_lib)
            || self
                .canon_extra_root_lib
                .as_ref()
                .is_some_and(|extra| canon_olean.starts_with(extra))
            || (canon_olean.starts_with(&self.canon_root_pkg)
                && !canon_olean.starts_with(&self.canon_packages))
    }

    pub(crate) fn compute_env_digest_with_binds_policy(
        &mut self,
        cfg: &ProjectConfig,
        olean_path: &Path,
        binds_policy: bool,
    ) -> Result<String> {
        let (_, res) = self.compute_env_digest_and_root(cfg, olean_path, binds_policy)?;
        Ok(res)
    }

    pub(super) fn compute_env_digest_and_root(
        &mut self,
        cfg: &ProjectConfig,
        olean_path: &Path,
        binds_policy: bool,
    ) -> Result<(usize, String)> {
        let root_id = self.ensure_node_closure(cfg, olean_path)?;
        let Some(entry) = self.node_meta[root_id].as_ref() else {
            anyhow::bail!(
                "Failed to memoize binary import closure for `{}`: fail-closed",
                olean_path.display()
            );
        };
        let cur_gen = entry.generation;
        if let Some((hit_gen, hit)) = self.env_memo.get(&(binds_policy, olean_path.to_path_buf())) {
            if *hit_gen == cur_gen {
                return Ok((root_id, hit.clone()));
            }
        }
        let Some(closure) = self.replay_closure(root_id) else {
            anyhow::bail!(
                "Inconsistent binary import closure memo for `{}`: fail-closed",
                olean_path.display()
            );
        };
        let policy_dig = if binds_policy {
            self.policy_dig.as_str()
        } else {
            ""
        };
        let res = transitive_env_digest(&cfg.lean_githash, policy_dig, &closure);
        self.env_memo.insert(
            (binds_policy, olean_path.to_path_buf()),
            (cur_gen, res.clone()),
        );
        Ok((root_id, res))
    }

    pub(super) fn capture_verified_closure_authority(
        &self,
        root_id: usize,
        artifact_digest: String,
    ) -> Option<VerifiedFastStoreAuthority> {
        if !self.closure_memo_is_fresh(root_id) {
            return None;
        }
        let closure = self.replay_closure(root_id)?;
        let mut reach_sigs = Vec::with_capacity(closure.reach.len());
        for &nid in &closure.reach {
            let sig = self.node_header_sigs.get(nid).copied().flatten()?;
            reach_sigs.push((self.node_pool.get(nid)?.clone(), sig));
        }
        Some(VerifiedFastStoreAuthority {
            artifact_digest,
            reach_sigs,
            resolved_mods: closure.resolved_mods.into_iter().cloned().collect(),
            non_tc_mods: closure
                .non_tc_mods
                .into_iter()
                .map(|(_, p, d)| (p.clone(), d.clone()))
                .collect(),
        })
    }

    pub(crate) fn verify_fast_store_authority(&self, auth: &VerifiedFastStoreAuthority) -> bool {
        for (p, expected_sig) in &auth.reach_sigs {
            if !crate::zygote::dev_records_subsecond_timestamps(expected_sig)
                || path_olean_stat_sig(p).as_ref() != Some(expected_sig)
            {
                return false;
            }
        }
        for (m, expected_p) in &auth.resolved_mods {
            if self.resolve_module_along_dirs_memoized(m).as_ref() != Some(expected_p) {
                return false;
            }
        }
        for (dep_p, expected_dig) in &auth.non_tc_mods {
            let Some(cur_dig) = self.verified_dep_digest(dep_p) else {
                return false;
            };
            if cur_dig != *expected_dig {
                return false;
            }
        }
        true
    }

    /// Replay digest of `dep_p` if it still has the stat signature under which this batch last
    /// verified it; otherwise re-hash and remember the new pair until `invalidate_memo`.
    fn verified_dep_digest(&self, dep_p: &Path) -> Option<String> {
        let sig = path_olean_stat_sig(dep_p)?;
        let mut memo = self.verified_dep_digests.borrow_mut();
        if !crate::zygote::dev_records_subsecond_timestamps(&sig) {
            memo.remove(dep_p);
            drop(memo);
            return compute_replayed_olean_ilean_digest(dep_p).ok();
        }
        if let Some((cached_sig, dig)) = memo.get(dep_p) {
            if cached_sig == &sig {
                return Some(dig.clone());
            }
        }
        drop(memo);
        let dig = compute_replayed_olean_ilean_digest(dep_p).ok()?;
        let sig_after = path_olean_stat_sig(dep_p)?;
        if sig_after == sig {
            self.verified_dep_digests
                .borrow_mut()
                .insert(dep_p.to_path_buf(), (sig, dig.clone()));
        }
        Some(dig)
    }

    /// Artifact-set digest for the fast-store pre/post check. The second call in the same
    /// `audit_fast_store_hit` reuses the first when `preserve` and the `.olean` stat match.
    pub(crate) fn audit_artifact_set_digest(
        &self,
        olean_path: &Path,
        preserve: bool,
    ) -> Result<String> {
        let sig = path_olean_stat_sig(olean_path);
        if let (Some(cur), Some((cached_path, cached_preserve, cached_sig, dig))) = (
            sig,
            self.fresh_artifact_digest.borrow().as_ref(),
        ) {
            if cached_preserve == &preserve
                && cached_path == olean_path
                && cached_sig == &cur
                && crate::zygote::dev_records_subsecond_timestamps(&cur)
            {
                return Ok(dig.clone());
            }
        }
        let dig = compute_olean_artifact_set_digest_with_policy(olean_path, preserve)?;
        if let Some(after) = path_olean_stat_sig(olean_path) {
            if Some(after) == sig && crate::zygote::dev_records_subsecond_timestamps(&after) {
                *self.fresh_artifact_digest.borrow_mut() =
                    Some((olean_path.to_path_buf(), preserve, after, dig.clone()));
            } else {
                *self.fresh_artifact_digest.borrow_mut() = None;
            }
        } else {
            *self.fresh_artifact_digest.borrow_mut() = None;
        }
        Ok(dig)
    }

    /// `just_computed` when `olean_path` still has the stat it was digested under, otherwise a
    /// fresh digest. A changed stat never reuses the previous value.
    pub(crate) fn artifact_digest_if_stat_unchanged(
        &self,
        olean_path: &Path,
        preserve: bool,
        just_computed: Option<&str>,
    ) -> Option<String> {
        let cur = path_olean_stat_sig(olean_path)?;
        if !crate::zygote::dev_records_subsecond_timestamps(&cur) {
            return self.audit_artifact_set_digest(olean_path, preserve).ok();
        }
        if let Some((cached_path, cached_preserve, cached_sig, dig)) =
            self.fresh_artifact_digest.borrow().as_ref()
        {
            if cached_preserve == &preserve
                && cached_path == olean_path
                && cached_sig == &cur
                && just_computed == Some(dig.as_str())
            {
                return Some(dig.clone());
            }
        }
        self.audit_artifact_set_digest(olean_path, preserve).ok()
    }

    pub(crate) fn is_root_module_olean(&self, olean_path: &Path) -> bool {
        self.is_root_olean(olean_path)
    }

    pub(crate) fn refresh_replay_hmac_key(&mut self, store: &TurboStore) {
        if self.replay_hmac_key.is_none() && self.store_outside_disallowed {
            self.replay_hmac_key = store.load_verified_replay_hmac_key(&self.disallowed_roots);
        }
    }

    pub(crate) fn invalidate_memo(&mut self) {
        self.path_memo.clear();
        self.env_memo.clear();
        self.node_pool.clear();
        self.node_ids.clear();
        self.node_meta.clear();
        self.node_header_sigs.clear();
        self.batch_resolved_memo.clear();
        self.batch_digest_memo.clear();
        self.pkg_search_root.clear();
        self.verified_dep_digests.borrow_mut().clear();
        *self.fresh_artifact_digest.borrow_mut() = None;
        self.verified_tc_paths.clear();
    }

    pub(crate) fn is_replayed_in_store_with_binds_policy(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        mod_name: &str,
        olean_path: &Path,
        binds_policy: bool,
    ) -> bool {
        self.verify_replayed_in_store_authority(
            store,
            cfg,
            mod_name,
            olean_path,
            binds_policy,
            String::new(),
        )
        .is_some()
    }

    /// Replay authority of `olean_path` as module `mod_name`: rows are keyed and MAC-bound by
    /// the canonical module name, so a row of another name never vouches for this one.
    pub(crate) fn verify_replayed_in_store_authority(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        mod_name: &str,
        olean_path: &Path,
        binds_policy: bool,
        artifact_digest: String,
    ) -> Option<VerifiedFastStoreAuthority> {
        if cfg.lean_githash.is_empty() || !self.store_outside_disallowed {
            return None;
        }
        self.refresh_replay_hmac_key(store);
        let key = self.replay_hmac_key?;
        let dig = self.verified_dep_digest(olean_path)?;
        let (root_id, env_dig) = self
            .compute_env_digest_and_root(cfg, olean_path, binds_policy)
            .ok()?;
        if !store.has_kernel_replayed_olean_with_key(
            &key,
            mod_name,
            &dig,
            &env_dig,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
        ) {
            return None;
        }
        if self.verified_dep_digest(olean_path).as_deref() != Some(dig.as_str()) {
            return None;
        }
        self.capture_verified_closure_authority(root_id, artifact_digest)
    }

    pub(crate) fn is_replayed_in_store(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        lean_path_env: &str,
        mod_name: &str,
        olean_path: &Path,
    ) -> bool {
        let _ = lean_path_env;
        let binds_policy = self.is_root_olean(olean_path);
        self.is_replayed_in_store_with_binds_policy(store, cfg, mod_name, olean_path, binds_policy)
    }

    pub(crate) fn is_audited_in_store_with_binds_policy(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        mod_name: &str,
        olean_path: &Path,
        binds_policy: bool,
    ) -> bool {
        self.verify_audited_in_store_authority(
            store,
            cfg,
            mod_name,
            olean_path,
            binds_policy,
            String::new(),
        )
        .is_some()
    }

    pub(crate) fn verify_audited_in_store_authority(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        mod_name: &str,
        olean_path: &Path,
        binds_policy: bool,
        artifact_digest: String,
    ) -> Option<VerifiedFastStoreAuthority> {
        if cfg.lean_githash.is_empty() || !self.store_outside_disallowed {
            return None;
        }
        self.refresh_replay_hmac_key(store);
        let key = self.replay_hmac_key?;
        let dig = self.verified_dep_digest(olean_path)?;
        let (root_id, env_dig) = self
            .compute_env_digest_and_root(cfg, olean_path, binds_policy)
            .ok()?;
        let policy_dig = crate::zygote::compute_module_audit_policy_digest(cfg, mod_name);
        if !store.has_kernel_audited_olean_with_key(
            &key,
            mod_name,
            &dig,
            &env_dig,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
            &policy_dig,
        ) {
            return None;
        }
        if self.verified_dep_digest(olean_path).as_deref() != Some(dig.as_str()) {
            return None;
        }
        self.capture_verified_closure_authority(root_id, artifact_digest)
    }

    pub(crate) fn is_audited_in_store(
        &mut self,
        store: &TurboStore,
        cfg: &ProjectConfig,
        lean_path_env: &str,
        mod_name: &str,
        olean_path: &Path,
    ) -> bool {
        let _ = lean_path_env;
        let binds_policy = self.is_root_olean(olean_path);
        self.is_audited_in_store_with_binds_policy(store, cfg, mod_name, olean_path, binds_policy)
    }

    pub(crate) fn disallowed_roots(&self) -> &[PathBuf] {
        &self.disallowed_roots
    }

    /// Replay HMAC key and cone digest for the verified-cone shortcut of
    /// `ensure_imported_oleans_replayed` (`TurboStore::has_verified_import_cone`), or `None` when
    /// this store grants no replay authority.
    ///
    /// Soundness: each per-module lookup this marker stands for is a pure function of the
    /// module's replay digest, its environment digest (Lean githash, the kernel policy digest when
    /// it binds policy, and the names and replay digests of its transitive imports, whose
    /// closure follows from the `.olean` headers inside those digests and from module resolution
    /// along `dirs`), the replay version, and for audited modules their audit policy digest. The
    /// cone digest commits to all of these for every module of the cone, toolchain modules
    /// included by path, so an equal digest asks exactly the lookups that once all succeeded.
    /// Authority rows are cleared by a schema migration or by deleting `state.db`, both of which
    /// clear the cone rows stored beside them; a build-epoch change invalidates both MACs.
    pub(crate) fn import_cone_digest(
        &mut self,
        cfg: &ProjectConfig,
        allowed_axioms: &[String],
        cone: &[(String, PathBuf, bool)],
        toolchain_mods: &[(String, PathBuf)],
    ) -> Option<([u8; 32], String)> {
        if cfg.lean_githash.is_empty() || !self.store_outside_disallowed {
            return None;
        }
        let key = self.replay_hmac_key?;
        let mut h = blake3::Hasher::new();
        h.update(b"turbo-lean-import-cone-v1\n");
        update_lp(&mut h, b"githash", cfg.lean_githash.as_bytes());
        update_lp(&mut h, b"kernel_policy", self.policy_dig.as_bytes());
        let mut axioms = allowed_axioms.to_vec();
        axioms.sort();
        h.update(&(axioms.len() as u64).to_le_bytes());
        for a in &axioms {
            update_lp(&mut h, b"axiom", a.as_bytes());
        }
        h.update(&(self.dirs.len() as u64).to_le_bytes());
        for d in &self.dirs {
            update_lp(&mut h, b"dir", d.as_os_str().as_encoded_bytes());
        }
        let mut tc: Vec<_> = toolchain_mods.iter().collect();
        tc.sort();
        h.update(&(tc.len() as u64).to_le_bytes());
        for (m, p) in tc {
            // Extra roots can shadow replay_lp. Only skip lookups for the exact
            // files replay would load, including toolchain imports.
            if self.resolve_module_along_dirs(m).as_ref() != Some(p) {
                return None;
            }
            update_lp(&mut h, b"tc", m.as_bytes());
            update_lp(&mut h, b"tc_path", p.as_os_str().as_encoded_bytes());
        }
        let mut mods: Vec<_> = cone.iter().collect();
        mods.sort();
        h.update(&(mods.len() as u64).to_le_bytes());
        for (m, p, needs_audit) in mods {
            if self.resolve_module_along_dirs(m).as_ref() != Some(p) {
                return None;
            }
            update_lp(&mut h, b"mod", m.as_bytes());
            update_lp(&mut h, b"olean", p.as_os_str().as_encoded_bytes());
            h.update(&[u8::from(*needs_audit), u8::from(self.is_root_olean(p))]);
            update_lp(&mut h, b"dig", self.verified_dep_digest(p)?.as_bytes());
            if *needs_audit {
                let policy = crate::zygote::compute_module_audit_policy_digest(cfg, m);
                update_lp(&mut h, b"audit_policy", policy.as_bytes());
            }
        }
        Some((key, h.finalize().to_hex().to_string()))
    }

    pub(crate) fn resolve_module_olean(&mut self, m: &str) -> Option<PathBuf> {
        let found = self.resolve_module_along_dirs(m)?;
        self.path_memo.insert(m.to_string(), found.clone());
        Some(found)
    }
}

#[cfg(test)]
pub(crate) fn compute_olean_transitive_env_digest(
    cfg: &ProjectConfig,
    lean_path_env: &str,
    olean_path: &Path,
) -> Result<String> {
    let window = current_memo_window();
    let memo = OLEAN_TRANSITIVE_ENV_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    let binds_policy = is_root_project_olean_path(cfg, olean_path);
    let policy_dig = if binds_policy {
        crate::splitter::current_policy_identity()
    } else {
        String::new()
    };
    let policy_key = format!(
        "{}\u{0}{}\u{0}{}",
        cfg.lean_githash,
        u8::from(binds_policy),
        policy_dig
    );
    let key = (
        policy_key,
        lean_path_env.to_string(),
        olean_path.to_path_buf(),
    );
    let mut stat_memo: HashMap<PathBuf, FileStatFingerprint> = HashMap::new();
    if let Ok(g) = memo.lock() {
        if let Some((w, dep_stats, hit)) = g.get(&key) {
            if *w == window
                && dep_stats.iter().all(|(p, expected_st)| {
                    let cur = *stat_memo
                        .entry(p.clone())
                        .or_insert_with(|| path_stat_fingerprint(p));
                    cur == *expected_st
                })
            {
                return Ok(hit.clone());
            }
        }
    }
    let dirs = olean_search_dirs(lean_path_env, &cfg.toolchain_lib_lean);
    let mut path_memo: HashMap<String, PathBuf> = HashMap::new();
    let mut valid_closures: HashSet<PathBuf> = HashSet::new();
    let (tracked_stats, resolved_tc, resolved_non_tc) =
        resolve_olean_import_closure_cached_with_stat_memo(
            cfg,
            &dirs,
            lean_path_env,
            olean_path,
            &mut stat_memo,
            &mut path_memo,
            &mut valid_closures,
        )?;
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-olean-transitive-env-v1\n");
    update_lp(&mut h, b"githash", cfg.lean_githash.as_bytes());
    if binds_policy && !policy_dig.is_empty() {
        update_lp(&mut h, b"kernel_policy", policy_dig.as_bytes());
    }
    h.update(&(resolved_tc.len() as u64).to_le_bytes());
    for tc_m in resolved_tc.iter() {
        update_lp(&mut h, b"tc", tc_m.as_bytes());
    }
    h.update(&(resolved_non_tc.len() as u64).to_le_bytes());
    for (dep_m, dep_dig) in resolved_non_tc.iter() {
        update_lp(&mut h, b"dep_mod", dep_m.as_bytes());
        update_lp(&mut h, b"dep_dig", dep_dig.as_bytes());
    }
    let res = h.finalize().to_hex().to_string();
    if let Ok(mut g) = memo.lock() {
        if current_memo_window() == window {
            if g.len() >= 16384 {
                g.clear();
            }
            g.insert(key, (window, tracked_stats, res.clone()));
        }
    }
    Ok(res)
}

#[cfg(test)]
pub(crate) fn is_olean_replayed_in_store(
    store: &TurboStore,
    cfg: &ProjectConfig,
    lean_path_env: &str,
    mod_name: &str,
    olean_path: &Path,
) -> bool {
    if cfg.lean_githash.is_empty() {
        return false;
    }
    let disallowed_roots = project_disallowed_replay_store_roots(cfg);
    if !store.is_store_outside_disallowed_roots(&disallowed_roots) {
        return false;
    }
    let Ok(dig) = compute_replayed_olean_ilean_digest(olean_path) else {
        return false;
    };
    let Ok(env_dig) = compute_olean_transitive_env_digest(cfg, lean_path_env, olean_path) else {
        return false;
    };
    store.has_kernel_replayed_olean(
        mod_name,
        &dig,
        &env_dig,
        crate::zygote::ZYGOTE_REPLAY_VERSION,
        &cfg.lean_githash,
        &disallowed_roots,
    )
}

/// Compute the per-module CAS action key (`module_unit`), incorporating:
/// - toolchain string & `lean --githash`
/// - OS & architecture
/// - package configuration digest
/// - normalized strong & weak Lean arguments
/// - `is_module`, `has_prelude`, `precompile_modules`, `needs_c`
/// - module name & source BLAKE3 digest
/// - the digests of the declarative Lake file inputs the module may read (`needs`)
/// - exact dependency `.olean` (+ `.olean.server` / `.olean.private`) digests
/// - `extern_lib` static archive digests
pub fn compute_module_cas_key(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    dep_olean_digests: &[(String, String)],
    needs_c_override: bool,
) -> Result<String> {
    compute_module_cas_key_with_dynlibs(cfg, node, dep_olean_digests, needs_c_override, &[])
}

type LeanBinDigestMemoKey = (PathBuf, u64, u64, i64, i64, i64, i64, u64);

fn cached_lean_bin_digest(lean_bin: &Path) -> Result<[u8; 32]> {
    static LEAN_BIN_DIGEST_CACHE: std::sync::OnceLock<Mutex<HashMap<LeanBinDigestMemoKey, [u8; 32]>>> =
        std::sync::OnceLock::new();
    let canon = fs::canonicalize(lean_bin).unwrap_or_else(|_| lean_bin.to_path_buf());
    let meta = fs::metadata(&canon).context("Cannot stat Lean compiler")?;
    let sig = crate::zygote::OleanFileStatSig::from_meta(&meta);
    let key = (
        canon.clone(),
        sig.dev,
        sig.ino,
        sig.mtime_sec,
        sig.mtime_nsec,
        sig.ctime_sec,
        sig.ctime_nsec,
        sig.size,
    );
    let cache = LEAN_BIN_DIGEST_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(&digest) = guard.get(&key) {
            return Ok(digest);
        }
    }
    let bytes = fs::read(&canon).context("Cannot hash Lean compiler")?;
    let digest = *blake3::hash(&bytes).as_bytes();
    if let Ok(mut guard) = cache.lock() {
        if guard.len() >= 64 {
            guard.clear();
        }
        guard.insert(key, digest);
    }
    Ok(digest)
}

pub fn compute_module_cas_key_with_dynlibs(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    dep_olean_digests: &[(String, String)],
    needs_c_override: bool,
    import_dynlib_digests: &[(String, String)],
) -> Result<String> {
    let active_posture = crate::splitter::active_transitive_csimp_posture_digest();
    compute_module_cas_key_with_dynlibs_and_csimp(
        cfg,
        node,
        dep_olean_digests,
        needs_c_override,
        import_dynlib_digests,
        active_posture.as_deref(),
    )
}

/// Compute a single module CAS action key, additionally binding an optional validated 64-hex
/// `transitive_csimp_posture_digest` (`G1` Stage B) fail-closed.
pub fn compute_module_cas_key_with_dynlibs_and_csimp(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    dep_olean_digests: &[(String, String)],
    needs_c_override: bool,
    import_dynlib_digests: &[(String, String)],
    transitive_csimp_posture_digest: Option<&str>,
) -> Result<String> {
    let (primary, _) = compute_module_cas_key_pair_with_dynlibs_and_csimp(
        cfg,
        node,
        dep_olean_digests,
        needs_c_override,
        false,
        import_dynlib_digests,
        transitive_csimp_posture_digest,
    )?;
    Ok(primary)
}

/// Compute `(primary_key, optional_fallback_c_key)` in a single pass so `!node.needs_c` modules
/// validate inputs, hash `lean_bin`, and hash the common prefix/suffix only once.
pub(crate) fn compute_module_cas_key_pair_with_dynlibs_and_csimp(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    dep_olean_digests: &[(String, String)],
    needs_c_override: bool,
    also_compute_needs_c_true: bool,
    import_dynlib_digests: &[(String, String)],
    transitive_csimp_posture_digest: Option<&str>,
) -> Result<(String, Option<String>)> {
    let validated_csimp_posture = match transitive_csimp_posture_digest {
        Some(raw) => Some(crate::kernel::validate_transitive_csimp_posture_digest(raw)?),
        None => None,
    };
    let toolchain_valid =
        !cfg.toolchain.is_empty() && !cfg.lean_githash.is_empty() && cfg.lean_bin.is_file();
    let args_valid = node
        .strong_args
        .iter()
        .chain(node.weak_args.iter())
        .all(|a| is_allowed_lean_arg(verification_lake_arg(a)))
        && node
            .lean_options
            .iter()
            .all(|(k, v)| is_allowed_lean_option(k, &verification_lake_option(k, v)));
    let src_valid = node.src_blake3.len() == 64;
    let cfg_valid = node.pkg_config_digest.len() == 64;
    let deps_sorted_unique = dep_olean_digests.windows(2).all(|w| w[0].0 < w[1].0)
        && dep_olean_digests
            .iter()
            .all(|(m, d)| !m.is_empty() && !d.is_empty());
    let provided_dep_names: HashSet<&str> =
        dep_olean_digests.iter().map(|(m, _)| m.as_str()).collect();
    let all_direct_and_ext_present = node
        .direct_dag_deps
        .iter()
        .all(|d| provided_dep_names.contains(d.as_str()))
        && node
            .external_olean_deps
            .iter()
            .all(|(d, _)| provided_dep_names.contains(d.as_str()));
    let deps_exact_match = all_direct_and_ext_present
        && dep_olean_digests.len() == node.expected_all_deps.len()
        && dep_olean_digests
            .iter()
            .zip(node.expected_all_deps.iter())
            .all(|((m, _), exp_m)| m == exp_m);
    let deps_valid = deps_sorted_unique && deps_exact_match;

    let gate_ok = c_abi::verify_module_cache_key(
        toolchain_valid,
        args_valid,
        src_valid,
        deps_valid,
        cfg_valid,
    );
    if !gate_ok {
        if !deps_sorted_unique {
            anyhow::bail!(
                "C-ABI gate `turbo_spec_verify_module_cache_key` rejected unsorted or duplicate dependency digests for module `{}`",
                node.module_name
            );
        }
        if !all_direct_and_ext_present {
            anyhow::bail!(
                "C-ABI gate `turbo_spec_verify_module_cache_key` rejected incomplete dependency digests for module `{}` (missing required dependency)",
                node.module_name
            );
        }
        if !deps_exact_match {
            anyhow::bail!(
                "C-ABI gate `turbo_spec_verify_module_cache_key` rejected dependency digests for module `{}` (unexpected extra dependency outside resolved DAG)",
                node.module_name
            );
        }
        anyhow::bail!(
            "C-ABI gate `turbo_spec_verify_module_cache_key` rejected cache key inputs for module `{}` (toolchain={}, args={}, src={}, deps={}, cfg={})",
            node.module_name,
            toolchain_valid,
            args_valid,
            src_valid,
            deps_valid,
            cfg_valid
        );
    }
    validate_materialized_artifacts(cfg)?;
    let lean_bin_digest = cached_lean_bin_digest(&cfg.lean_bin)?;
    let mut prefix = blake3::Hasher::new();
    prefix.update(b"turbo-lean-module-cas-v8\n");
    update_lp(
        &mut prefix,
        b"build_epoch",
        crate::TURBO_LEAN_BUILD_EPOCH.as_bytes(),
    );
    update_lp(&mut prefix, b"toolchain", cfg.toolchain.as_bytes());
    update_lp(&mut prefix, b"githash", cfg.lean_githash.as_bytes());
    update_lp(&mut prefix, b"lean_bin_digest", &lean_bin_digest);
    update_lp(&mut prefix, b"os", std::env::consts::OS.as_bytes());
    update_lp(&mut prefix, b"arch", std::env::consts::ARCH.as_bytes());
    update_lp(&mut prefix, b"pkg_cfg", node.pkg_config_digest.as_bytes());
    update_lp(&mut prefix, b"pkg_name", node.pkg_name.as_bytes());
    update_lp(&mut prefix, b"pkg_base_name", node.pkg_base_name.as_bytes());
    update_lp(&mut prefix, b"target", node.target_name.as_bytes());
    update_lp(&mut prefix, b"module", node.module_name.as_bytes());
    // `[ffi] cache_sources`: a root-package module with `[ffi] allow` entries binds the C shim
    // sources, the Lake config that builds them, and its own allow triples, so a cached
    // `@[extern]` module (see `root_runtime_replacement_disallowed`) is never reused across a shim
    // or allowlist change. Both trust domains compute it from the same checkout, so producer and
    // consumer agree. Importers bind it through the module's output digest only.
    if node.is_root_pkg {
        let entries = crate::splitter::allowed_ffi_entries_for_module(&node.module_name);
        if !entries.is_empty() {
            if let Some(ffi_digest) = crate::splitter::ffi_cache_sources_digest(&node.pkg_root) {
                update_lp(&mut prefix, b"ffi_cache_sources", ffi_digest.as_bytes());
                prefix.update(&(entries.len() as u64).to_le_bytes());
                for entry in &entries {
                    update_lp(&mut prefix, b"ffi_allow", entry.as_bytes());
                }
            }
        }
    }

    let pi_byte = match node.platform_independent {
        None => b'n',
        Some(false) => b'f',
        Some(true) => b't',
    };
    let lake_inputs = module_lake_input_digest(cfg, node)?;
    let allowed = crate::splitter::allowed_axioms();
    let pure_elab_trust = if !cfg.is_untrusted {
        crate::splitter::active_pure_elab_trust_patterns()
    } else {
        Vec::new()
    };

    let finalize_with_needs_c = |mut h: blake3::Hasher, needs_c_flag: bool| -> String {
        let flags_bytes = [
            if node.is_module { b'M' } else { b'm' },
            if node.has_prelude { b'P' } else { b'p' },
            if node.precompile_modules { b'C' } else { b'c' },
            if needs_c_flag { b'E' } else { b'e' },
            pi_byte,
        ];
        update_lp(&mut h, b"flags", &flags_bytes);
        update_hasher_lean_options(&mut h, &node.lean_options);
        h.update(&(node.strong_args.len() as u64).to_le_bytes());
        for a in &node.strong_args {
            update_lp(&mut h, b"sarg", a.as_bytes());
        }
        h.update(&(node.weak_args.len() as u64).to_le_bytes());
        for a in &node.weak_args {
            update_lp(&mut h, b"warg", a.as_bytes());
        }
        let pub_export = if node.public_export_digest.is_empty() {
            node.src_blake3.as_str()
        } else {
            node.public_export_digest.as_str()
        };
        let priv_body = if node.private_body_digest.is_empty() {
            node.src_blake3.as_str()
        } else {
            node.private_body_digest.as_str()
        };
        update_lp(&mut h, b"pub_export", pub_export.as_bytes());
        update_lp(&mut h, b"priv_body", priv_body.as_bytes());
        update_lp(&mut h, b"src", node.src_blake3.as_bytes());
        // Declarative Lake file inputs the module may read during elaboration (`needs`).
        if !lake_inputs.is_empty() {
            update_lp(&mut h, b"lake_inputs", lake_inputs.as_bytes());
        }
        h.update(&(dep_olean_digests.len() as u64).to_le_bytes());
        for (dep_mod, dep_hash) in dep_olean_digests {
            update_lp(&mut h, b"dep_mod", dep_mod.as_bytes());
            update_lp(&mut h, b"dep_hash", dep_hash.as_bytes());
        }
        // Archives are loaded during elaboration only by precompiled modules; see
        // `pkg_extern_libs_reach_elaboration`.
        let ext_libs: &[String] = if node.precompile_modules {
            &node.extern_lib_digests
        } else {
            &[]
        };
        h.update(&(ext_libs.len() as u64).to_le_bytes());
        for ext in ext_libs {
            update_lp(&mut h, b"ext_lib", ext.as_bytes());
        }
        if !import_dynlib_digests.is_empty() {
            h.update(&(import_dynlib_digests.len() as u64).to_le_bytes());
            for (dyn_tag, dyn_hash) in import_dynlib_digests {
                update_lp(&mut h, b"imp_dynlib_tag", dyn_tag.as_bytes());
                update_lp(&mut h, b"imp_dynlib_hash", dyn_hash.as_bytes());
            }
        }
        if allowed.len() > crate::splitter::STANDARD_AXIOMS.len() {
            update_lp(&mut h, b"axioms", allowed.join(",").as_bytes());
        }
        // C4: bind ONLY the active sorted/deduped `trust_pure_elab` allowlist (empty when
        // untrusted/unset) into every module CAS key so an entry built under
        // `[host_effects] trust_pure_elab` can never collide with or poison a run under a different
        // pure-elab allowlist.
        if !pure_elab_trust.is_empty() {
            h.update(&(pure_elab_trust.len() as u64).to_le_bytes());
            for pat in &pure_elab_trust {
                update_lp(&mut h, b"pure_elab_trust", pat.as_bytes());
            }
        }
        if !cfg.is_untrusted && crate::splitter::allow_macro_cmd_enabled() {
            update_lp(&mut h, b"allow_macro_cmd", b"1");
        }
        // G1 Stage B: bind the transitive compiled-import `csimp` posture digest when active so
        // an upstream dependency gaining/changing `@[csimp]` invalidates downstream module CAS
        // entries even when the downstream `.lean` source is byte-identical.
        if let Some(posture_dig) = validated_csimp_posture {
            update_lp(&mut h, b"transitive_csimp_posture", posture_dig.as_bytes());
        }
        h.finalize().to_hex().to_string()
    };

    let fallback = if also_compute_needs_c_true && !needs_c_override {
        Some(finalize_with_needs_c(prefix.clone(), true))
    } else {
        None
    };
    let primary = finalize_with_needs_c(prefix, needs_c_override);
    Ok((primary, fallback))
}
pub(crate) fn record_verified_dep_source(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    olean_artifact_digest: &str,
    kernel_audited: bool,
    olean_digests: &HashMap<String, String>,
    tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
) {
    let tainted = compute_tainted_elab_host_effect_modules(cfg, dag);
    let mut one_shot_cache: HashMap<PathBuf, (VerifiedDepManifest, bool)> = HashMap::new();
    let ws_inputs = workspace_lake_inputs_digest(cfg).ok();
    record_verified_dep_source_cached(
        cfg,
        dag,
        node,
        tainted.contains(&node.module_name),
        olean_artifact_digest,
        kernel_audited,
        olean_digests,
        tier_digests,
        &mut one_shot_cache,
        false,
        ws_inputs.as_deref(),
    );
}

pub(crate) fn record_locally_rebuilt_sources(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    modules: &[String],
) -> Result<()> {
    let mut full = HashMap::new();
    let mut tiers = HashMap::new();
    for node in dag.nodes.values() {
        for (name, path) in std::iter::once((&node.module_name, &node.olean_path))
            .chain(node.external_olean_deps.iter().map(|(m, p)| (m, p)))
        {
            let td = compute_module_artifact_tier_digests_with_policy(path, true)?;
            full.insert(name.clone(), td.full.clone());
            tiers.insert(name.clone(), td);
        }
    }
    let inputs = workspace_lake_inputs_digest(cfg)?;
    let mut manifests = HashMap::new();
    for name in modules {
        if let Some(node) = dag.nodes.get(name) {
            record_verified_dep_source_cached(
                cfg,
                dag,
                node,
                false,
                &full[name],
                false,
                &full,
                &tiers,
                &mut manifests,
                false,
                Some(&inputs),
            );
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record_verified_dep_source_cached(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    closure_has_elab_host_effects: bool,
    olean_artifact_digest: &str,
    kernel_audited: bool,
    olean_digests: &HashMap<String, String>,
    tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
    manifest_cache: &mut HashMap<PathBuf, (VerifiedDepManifest, bool)>,
    defer_disk_flush: bool,
    precomputed_ws_inputs: Option<&str>,
) {
    if package_is_read_only(&cfg.root_pkg.pkg_root, &node.pkg_root) {
        return;
    }
    let src_raw = fs::read_to_string(&node.src_path).ok();
    if closure_has_elab_host_effects
        || src_raw.as_ref().is_none_or(|src| {
            source_ineligible_for_stamp_reuse(
                cfg,
                &node.pkg_root,
                &node.module_name,
                &node.src_path,
                src,
            )
        })
    {
        let pkg_root = &node.pkg_root;
        let rel_src = node
            .src_path
            .strip_prefix(pkg_root)
            .unwrap_or(&node.src_path)
            .to_string_lossy()
            .replace('\\', "/");
        if let Some((manifest, dirty)) = manifest_cache.get_mut(pkg_root) {
            if manifest.modules.remove(&rel_src).is_some() {
                *dirty = true;
                if !defer_disk_flush && flush_verified_dep_manifest_atomic(pkg_root, manifest) {
                    *dirty = false;
                }
            }
        } else {
            let manifest_path = pkg_root.join(".lake/build/.turbo_verified_sources.json");
            if let Ok(bytes) = fs::read(&manifest_path) {
                if let Ok(mut m) = serde_json::from_slice::<VerifiedDepManifest>(&bytes) {
                    if m.modules.remove(&rel_src).is_some() {
                        let _ = flush_verified_dep_manifest_atomic(pkg_root, &m);
                    }
                }
            }
        }
        return;
    }
    // Pin the direct imports the `.olean` was elaborated against; skip recording if the
    // source moved on mid-build or a dependency digest is unknown.
    let Some(header) = src_raw
        .filter(|src| blake3::hash(src.as_bytes()).to_hex().as_str() == node.src_blake3)
        .map(|src| parse_header_info(&src))
    else {
        return;
    };
    let direct_import_names: Vec<&String> = node
        .direct_dag_deps
        .iter()
        .chain(
            node.external_olean_deps
                .iter()
                .map(|(m, _)| m)
                .filter(|m| header.imports.contains(m)),
        )
        .collect();
    let Some(import_olean_digests) = direct_import_names
        .iter()
        .map(|&m| Some((m.clone(), olean_digests.get(m)?.clone())))
        .collect::<Option<BTreeMap<_, _>>>()
    else {
        return;
    };
    let mut import_export_digests = BTreeMap::new();
    let mut import_meta_digests = BTreeMap::new();
    if header.is_module {
        for &m in &direct_import_names {
            let dep_is_mod = dag
                .nodes
                .get(m)
                .map(|n| n.is_module)
                .unwrap_or_else(|| resolve_dep_module_visibility_spec(cfg, dag, node, m).0);
            if dep_is_mod {
                if let Some(td) = tier_digests.get(m) {
                    import_export_digests.insert(m.clone(), td.dep_export.clone());
                    import_meta_digests.insert(m.clone(), td.dep_meta.clone());
                }
            }
        }
    }
    let preserve = crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root);
    let (olean_export_digest, olean_meta_digest) = if header.is_module {
        compute_module_artifact_tier_digests_with_policy(&node.olean_path, preserve)
            .ok()
            .filter(|td| td.full == olean_artifact_digest)
            .map(|td| (td.dep_export, td.dep_meta))
            .unwrap_or_default()
    } else {
        (String::new(), String::new())
    };
    // Fingerprint only a stable dependency-package artifact set that is already past the
    // sub-tick trust window (`STAT_TRUST_WINDOW_NS`) and still digests to the recorded value;
    // root `.turbo_verified_sources.json` stays purely content-addressed across CAS restores.
    let fp = (!node.is_root_pkg)
        .then(|| olean_artifact_stat_fingerprint_for_store(&node.olean_path))
        .flatten();
    let artifact_stat_fingerprint = fp
        .filter(|fp| {
            compute_olean_artifact_set_digest_with_policy(
                &node.olean_path,
                crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root),
            )
            .is_ok_and(|d| d == olean_artifact_digest)
                && olean_artifact_stat_fingerprint_for_store(&node.olean_path).as_ref() == Some(fp)
        })
        .unwrap_or_default();
    let pkg_root = &node.pkg_root;
    let build_dir = pkg_root.join(".lake/build");
    let _ = fs::create_dir_all(&build_dir);
    let manifest_path = build_dir.join(".turbo_verified_sources.json");
    let allowed_axioms = crate::splitter::allowed_axioms();
    let kernel_policy_digest = crate::splitter::current_policy_identity();
    // Recorded alongside the entries so every reader can tell whether these `.olean` files were
    // elaborated against the Lake file inputs currently on disk. Workspace-wide, matching
    // `lake_build::load_verified_project_manifest`: a module of this package imports dependency
    // modules whose own elaboration reads the dependency's inputs.
    let Some(lake_inputs_digest) = precomputed_ws_inputs.map(str::to_string) else {
        // Never stamp a verified-sources manifest when any workspace Lake input is unsupported.
        manifest_cache.remove(pkg_root);
        let _ = fs::remove_file(&manifest_path);
        return;
    };
    let (manifest, dirty) = manifest_cache.entry(pkg_root.clone()).or_insert_with(|| {
        let mut header_changed = false;
        let loaded = fs::read(&manifest_path)
            .ok()
            .and_then(|b| serde_json::from_slice::<VerifiedDepManifest>(&b).ok())
            .filter(|m| {
                m.pkg_name == node.pkg_name
                    && m.toolchain == cfg.toolchain
                    && m.lean_githash == cfg.lean_githash
                    && m.pkg_config_digest == node.pkg_config_digest
            })
            .map(|mut m| {
                // Retain untouched sibling entries across workspace-digest, Lake-input, or axiom-policy
                // shifts (`turbo-lean build` rooted inside a dependency package vs. from its consumer,
                // partial library rebuilds, or under a narrower allowlist) so `dep_pkg_module_stale`
                // never misclassifies a previously native-built sibling as Lake-managed. Each entry
                // carries its own `lake_inputs_digest`, so updating the header digest never promotes
                // un-rebuilt siblings; when `allowed_axioms` changed, drop `kernel_audited` on
                // retained entries so stale audit bits never carry over.
                if m.allowed_axioms != allowed_axioms
                    || m.kernel_policy_digest != kernel_policy_digest
                {
                    for e in m.modules.values_mut() {
                        e.kernel_audited = false;
                    }
                    m.allowed_axioms = allowed_axioms.clone();
                    m.kernel_policy_digest = kernel_policy_digest.clone();
                    header_changed = true;
                }
                if m.lake_inputs_digest != lake_inputs_digest {
                    m.lake_inputs_digest = lake_inputs_digest.clone();
                    header_changed = true;
                }
                if m.workspace_config_digest != cfg.canonical_config_digest {
                    m.workspace_config_digest = cfg.canonical_config_digest.clone();
                    header_changed = true;
                }
                m
            });
        match loaded {
            Some(m) => (m, header_changed),
            None => (
                VerifiedDepManifest {
                    pkg_name: node.pkg_name.clone(),
                    toolchain: cfg.toolchain.clone(),
                    lean_githash: cfg.lean_githash.clone(),
                    pkg_config_digest: node.pkg_config_digest.clone(),
                    lake_inputs_digest: lake_inputs_digest.clone(),
                    workspace_config_digest: cfg.canonical_config_digest.clone(),
                    allowed_axioms,
                    kernel_policy_digest,
                    modules: BTreeMap::new(),
                    cfg: None,
                    dep_import_memo: DepImportMemo::default(),
                },
                true,
            ),
        }
    });
    let rel_src = node
        .src_path
        .strip_prefix(pkg_root)
        .unwrap_or(&node.src_path)
        .to_string_lossy()
        .replace('\\', "/");
    let new_entry = VerifiedDepModuleEntry {
        src_blake3: node.src_blake3.clone(),
        olean_artifact_digest: olean_artifact_digest.to_string(),
        lake_inputs_digest,
        kernel_audited,
        import_olean_digests,
        import_export_digests,
        import_meta_digests,
        olean_export_digest,
        olean_meta_digest,
        artifact_stat_fingerprint,
    };
    if manifest.modules.get(&rel_src) != Some(&new_entry) {
        manifest.modules.insert(rel_src, new_entry);
        *dirty = true;
    }
    if !defer_disk_flush && *dirty && flush_verified_dep_manifest_atomic(pkg_root, manifest) {
        *dirty = false;
    }
}

pub(super) fn flush_verified_dep_manifest_atomic(pkg_root: &Path, manifest: &VerifiedDepManifest) -> bool {
    let build_dir = pkg_root.join(".lake/build");
    let _ = fs::create_dir_all(&build_dir);
    let manifest_path = build_dir.join(".turbo_verified_sources.json");
    let Ok(json_bytes) = serde_json::to_vec(manifest) else {
        return false;
    };
    let tmp_path = build_dir.join(format!(
        ".turbo_verified_sources.json.tmp.{}.{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let write_ok = (|| -> std::io::Result<()> {
        use std::io::Write;
        let mut f = create_fresh_file(&tmp_path)?;
        f.write_all(&json_bytes)?;
        f.sync_all()?;
        Ok(())
    })()
    .is_ok();
    if write_ok && fs::rename(&tmp_path, &manifest_path).is_ok() {
        true
    } else {
        let _ = fs::remove_file(&tmp_path);
        false
    }
}

pub(super) fn flush_all_verified_dep_manifests(
    manifest_cache: &mut HashMap<PathBuf, (VerifiedDepManifest, bool)>,
) {
    for (pkg_root, (manifest, dirty)) in manifest_cache.iter_mut() {
        if *dirty && flush_verified_dep_manifest_atomic(pkg_root, manifest) {
            *dirty = false;
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn probe_warm_on_disk_module_candidate(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    preserve_lake: bool,
    olean_digests: &HashMap<String, String>,
    tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
    raw_imp_dynlibs: &[PathBuf],
    exp_memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
    probe_manifest_cache: &mut HashMap<PathBuf, Option<Result<VerifiedDepManifest, ()>>>,
    precomputed_ws_inputs: Option<&str>,
    fast_local_unaudited: bool,
) -> Option<String> {
    if cfg.lean_githash.is_empty()
        || cfg.lean_githash == "lean-not-installed"
        || cfg.lean_githash.len() != 40
    {
        return None;
    }
    let src_raw = fs::read_to_string(&node.src_path).ok()?;
    if blake3::hash(src_raw.as_bytes()).to_hex().as_str() != node.src_blake3 {
        return None;
    }
    if node_source_has_disallowed_elab_host_effects(cfg, node, &src_raw)
        || (fast_local_unaudited && splitter::hygiene_test_module(&node.module_name))
    {
        return None;
    }
    let header = parse_header_info(&src_raw);
    if header.header_error.is_some() || header.is_module != node.is_module {
        return None;
    }
    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(&src_raw));
    let sorry_ok = !node.is_root_pkg || !hygiene.has_sorry;
    let axiom_ok = !hygiene.has_axiom
        || !node.is_root_pkg
        || splitter::HygieneReport::has_custom_axiom_policy();
    let checking_weakening_ok = if node_is_git_pinned_manifest_package(cfg, node) {
        !hygiene.has_checking_weakening_option
    } else {
        !hygiene.checking_weakening_for_module(&node.module_name)
    };
    // Fast-local (`local_unaudited`) reuse never reaches a trusted domain or manifest (#769).
    if !fast_local_unaudited
        && (!sorry_ok
            || !axiom_ok
            || (node.is_root_pkg && hygiene.native_violation())
            || (node.is_root_pkg && hygiene.has_trust_compiler)
            || !checking_weakening_ok)
    {
        return None;
    }
    if node.is_module {
        let ir_path = node.olean_path.with_extension("ir");
        let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
        let needs_ir_sig = !lake_trace_uses_nested_mod_deps(&cfg.toolchain)
            || olean_requires_ir_sig(&node.olean_path);
        if !is_regular_nonempty_file(&ir_path)
            || (needs_ir_sig && !is_regular_nonempty_file(&ir_sig_path))
        {
            return None;
        }
    }
    let actual_olean_digest = {
        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
        let _guard = lock.lock().ok()?;
        let _flock_guard = acquire_publish_flock_mode(&node.pkg_root, false, true).ok()?;
        let mut paths: Vec<_> = olean_artifact_paths(&node.olean_path)
            .into_iter()
            .map(|(_, p)| p)
            .collect();
        if node.needs_c || node.c_path.exists() {
            paths.push(node.c_path.clone());
        }
        _flock_guard
            .read_consistent(&paths, || {
                if !validate_materialized_module_artifacts(node, true) {
                    return Ok(None);
                }
                let Some((_, hdr_gh)) = read_olean_header_version_and_githash(&node.olean_path)
                else {
                    return Ok(None);
                };
                if !hdr_gh.eq_ignore_ascii_case(cfg.lean_githash.trim()) {
                    return Ok(None);
                }
                compute_olean_artifact_set_digest_locked(&node.olean_path, Some(&_flock_guard))
                    .map(Some)
            })
            .ok()
            .flatten()?
    };

    let expected_ws_inputs = precomputed_ws_inputs?;
    let rel_src = node
        .src_path
        .strip_prefix(&node.pkg_root)
        .unwrap_or(&node.src_path)
        .to_string_lossy()
        .replace('\\', "/");
    let manifest_entry = probe_manifest_cache
        .entry(node.pkg_root.clone())
        .or_insert_with(|| {
            let manifest_path = node
                .pkg_root
                .join(".lake/build/.turbo_verified_sources.json");
            match fs::read(&manifest_path) {
                Ok(bytes) => {
                    Some(serde_json::from_slice::<VerifiedDepManifest>(&bytes).map_err(|_| ()))
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(_) => Some(Err(())),
            }
        });
    let raw_manifest_opt: Option<&VerifiedDepManifest> = match manifest_entry.as_ref() {
        Some(Ok(m)) => Some(m),
        Some(Err(())) => return None,
        None => None,
    };
    let raw_has_entry = raw_manifest_opt.is_some_and(|m| m.modules.contains_key(&rel_src));
    let dep_closure_input_free = !node.is_root_pkg
        && raw_has_entry
        && raw_manifest_opt.is_some_and(|m| m.lake_inputs_digest != expected_ws_inputs)
        && package_by_root(cfg, &node.pkg_root)
            .and_then(|pkg| resolve_module_in_package(pkg, false, &node.module_name))
            .is_some_and(|spec| {
                !LakeClosureCache::for_project(cfg)
                    .module_closure_depends_on_lake_inputs(cfg, &spec)
            });
    let validated_entry = raw_manifest_opt.and_then(|m| {
        if m.pkg_name == node.pkg_name
            && m.toolchain == cfg.toolchain
            && m.lean_githash == cfg.lean_githash
            && m.pkg_config_digest == node.pkg_config_digest
            && (m.lake_inputs_digest == expected_ws_inputs || dep_closure_input_free)
            && (!node.is_root_pkg || m.workspace_config_digest == cfg.canonical_config_digest)
            && m.allowed_axioms == crate::splitter::allowed_axioms()
            && m.kernel_policy_digest == crate::splitter::current_policy_identity()
        {
            m.modules.get(&rel_src)
        } else {
            None
        }
    });
    let manifest_matched = if let Some(entry) = validated_entry {
        if raw_imp_dynlibs.is_empty()
            && (entry.lake_inputs_digest == expected_ws_inputs || dep_closure_input_free)
            && entry.src_blake3 == node.src_blake3
            && entry.olean_artifact_digest == actual_olean_digest
        {
            verified_entry_imports_current_for_header(entry, &header, |imp, pin_spec| {
                if let Some(expected_dig) = olean_digests.get(imp) {
                    let Some(ps) = pin_spec else {
                        return false;
                    };
                    if ps.full_pin == expected_dig {
                        return true;
                    }
                    let dep_is_mod = dag.nodes.get(imp).map(|n| n.is_module).unwrap_or_else(|| {
                        resolve_dep_module_visibility_spec(cfg, dag, node, imp).0
                    });
                    if !dep_is_mod {
                        return false;
                    }
                    match (ps.tier_pin, tier_digests.get(imp)) {
                        (Some((DepImportVisibility::PublicExport, exp)), Some(td)) => {
                            !exp.is_empty() && exp == td.dep_export
                        }
                        (Some((DepImportVisibility::MetaExport, meta)), Some(td)) => {
                            !meta.is_empty() && meta == td.dep_meta
                        }
                        _ => false,
                    }
                } else {
                    pin_spec.is_none()
                        && is_builtin_toolchain_module(
                            &cfg.toolchain_lib_lean,
                            Some(&cfg.lean_githash),
                            imp,
                        )
                }
            })
        } else {
            false
        }
    } else {
        false
    };
    if !manifest_matched {
        let uses_include_str = source_uses_include_str(&src_raw);
        let inputs_may_be_unverified_in_trace = !expected_ws_inputs.is_empty()
            && uses_include_str
            && input_bearing_libs_for_module(cfg, &node.module_name).is_empty()
            && input_bearing_exes_for_module(cfg, &node.module_name).is_empty();
        if raw_has_entry || inputs_may_be_unverified_in_trace {
            return None;
        }
    }

    let clean_stale_ltar_bc = || -> bool {
        if preserve_lake {
            return true;
        }
        let ltar_path = node.c_path.with_extension("ltar");
        let bc_path = node.c_path.with_extension("bc");
        let ltar_hash_path = PathBuf::from(format!("{}.hash", ltar_path.display()));
        let bc_hash_path = PathBuf::from(format!("{}.hash", bc_path.display()));
        let exists_any = |p: &Path| fs::symlink_metadata(p).is_ok();
        if !exists_any(&ltar_path)
            && !exists_any(&bc_path)
            && !exists_any(&ltar_hash_path)
            && !exists_any(&bc_hash_path)
        {
            return true;
        }
        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
        let Ok(_guard) = lock.lock() else {
            return false;
        };
        let Ok(_flock) = acquire_publish_flock(&node.pkg_root, false) else {
            return false;
        };
        for p in [&ltar_path, &bc_path, &ltar_hash_path, &bc_hash_path] {
            let _ = fs::remove_file(p);
        }
        validate_materialized_module_artifacts(node, false)
    };

    if manifest_matched {
        if preserve_lake {
            let rel_slash = module_name_to_rel_slash(&node.module_name);
            let ir_dir = node
                .c_path
                .to_string_lossy()
                .strip_suffix(&format!("{rel_slash}.c"))
                .map(|s| PathBuf::from(s.trim_end_matches('/')));
            if verify_module_lake_sidecars(
                &node.olean_path,
                ir_dir.as_deref(),
                &rel_slash,
                &src_raw,
                node.is_module,
                node.needs_c,
            )
            .is_err()
            {
                return None;
            }
        }
        if !clean_stale_ltar_bc() {
            return None;
        }
        return Some(actual_olean_digest);
    }

    if node.native_unsupported.is_some()
        || node.link_unsupported.is_some()
        || (node.precompile_modules && !node.extern_lib_digests.is_empty())
        || !node.weak_args.is_empty()
    {
        return None;
    }
    let rel_slash = module_name_to_rel_slash(&node.module_name);
    let ir_dir = node
        .c_path
        .to_string_lossy()
        .strip_suffix(&format!("{rel_slash}.c"))
        .map(|s| PathBuf::from(s.trim_end_matches('/')));
    verify_module_lake_sidecars_dep_hash_recomputed_ext(
        &node.olean_path,
        ir_dir.as_deref(),
        &rel_slash,
        &src_raw,
        node.is_module,
        node.needs_c,
        false,
        true,
        !node.needs_c,
    )
    .ok()?;
    let tv: serde_json::Value =
        serde_json::from_slice(&fs::read(node.olean_path.with_extension("trace")).ok()?).ok()?;

    let mut import_entries = Vec::new();
    let mut visiting = HashSet::new();
    for imp in &header.import_specs {
        let is_ws_or_pkg = olean_digests.contains_key(&imp.module)
            || dag.nodes.contains_key(&imp.module)
            || node
                .external_olean_deps
                .iter()
                .any(|(m, _)| m == &imp.module)
            || resolve_importable_module_in_package(&cfg.root_pkg, true, &imp.module).is_some()
            || cfg
                .dep_pkgs
                .iter()
                .any(|dp| resolve_importable_module_in_package(dp, false, &imp.module).is_some())
            || matches!(
                resolve_import_site(cfg, &imp.module),
                ImportSite::Module(_) | ImportSite::Prebuilt(_)
            );
        if !is_ws_or_pkg {
            if is_builtin_toolchain_module(
                &cfg.toolchain_lib_lean,
                Some(&cfg.lean_githash),
                &imp.module,
            ) {
                continue;
            }
            return None;
        }
        let exp_info =
            compute_lake_export_info(cfg, dag, node, &imp.module, exp_memo, &mut visiting).ok()?;
        import_entries.extend(lake_import_trace_entries(node.is_module, imp, &exp_info));
    }

    let candidates = resolve_trace_target_candidates(
        cfg,
        &node.pkg_root,
        &node.target_name,
        node.is_exe_target,
        &node.module_name,
        node.platform_independent,
        &node.lean_options,
        &node.strong_args,
        &[],
    )?;
    let src_h = lake_hash_text(&src_raw);
    if lake_trace_inputs(&tv).is_none() {
        let actual_dep_h = tv
            .get("depHash")
            .and_then(|v| v.as_str())
            .filter(|s| is_valid_16hex_hash(s))
            .and_then(|s| u64::from_str_radix(s, 16).ok())?;
        let dep_matched = candidates.iter().any(|cand| {
            cand.matchable_by_hash()
                && compute_expected_lake_module_dep_hash_for_candidate(
                    cfg,
                    &node.pkg_name,
                    &node.pkg_base_name,
                    cand,
                    &node.module_name,
                    node.is_module,
                    &node.src_path,
                    src_h,
                    import_entries.clone(),
                    raw_imp_dynlibs,
                ) == Some(actual_dep_h)
        });
        if !dep_matched {
            return None;
        }
        if !clean_stale_ltar_bc() {
            return None;
        }
        return Some(actual_olean_digest);
    }

    let expected_imports_h = if import_entries.is_empty() {
        LAKE_NIL_HASH
    } else {
        lake_input_hash(&serde_json::Value::Array(import_entries)).ok()?
    };
    let nested = lake_trace_uses_nested_mod_deps(&cfg.toolchain);
    let expected_first_tag = format!("{}:deps", node.module_name);
    if tv.pointer("/inputs/0/0").and_then(|v| v.as_str())
        != Some(if nested {
            expected_first_tag.as_str()
        } else {
            "deps"
        })
    {
        return None;
    }
    let actual_imports_h = recorded_trace_imports_hash(&tv)?;
    if actual_imports_h != expected_imports_h {
        return None;
    }
    let actual_extra_dep_h = tv
        .pointer(if nested {
            "/inputs/0/1/0/1/0/1"
        } else {
            "/inputs/0/1/0/1"
        })
        .and_then(|v| lake_input_hash(v).ok())?;

    let base_pkg_name = if node.pkg_base_name.is_empty() {
        &node.pkg_name
    } else {
        &node.pkg_base_name
    };
    let pkg_base_ident = if base_pkg_name.contains('-') {
        format!("«{}»", base_pkg_name)
    } else {
        base_pkg_name.clone()
    };

    let empty_libs_h = lake_input_hash(&serde_json::json!([
        ["import dynlibs", "00000000000006bb"],
        ["package external libraries", "00000000000006bb"],
        ["module dynlibs", "00000000000006bb"],
        ["module plugins", "00000000000006bb"]
    ]))
    .ok()?;
    let dynlib_libs_h = if candidates.iter().any(|c| c.platform_independent != Some(true)) {
        let mut import_dynlib_entries = Vec::with_capacity(raw_imp_dynlibs.len());
        for p in raw_imp_dynlibs {
            let h = verify_and_hash_artifact_bytes(p, false, false).ok()?;
            import_dynlib_entries.push(serde_json::json!([
                p.to_string_lossy(),
                format!("{:016x}", h)
            ]));
        }
        let import_dynlibs_json = if import_dynlib_entries.is_empty() {
            serde_json::Value::String("00000000000006bb".to_string())
        } else {
            serde_json::Value::Array(import_dynlib_entries)
        };
        Some(
            lake_input_hash(&serde_json::json!([
                ["import dynlibs", import_dynlibs_json],
                ["package external libraries", "00000000000006bb"],
                ["module dynlibs", "00000000000006bb"],
                ["module plugins", "00000000000006bb"]
            ]))
            .ok()?,
        )
    } else {
        None
    };

    let inputs_arr = lake_trace_inputs(&tv).and_then(|v| v.as_array())?;
    let expected_gh = format!(
        "{:016x}",
        lake_hash_bytes(cfg.lean_githash.trim().as_bytes())
    );
    let expected_src = format!("{:016x}", src_h);
    let expected_is_mod = format!(
        "{:016x}",
        lake_mix_hash(LAKE_NIL_HASH, if node.is_module { 11 } else { 13 })
    );
    let expected_mod_name = format!("{:016x}", lake_hash_name(&node.module_name));
    let expected_pkg_id = format!("{:016x}", lake_hash_pkg_id(&node.pkg_name));

    let trace_matched = candidates.iter().any(|cand| {
        if !cand.matchable_by_hash() {
            return false;
        }
        let Some(base_idx) =
            verify_full_lake_trace_platform_entry(cfg, &tv, nested, cand.platform_independent)
        else {
            return false;
        };
        if inputs_arr.len() != base_idx + 7 {
            return false;
        }
        let expected_libs_h = if cand.platform_independent == Some(true) {
            empty_libs_h
        } else {
            let Some(h) = dynlib_libs_h else {
                return false;
            };
            h
        };
        let libs_ok = if nested && cand.platform_independent == Some(true) {
            true
        } else {
            tv.pointer(if nested { "/inputs/0/1/1" } else { "/inputs/1" })
                .filter(|p| p.get(0).and_then(|v| v.as_str()) == Some("libs"))
                .and_then(|p| p.get(1))
                .and_then(|v| lake_input_hash(v).ok())
                == Some(expected_libs_h)
        };
        if !libs_ok
            || expected_extra_dep_hash_for_candidate(&pkg_base_ident, cand)
                != Some(actual_extra_dep_h)
            || !verify_lake_trace_options_and_args_values(
                &cand.lean_options,
                &cand.strong_args,
                &tv,
                base_idx + 2,
            )
            || inputs_arr
                .get(base_idx)
                .and_then(|v| v.get(1))
                .and_then(|v| v.as_str())
                != Some(expected_gh.as_str())
            || inputs_arr
                .get(base_idx + 1)
                .and_then(|v| v.get(1))
                .and_then(|v| v.as_str())
                != Some(expected_src.as_str())
            || inputs_arr
                .get(base_idx + 3)
                .and_then(|v| v.get(1))
                .and_then(|v| v.as_str())
                != Some(expected_is_mod.as_str())
            || inputs_arr
                .get(base_idx + 4)
                .and_then(|v| v.get(1))
                .and_then(|v| v.as_str())
                != Some(expected_mod_name.as_str())
            || inputs_arr
                .get(base_idx + 5)
                .and_then(|v| v.get(1))
                .and_then(|v| v.as_str())
                != Some(expected_pkg_id.as_str())
        {
            return false;
        }
        true
    });
    if !trace_matched {
        return None;
    }

    if !clean_stale_ltar_bc() {
        return None;
    }
    Some(actual_olean_digest)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_rebuild_upstream_env_decision_core() {
        // Neither the CLI flag nor the env var: off.
        assert!(!no_rebuild_upstream_from_env(false, None));
        assert!(!no_rebuild_upstream_from_env(false, Some("")));
        assert!(!no_rebuild_upstream_from_env(false, Some("0")));
        assert!(!no_rebuild_upstream_from_env(false, Some("off")));
        assert!(!no_rebuild_upstream_from_env(false, Some(" yes ")));
        // `TURBO_LEAN_NO_REBUILD_UPSTREAM=1` (or `true`, any case, trimmed).
        assert!(no_rebuild_upstream_from_env(false, Some("1")));
        assert!(no_rebuild_upstream_from_env(false, Some(" true ")));
        assert!(no_rebuild_upstream_from_env(false, Some("TRUE")));
        // CLI flag wins regardless of the env var.
        assert!(no_rebuild_upstream_from_env(true, None));
        assert!(no_rebuild_upstream_from_env(true, Some("0")));
    }

    #[test]
    fn no_rebuild_upstream_enabled_reads_process_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved = std::env::var(NO_REBUILD_UPSTREAM_ENV).ok();
        let restore = |saved: &Option<String>| match saved {
            Some(v) => std::env::set_var(NO_REBUILD_UPSTREAM_ENV, v),
            None => std::env::remove_var(NO_REBUILD_UPSTREAM_ENV),
        };
        std::env::remove_var(NO_REBUILD_UPSTREAM_ENV);
        assert!(!no_rebuild_upstream_enabled());
        std::env::set_var(NO_REBUILD_UPSTREAM_ENV, "1");
        assert!(no_rebuild_upstream_enabled());
        std::env::set_var(NO_REBUILD_UPSTREAM_ENV, "0");
        assert!(!no_rebuild_upstream_enabled());
        restore(&saved);
    }

    #[cfg(unix)]
    #[test]
    fn cas_hardlink_predicate_matches_only_read_only_multi_link_files() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_cas_hardlink_pred_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let olean = dir.join("Up.olean");
        fs::write(&olean, b"fakolean")?;
        // Plain lake-built artifact: writable, single link.
        assert!(!olean_installed_as_cas_hardlink(&olean));

        // Second hard link (the CAS blob) alone is not enough while still writable.
        let cas_blob = dir.join("cas_blob");
        fs::hard_link(&olean, &cas_blob)?;
        assert!(!olean_installed_as_cas_hardlink(&olean));

        // CAS-sealed (0444) multi-link artifact: the predicate fires.
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&olean, fs::Permissions::from_mode(0o444))?;
        assert!(olean_installed_as_cas_hardlink(&olean));
        // ... and is observed identically through the CAS-side link.
        assert!(olean_installed_as_cas_hardlink(&cas_blob));

        // A read-only single-link file (e.g. reflink/copy fallback) is not a CAS *hardlink*.
        let lone = dir.join("lone.olean");
        fs::write(&lone, b"fakolean")?;
        fs::set_permissions(&lone, fs::Permissions::from_mode(0o444))?;
        assert!(!olean_installed_as_cas_hardlink(&lone));

        // Directories and missing paths never match.
        assert!(!olean_installed_as_cas_hardlink(&dir));
        assert!(!olean_installed_as_cas_hardlink(&dir.join("missing.olean")));

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// #483.2 / #339 (P10) acceptance: a fully CAS-hardlinked cone builds with ZERO rebuilds
    /// under `--no-rebuild-upstream` (`--frozen-cone`).
    ///
    /// The fixture reproduces the frozen-cone leaf-worker checkout end to end: a three-module
    /// import chain (`Cone.Base` <- `Cone.Mid` <- `Cone.Top`) is built once, then every `.olean`
    /// and `.ilean` is re-installed the way CAS materialization installs blobs (a hardlink shared
    /// with the blob store, sealed `0444`, the blob's mtime far in the past) while the sources,
    /// lakefile and toolchain file are re-stamped newer (a fresh checkout / `git` operation).
    /// Without the flag the bare-build fast path still rejects the tree by mtime ordering (the
    /// red half of the pair); under the flag content hashes (source BLAKE3 + artifact digest +
    /// dep `.olean` interface pins along every import edge) decide, and a native build over the
    /// sealed cone reuses every module in place: `modules_compiled == 0` on a fresh store, with
    /// every sealed hardlink surviving the build inode-identical and still read-only.
    #[cfg(unix)]
    #[test]
    fn frozen_cone_hardlinked_cone_native_build_zero_rebuilds() -> Result<()> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        use std::time::{Duration, SystemTime};

        // Native builds serialize on the env lock + bwrap lock; the flag toggling below
        // therefore happens without re-taking `env_test_lock`.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());

        /// Run `f` with `TURBO_LEAN_NO_REBUILD_UPSTREAM` forced to `enabled`, restoring the
        /// ambient value afterwards (the env lock is held by the caller).
        fn with_flag<R>(enabled: bool, f: impl FnOnce() -> R) -> R {
            let saved = std::env::var(NO_REBUILD_UPSTREAM_ENV).ok();
            if enabled {
                std::env::set_var(NO_REBUILD_UPSTREAM_ENV, "1");
            } else {
                std::env::remove_var(NO_REBUILD_UPSTREAM_ENV);
            }
            let out = f();
            match saved {
                Some(v) => std::env::set_var(NO_REBUILD_UPSTREAM_ENV, v),
                None => std::env::remove_var(NO_REBUILD_UPSTREAM_ENV),
            }
            out
        }

        let dir = std::env::temp_dir().join(format!(
            "turbo_frozen_cone_zero_rebuilds_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Cone"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"frozencone\"\ndefaultTargets = [\"Cone\"]\n[[lean_lib]]\nname = \"Cone\"\nglobs = [\"Cone.+\"]\n",
        )?;
        let srcs = [
            (
                "Cone/Base.lean",
                "def baseVal : Nat := 7\ntheorem base_eq : baseVal = 7 := rfl\n",
            ),
            (
                "Cone/Mid.lean",
                "import Cone.Base\ndef midVal : Nat := baseVal + 1\ntheorem mid_eq : midVal = 8 := rfl\n",
            ),
            (
                "Cone/Top.lean",
                "import Cone.Mid\ntheorem top_eq : midVal + 1 = 9 := rfl\n",
            ),
        ];
        for (rel, body) in srcs {
            fs::write(proj.join(rel), body)?;
        }

        // Build the cone once: materializes the artifacts, the Lake traces and
        // `.lake/build/.turbo_verified_sources.json`.
        let mut store1 = crate::db::TurboStore::open(Some(&dir.join("store1")))?;
        let rep0 =
            build_project_modules_native(&mut store1, &proj, &[], "trusted", 1, false, true, None)?;
        assert_eq!(rep0.modules_total, 3);
        assert_eq!(rep0.modules_compiled, 3);
        assert!(
            proj.join(".lake/build/.turbo_verified_sources.json")
                .is_file(),
            "first build must populate .turbo_verified_sources.json"
        );

        // CAS-materialize the WHOLE cone: every `.olean` / `.ilean` becomes a sealed (0444)
        // hardlink shared with a blob whose mtime carries no local build-ordering information.
        let lib_lean = proj.join(".lake/build/lib/lean");
        let cas_dir = dir.join("cas");
        fs::create_dir_all(&cas_dir)?;
        let mut sealed: Vec<PathBuf> = Vec::new();
        for (rel, _) in srcs {
            let stem = rel.trim_end_matches(".lean");
            for ext in ["olean", "ilean"] {
                let art = lib_lean.join(format!("{stem}.{ext}"));
                assert!(
                    art.is_file(),
                    "first build must materialize {}",
                    art.display()
                );
                let blob = cas_dir.join(format!("{}.{ext}", stem.replace('/', "_")));
                fs::copy(&art, &blob)?;
                {
                    let f = fs::OpenOptions::new().write(true).open(&blob)?;
                    f.set_times(
                        fs::FileTimes::new()
                            .set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(86_400)),
                    )?;
                }
                fs::set_permissions(&blob, fs::Permissions::from_mode(0o444))?;
                fs::remove_file(&art)?;
                fs::hard_link(&blob, &art)?;
                sealed.push(art);
            }
        }
        for art in &sealed {
            if art.extension().is_some_and(|e| e == "olean") {
                assert!(olean_installed_as_cas_hardlink(art));
            }
        }

        // Fresh-checkout skew: identical bytes, newer mtimes, for the sources AND every Lake
        // config file (a checkout stamps them all newer than the frozen artifacts).
        std::thread::sleep(Duration::from_millis(50));
        for rel in [
            "Cone/Base.lean",
            "Cone/Mid.lean",
            "Cone/Top.lean",
            "lakefile.toml",
            "lean-toolchain",
        ] {
            let p = proj.join(rel);
            fs::write(&p, fs::read(&p)?)?;
        }

        let canon_proj = proj.canonicalize()?;
        let mut fhashes = BTreeMap::new();
        for (rel, _) in srcs {
            fhashes.insert(
                rel.to_string(),
                blake3::hash(&fs::read(proj.join(rel))?)
                    .to_hex()
                    .to_string(),
            );
        }

        // Red half of the acceptance pair: without the flag, mtime ordering still rejects the
        // sealed cone (lakefile and toolchain files are newer than every CAS blob mtime)...
        assert!(
            !with_flag(false, || crate::lake_build::are_all_project_oleans_up_to_date(
                &canon_proj,
                &fhashes
            )),
            "mtime ordering must keep rejecting the skewed hardlinked cone without --no-rebuild-upstream"
        );
        // ...and under the flag, content hashes decide.
        assert!(
            with_flag(true, || {
                crate::lake_build::are_all_project_oleans_up_to_date(&canon_proj, &fhashes)
            }),
            "hardlinked cone must be fresh by content hash under --no-rebuild-upstream"
        );

        // THE ACCEPTANCE: 0 rebuilds. A native build over the sealed cone, on a FRESH store (so
        // nothing can be re-materialized out of the action cache), reuses every module in place.
        let pre: Vec<(PathBuf, u64, SystemTime)> = sealed
            .iter()
            .map(|p| {
                let m = fs::metadata(p).expect("sealed artifact must stat");
                (p.clone(), m.ino(), m.modified().expect("mtime"))
            })
            .collect();
        let mut store2 = crate::db::TurboStore::open(Some(&dir.join("store2")))?;
        let rep = with_flag(true, || {
            build_project_modules_native(&mut store2, &proj, &[], "trusted", 1, false, true, None)
        })?;
        assert_eq!(rep.modules_total, 3);
        assert_eq!(
            rep.modules_compiled, 0,
            "frozen hardlinked cone must build with 0 rebuilds"
        );
        assert_eq!(
            rep.modules_cached, 0,
            "nothing may be re-materialized over the sealed cone from a fresh store"
        );
        assert_eq!(
            rep.modules_up_to_date_reused, 3,
            "every cone module must be reused in place"
        );
        for (p, ino, mt) in pre {
            let m = fs::metadata(&p)?;
            assert_eq!(
                m.ino(),
                ino,
                "{} must stay the CAS hardlink (same inode)",
                p.display()
            );
            assert_eq!(m.modified()?, mt, "{} must not be rewritten", p.display());
            assert!(
                m.nlink() > 1 && (m.permissions().mode() & 0o222) == 0,
                "{} must stay sealed read-only",
                p.display()
            );
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    fn make_test_lean_lib(name: &str, globs: Vec<GlobSpec>, needs: Vec<&str>) -> LeanLibConfig {
        LeanLibConfig { src_dir_refused: false,
            name: name.to_string(),
            src_dir: None,
            roots: Vec::new(),
            globs,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: LeanOptionsMap::new(),
            precompile_modules: None,
            platform_independent: None,
            default_facets: Vec::new(),
            is_default_target: false,
            needs: needs.into_iter().map(str::to_string).collect(),
            target_needs: Vec::new(),
            unsupported: None,
            native_unsupported: None,
            lib_name: None,
            link_unsupported: None,
            unread_field: None,
            refused_src_dir: None,
        }
    }

    fn make_test_input(name: &str, path: &str, lake_hash: &str, unsupported: Option<&str>) -> InputTargetConfig {
        InputTargetConfig {
            materialized_output: false,
            name: name.to_string(),
            path: PathBuf::from(path),
            is_dir: true,
            extension: Some("sol".to_string()),
            extensions: None,
            text: true,
            blake3: format!("blake3_{name}"),
            lake_hash: lake_hash.to_string(),
            unsupported: unsupported.map(str::to_string),
        }
    }

    fn make_test_pkg(
        root: PathBuf,
        libs: Vec<LeanLibConfig>,
        inputs: Vec<InputTargetConfig>,
    ) -> PackageConfig {
        PackageConfig { recipes_deferred: None,
            name: "verity".to_string(),
            base_name: "verity".to_string(),
            pkg_root: root,
            config_file_kind: "lean".to_string(),
            src_dir: PathBuf::from("."),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: LeanOptionsMap::new(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs,
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs,
            config_digest: "cfg_digest_test".to_string(),
            pre_recipe_config_digest: "cfg_digest_test".to_string(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        }
    }

    /// `trust_entry` classifies a `@`-prefixed entry before every target list, so a
    /// guillemet-named target (`target «@pkg/evil»`, a library alike) can never make a
    /// package-qualified entry read as the package's own; and it classifies an `extern_lib` by
    /// both spellings `dep_declared_target_names` records (`<extern>` and `<extern>.static`) as
    /// `ExternLibRecipe`, never `NotOwnTarget`.
    #[test]
    fn package_qualified_and_extern_static_entries_classify_before_target_lists() {
        let mut pkg = make_test_pkg(
            std::env::temp_dir(),
            vec![
                make_test_lean_lib("Base", vec![GlobSpec::One("Base".to_string())], vec![]),
                make_test_lean_lib("@evil/lib", vec![], vec![]),
            ],
            Vec::new(),
        );
        pkg.custom_targets = vec!["widgetJs".to_string(), "@evil/tool".to_string()];
        pkg.extern_libs.push(ExternLibConfig {
            name: "ext".to_string(),
            is_dynamic_recipe: true,
            static_artifact_path: None,
            static_artifact_blake3: None,
        });
        // A `@` entry refuses as `PackageQualified` whatever target list carries its name.
        assert!(matches!(
            trust_entry(&pkg, "@evil/tool"),
            TrustEntry::Refused(PinnedTrustRefusal::PackageQualified)
        ));
        assert!(matches!(
            trust_entry(&pkg, "@evil/lib"),
            TrustEntry::Refused(PinnedTrustRefusal::PackageQualified)
        ));
        // Both extern spellings refuse as `ExternLibRecipe`.
        assert!(matches!(
            trust_entry(&pkg, "ext"),
            TrustEntry::Refused(PinnedTrustRefusal::ExternLibRecipe)
        ));
        assert!(matches!(
            trust_entry(&pkg, "ext.static"),
            TrustEntry::Refused(PinnedTrustRefusal::ExternLibRecipe)
        ));
        // The ordinary classifications still hold.
        assert!(matches!(trust_entry(&pkg, "Base"), TrustEntry::Followed));
        assert!(matches!(trust_entry(&pkg, "widgetJs"), TrustEntry::Custom));
        assert!(matches!(
            trust_entry(&pkg, "missing"),
            TrustEntry::Refused(PinnedTrustRefusal::NotOwnTarget)
        ));
        // `.static` of a name that is no extern_lib stays `NotOwnTarget`.
        assert!(matches!(
            trust_entry(&pkg, "missing.static"),
            TrustEntry::Refused(PinnedTrustRefusal::NotOwnTarget)
        ));
    }

    fn write_synthetic_lake_artifacts(
        olean_path: &Path,
        fake_githash: &str,
        inputs_val: serde_json::Value,
        full_trace: bool,
    ) -> Result<()> {
        fs::create_dir_all(olean_path.parent().unwrap())?;
        let mut olean_bytes = vec![0u8; 88];
        olean_bytes[0..5].copy_from_slice(b"olean");
        olean_bytes[5] = 2;
        olean_bytes[6] = 1;
        olean_bytes[7..13].copy_from_slice(b"4.31.0");
        olean_bytes[40..80].copy_from_slice(fake_githash.as_bytes());
        fs::write(olean_path, &olean_bytes)?;
        let ilean_path = olean_path.with_extension("ilean");
        fs::write(&ilean_path, b"{}")?;
        let o_h = lake_hash_bytes(&olean_bytes);
        let i_h = lake_hash_bytes(b"{}");
        fs::write(
            PathBuf::from(format!("{}.hash", olean_path.display())),
            format!("{o_h:016x}"),
        )?;
        fs::write(
            PathBuf::from(format!("{}.hash", ilean_path.display())),
            format!("{i_h:016x}"),
        )?;
        let dep_h = lake_input_hash(&inputs_val)?;
        let mut trace_obj = serde_json::json!({
            "schemaVersion": "2025-09-10",
            "depHash": format!("{dep_h:016x}"),
            "outputs": {
                "m": false,
                "o": [format!("{o_h:016x}.olean")],
                "i": format!("{i_h:016x}.ilean")
            }
        });
        if full_trace {
            trace_obj
                .as_object_mut()
                .unwrap()
                .insert("inputs".to_string(), inputs_val);
        }
        fs::write(
            olean_path.with_extension("trace"),
            serde_json::to_vec(&trace_obj)?,
        )?;
        Ok(())
    }

    #[test]
    fn sound_extra_dep_candidate_libs_dual_homed_covering_and_fail_closed() {
        let mod_name = "Compiler.SolidityImport.AbiByteLanes";
        let inputs = vec![
            make_test_input("smokeSources", "Smoke/src", "1111111111111111", None),
            make_test_input("remappingFixtures", "Smoke/remap", "2222222222222222", None),
            make_test_input("importerSources", "Smoke/imp", "3333333333333333", None),
        ];
        let smoke = make_test_lean_lib(
            "SolidityImportSmoke",
            vec![GlobSpec::One(mod_name.to_string())],
            vec!["smokeSources", "remappingFixtures", "importerSources"],
        );
        let compiler = make_test_lean_lib(
            "Compiler",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec![],
        );

        // verity#3007 order (SolidityImportSmoke first, Compiler second): ONLY SolidityImportSmoke qualifies.
        let pkg_a = make_test_pkg(
            PathBuf::from("/tmp/fake_verity"),
            vec![smoke.clone(), compiler.clone()],
            inputs.clone(),
        );
        let cands_a: Vec<&str> = sound_extra_dep_candidate_libs(&pkg_a, mod_name)
            .expect("covering lib must exist")
            .into_iter()
            .map(|l| l.name.as_str())
            .collect();
        assert_eq!(cands_a, vec!["SolidityImportSmoke"]);

        // Reversed order (Compiler first, SolidityImportSmoke second): STILL only SolidityImportSmoke.
        let pkg_b = make_test_pkg(
            PathBuf::from("/tmp/fake_verity"),
            vec![compiler.clone(), smoke.clone()],
            inputs.clone(),
        );
        let cands_b: Vec<&str> = sound_extra_dep_candidate_libs(&pkg_b, mod_name)
            .expect("covering lib must exist")
            .into_iter()
            .map(|l| l.name.as_str())
            .collect();
        assert_eq!(cands_b, vec!["SolidityImportSmoke"]);

        // Disjoint non-empty needs across two libs -> fails closed (None).
        let lib_x = make_test_lean_lib(
            "LibX",
            vec![GlobSpec::One(mod_name.to_string())],
            vec!["smokeSources"],
        );
        let lib_y = make_test_lean_lib(
            "LibY",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec!["remappingFixtures"],
        );
        let pkg_disjoint = make_test_pkg(
            PathBuf::from("/tmp/fake_verity"),
            vec![lib_x.clone(), lib_y],
            inputs.clone(),
        );
        assert!(
            sound_extra_dep_candidate_libs(&pkg_disjoint, mod_name).is_none(),
            "disjoint non-empty needs must fail closed"
        );

        // Superset covering (LibX needs 1 input, SolidityImportSmoke needs all 3) -> ONLY SolidityImportSmoke.
        let pkg_superset = make_test_pkg(
            PathBuf::from("/tmp/fake_verity"),
            vec![lib_x, smoke.clone()],
            inputs,
        );
        let cands_sup: Vec<&str> = sound_extra_dep_candidate_libs(&pkg_superset, mod_name)
            .expect("superset covering lib must qualify")
            .into_iter()
            .map(|l| l.name.as_str())
            .collect();
        assert_eq!(cands_sup, vec!["SolidityImportSmoke"]);

        // Unsupported required input -> fails closed (None).
        let bad_inputs = vec![
            make_test_input("smokeSources", "Smoke/src", "1111111111111111", None),
            make_test_input(
                "remappingFixtures",
                "Smoke/remap",
                "2222222222222222",
                Some("unsupported filter"),
            ),
            make_test_input("importerSources", "Smoke/imp", "3333333333333333", None),
        ];
        let pkg_unsupported = make_test_pkg(
            PathBuf::from("/tmp/fake_verity"),
            vec![smoke, compiler],
            bad_inputs,
        );
        assert!(
            sound_extra_dep_candidate_libs(&pkg_unsupported, mod_name).is_none(),
            "unsupported required input must fail closed"
        );
    }

    #[test]
    fn dual_homed_trace_verification_accepts_covering_lib_and_rejects_stale_bypass() -> Result<()> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_dual_homed_verity3007_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(tmp.join("Compiler/SolidityImport"))?;
        fs::create_dir_all(tmp.join("Smoke/src"))?;
        fs::create_dir_all(tmp.join("Smoke/remap"))?;
        fs::create_dir_all(tmp.join("Smoke/imp"))?;
        fs::write(tmp.join("Smoke/src/a.sol"), "contract A {}\n")?;
        fs::write(tmp.join("Smoke/remap/b.sol"), "contract B {}\n")?;
        fs::write(tmp.join("Smoke/imp/c.sol"), "contract C {}\n")?;

        let mod_name = "Compiler.SolidityImport.AbiByteLanes";
        let src_path = tmp.join("Compiler/SolidityImport/AbiByteLanes.lean");
        let src_raw = "prelude\ndef abiLane : Nat := 42\n";
        fs::write(&src_path, src_raw)?;

        let fake_githash = "0123456789abcdef0123456789abcdef01234567";
        let inputs = vec![
            make_test_input("smokeSources", "Smoke/src", "1111111111111111", None),
            make_test_input("remappingFixtures", "Smoke/remap", "2222222222222222", None),
            make_test_input("importerSources", "Smoke/imp", "3333333333333333", None),
        ];
        let smoke = make_test_lean_lib(
            "SolidityImportSmoke",
            vec![GlobSpec::One(mod_name.to_string())],
            vec!["smokeSources", "remappingFixtures", "importerSources"],
        );
        let compiler = make_test_lean_lib(
            "Compiler",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec![],
        );

        let build_cfg = |libs: Vec<LeanLibConfig>, inputs: Vec<InputTargetConfig>| ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: fake_githash.to_string(),
            toolchain_lib_lean: tmp.join("tc_lib_lean"),
            toolchain_lib: tmp.join("tc_lib"),
            root_pkg: make_test_pkg(tmp.clone(), libs, inputs),
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "canon_test".to_string(),
            is_untrusted: false,
        };

        // verity#3007 declaration order: SolidityImportSmoke first, Compiler second.
        let cfg = build_cfg(vec![smoke.clone(), compiler.clone()], inputs.clone());
        let spec = resolve_module_in_package(&cfg.root_pkg, true, mod_name)
            .expect("AbiByteLanes must resolve");
        assert_eq!(
            spec.target_name, "Compiler",
            "reproduces verity#3007: resolve_module_in_package picks last lib (Compiler, 0 needs)"
        );

        let olean_path = spec_olean_path(&spec);
        let src_h = lake_hash_text(src_raw);
        let smoke_inputs = build_expected_lake_module_inputs_value(
            &cfg,
            &spec.pkg_root,
            &spec.pkg_name,
            &spec.pkg_base_name,
            "SolidityImportSmoke",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .expect("smoke inputs");
        let compiler_inputs = build_expected_lake_module_inputs_value(
            &cfg,
            &spec.pkg_root,
            &spec.pkg_name,
            &spec.pkg_base_name,
            "Compiler",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .expect("compiler inputs");

        // Build DAG for both declaration orders (SolidityImportSmoke first vs Compiler first).
        let make_dag = |c: &ProjectConfig| -> ModuleDag {
            let targets: Vec<String> = c.root_pkg.libs.iter().map(|l| l.name.clone()).collect();
            build_module_dag(c, &targets).expect("build_module_dag")
        };
        let cfg_rev = build_cfg(vec![compiler.clone(), smoke.clone()], inputs.clone());
        let dag_fwd = make_dag(&cfg);
        let dag_rev = make_dag(&cfg_rev);
        assert_eq!(dag_fwd.nodes[mod_name].target_name, "SolidityImportSmoke");
        assert_eq!(dag_rev.nodes[mod_name].target_name, "SolidityImportSmoke");

        let ws_inputs = workspace_lake_inputs_digest(&cfg)?;

        for full_trace in [true, false] {
            // 1. Trace built by SolidityImportSmoke (with matching live input_dir hashes) MUST BE ACCEPTED
            //    at Site 1 (lake_closure_export_info), Site 2 (are_dag_modules_fresh_by_lake_trace),
            //    and Site 3 (probe_warm_on_disk_module_candidate) in BOTH declaration orders!
            write_synthetic_lake_artifacts(
                &olean_path,
                fake_githash,
                smoke_inputs.clone(),
                full_trace,
            )?;

            let mut cache = LakeClosureCache {
                ignore_mtime_skew: true,
                post_lake_refresh: true,
                ..Default::default()
            };
            let mut visiting = HashSet::new();
            assert!(
                lake_closure_export_info(&cfg, &spec, false, &mut cache, &mut visiting).is_some(),
                "full_trace={full_trace}: trace built by SolidityImportSmoke must be accepted even though spec resolved to Compiler"
            );
            assert!(
                are_dag_modules_fresh_by_lake_trace(&cfg, &dag_fwd),
                "full_trace={full_trace}: DAG verifier (SolidityImportSmoke first) must accept SolidityImportSmoke trace"
            );
            assert!(
                are_dag_modules_fresh_by_lake_trace(&cfg_rev, &dag_rev),
                "full_trace={full_trace}: DAG verifier (Compiler first) must accept SolidityImportSmoke trace"
            );
            for (c, d, label) in [(&cfg, &dag_fwd, "fwd"), (&cfg_rev, &dag_rev, "rev")] {
                let mut exp_memo = HashMap::new();
                let mut probe_manifest_cache = HashMap::new();
                assert!(
                    probe_warm_on_disk_module_candidate(
                        c,
                        d,
                        &d.nodes[mod_name],
                        true,
                        &HashMap::new(),
                        &HashMap::new(),
                        &[],
                        &mut exp_memo,
                        &mut probe_manifest_cache,
                        Some(&ws_inputs),
                        false,
                    )
                    .is_some(),
                    "full_trace={full_trace} ({label}): warm probe must accept SolidityImportSmoke trace"
                );
            }

            // 2. Stale-cache attack: input-blind trace built by Compiler (0 needs) MUST BE REJECTED
            //    at ALL sites in BOTH declaration orders!
            write_synthetic_lake_artifacts(
                &olean_path,
                fake_githash,
                compiler_inputs.clone(),
                full_trace,
            )?;

            let mut cache = LakeClosureCache {
                ignore_mtime_skew: true,
                post_lake_refresh: true,
                ..Default::default()
            };
            let mut visiting = HashSet::new();
            assert!(
                lake_closure_export_info(&cfg, &spec, false, &mut cache, &mut visiting).is_none(),
                "full_trace={full_trace}: input-blind Compiler trace must be REJECTED (stale-cache bypass prevention)"
            );
            assert!(
                !are_dag_modules_fresh_by_lake_trace(&cfg, &dag_fwd),
                "full_trace={full_trace}: DAG verifier (fwd) must REJECT input-blind Compiler trace"
            );
            assert!(
                !are_dag_modules_fresh_by_lake_trace(&cfg_rev, &dag_rev),
                "full_trace={full_trace}: DAG verifier (rev) must REJECT input-blind Compiler trace"
            );
            for (c, d, label) in [(&cfg, &dag_fwd, "fwd"), (&cfg_rev, &dag_rev, "rev")] {
                let mut exp_memo = HashMap::new();
                let mut probe_manifest_cache = HashMap::new();
                assert!(
                    probe_warm_on_disk_module_candidate(
                        c,
                        d,
                        &d.nodes[mod_name],
                        true,
                        &HashMap::new(),
                        &HashMap::new(),
                        &[],
                        &mut exp_memo,
                        &mut probe_manifest_cache,
                        Some(&ws_inputs),
                        false,
                    )
                    .is_none(),
                    "full_trace={full_trace} ({label}): warm probe must REJECT input-blind Compiler trace"
                );
            }
        }

        // 3. Stale input hash: if an input_dir changes on disk (new lake_hash), old SolidityImportSmoke
        //    trace must be REJECTED!
        write_synthetic_lake_artifacts(&olean_path, fake_githash, smoke_inputs, true)?;
        let mut stale_inputs = inputs;
        stale_inputs[0].lake_hash = "aaaaaaaaaaaaaaaa".to_string();
        let cfg_edited = build_cfg(vec![smoke, compiler], stale_inputs);
        let spec_edited = resolve_module_in_package(&cfg_edited.root_pkg, true, mod_name).unwrap();
        let mut cache = LakeClosureCache {
            ignore_mtime_skew: true,
            post_lake_refresh: true,
            ..Default::default()
        };
        let mut visiting = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg_edited, &spec_edited, false, &mut cache, &mut visiting)
                .is_none(),
            "old SolidityImportSmoke trace must be rejected after an input_dir hash changes"
        );

        let _ = fs::remove_dir_all(&tmp);
        Ok(())
    }

    /// The DAG verifier (`are_dag_modules_fresh_by_lake_trace`, through
    /// `find_dirty_modules_in_otherwise_fresh_dag`) and the warm probe
    /// (`probe_warm_on_disk_module_candidate`) never match a library candidate whose
    /// `target_needs` is non-empty, so a package-qualified entry (`@helper/helper-tool`) never
    /// matches there either: traces that every verifier accepts for the library without the entry
    /// are refused once it is recorded, for a `depHash`-only and a full trace alike. This fixture
    /// is a root library, which the pinned-package trust never covers; the clean, git-pinned
    /// dependency case is `test_package_qualified_needs_never_take_the_pinned_package_trust`.
    #[test]
    fn package_qualified_target_needs_never_match_dag_verifier_or_warm_probe() -> Result<()> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_qualified_target_needs_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp)?;
        let mod_name = "Slides";
        let src_path = tmp.join("Slides.lean");
        let src_raw = "prelude\ndef slides : Nat := 1\n";
        fs::write(&src_path, src_raw)?;
        let fake_githash = "0123456789abcdef0123456789abcdef01234567";
        let plain = make_test_lean_lib(mod_name, vec![GlobSpec::One(mod_name.to_string())], vec![]);
        let mut qualified = plain.clone();
        qualified.target_needs = vec!["@helper/helper-tool".to_string()];
        let build_cfg = |lib: LeanLibConfig| ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: fake_githash.to_string(),
            toolchain_lib_lean: tmp.join("tc_lib_lean"),
            toolchain_lib: tmp.join("tc_lib"),
            root_pkg: make_test_pkg(tmp.clone(), vec![lib], Vec::new()),
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "canon_test".to_string(),
            is_untrusted: false,
        };
        let cfg_plain = build_cfg(plain);
        let cfg_qualified = build_cfg(qualified);
        let spec = resolve_module_in_package(&cfg_plain.root_pkg, true, mod_name)
            .expect("Slides must resolve");
        let inputs = build_expected_lake_module_inputs_value(
            &cfg_plain,
            &spec.pkg_root,
            &spec.pkg_name,
            &spec.pkg_base_name,
            mod_name,
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_path,
            lake_hash_text(src_raw),
            Vec::new(),
            &[],
        )
        .expect("expected inputs");
        let dag = build_module_dag(&cfg_plain, &[mod_name.to_string()]).expect("build_module_dag");
        for full_trace in [true, false] {
            write_synthetic_lake_artifacts(
                &spec_olean_path(&spec),
                fake_githash,
                inputs.clone(),
                full_trace,
            )?;
            for (cfg, accepted) in [(&cfg_plain, true), (&cfg_qualified, false)] {
                let label = format!("full_trace={full_trace}, accepted={accepted}");
                let mut cache = LakeClosureCache {
                    ignore_mtime_skew: true,
                    post_lake_refresh: true,
                    ..Default::default()
                };
                let mut visiting = HashSet::new();
                assert_eq!(
                    lake_closure_export_info(cfg, &spec, false, &mut cache, &mut visiting)
                        .is_some(),
                    accepted,
                    "{label}"
                );
                assert_eq!(
                    are_dag_modules_fresh_by_lake_trace(cfg, &dag),
                    accepted,
                    "{label}"
                );
                let ws_inputs = workspace_lake_inputs_digest(cfg)?;
                let mut exp_memo = HashMap::new();
                let mut probe_manifest_cache = HashMap::new();
                let warm = probe_warm_on_disk_module_candidate(
                    cfg,
                    &dag,
                    &dag.nodes[mod_name],
                    true,
                    &HashMap::new(),
                    &HashMap::new(),
                    &[],
                    &mut exp_memo,
                    &mut probe_manifest_cache,
                    Some(&ws_inputs),
                    false,
                );
                assert_eq!(warm.is_some(), accepted, "{label}");
            }
        }
        let _ = fs::remove_dir_all(&tmp);
        Ok(())
    }

    /// Package-qualified `target_needs` are followed through the package's own libraries and
    /// executables: a target that reaches another package's target directly, through a sibling or
    /// through an executable refuses the pinned trust as package-qualified; targets whose names
    /// form a cycle, a target that needs itself included, refuse it as a cycle; a target needing
    /// only siblings without such an entry takes it. Custom targets are not followed (what their
    /// recipes fetch is not read).
    #[test]
    fn package_qualified_target_needs_are_followed_through_own_targets() {
        let lib = |name: &str, target_needs: &[&str]| {
            let mut l = make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
            l.target_needs = target_needs.iter().map(|n| n.to_string()).collect();
            l
        };
        let mut pkg = make_test_pkg(
            PathBuf::from("/tmp/fake_target_needs_closure"),
            vec![
                lib("Base", &[]),
                lib("Own", &["Base"]),
                lib("Direct", &["@helper/tool"]),
                lib("Through", &["Own", "Direct"]),
                lib("ViaExe", &["tool"]),
                lib("CycleA", &["CycleB"]),
                lib("CycleB", &["CycleA"]),
                lib("SelfNeed", &["SelfNeed"]),
                lib("Custom", &["widgetJs"]),
            ],
            Vec::new(),
        );
        pkg.custom_targets = vec!["widgetJs".to_string()];
        pkg.exes.push(LeanExeConfig {
            src_dir_refused: false,
            name: "tool".to_string(),
            exe_name: None,
            src_dir: None,
            root: "Main".to_string(),
            support_interpreter: false,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: LeanOptionsMap::new(),
            platform_independent: None,
            is_default_target: false,
            needs: Vec::new(),
            target_needs: vec!["@helper/+Gen:c".to_string()],
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
            unread_field: None,
            refused_src_dir: None,
        });
        use PinnedTrustRefusal::{Cycle, NotOwnTarget, PackageQualified};
        let refusals = pinned_trust_refusals(&pkg);
        let mut got: Vec<(&str, PinnedTrustRefusal)> =
            refusals.iter().map(|(n, r)| (n.as_str(), *r)).collect();
        got.sort_unstable_by_key(|&(n, _)| n);
        assert_eq!(
            got,
            [
                ("CycleA", Cycle),
                ("CycleB", Cycle),
                ("Direct", PackageQualified),
                ("SelfNeed", Cycle),
                ("Through", PackageQualified),
                ("ViaExe", PackageQualified),
                ("tool", PackageQualified),
            ]
        );
        let needs = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
        for (target_needs, refusal) in [
            (needs(&[]), None),
            (needs(&["Base"]), None),
            (needs(&["Own", "widgetJs"]), None),
            (needs(&["Through"]), Some(PackageQualified)),
            (needs(&["@other/x"]), Some(PackageQualified)),
            (needs(&["SelfNeed"]), Some(Cycle)),
            (needs(&["Base", "helper/tool"]), Some(NotOwnTarget)),
        ] {
            assert_eq!(
                target_needs_pinned_trust_refusal(&pkg, &refusals, &target_needs),
                refusal,
                "{target_needs:?}"
            );
        }
    }

    /// A `target_needs` entry that is not one of the package's own target names fails closed:
    /// Lake resolves a `pkg/target` key written without `@` and a `+Module` key across the
    /// workspace (another package's target or module), a facet or module key on one of the
    /// package's own targets (`Base:static`, `+Base.Mod:c`) is not a target name, and an
    /// undeclared name is nobody's own target, so each refuses the pinned trust, directly and
    /// through a sibling, in the package's refusals and at the candidate that takes or refuses the
    /// trust; a module facet of another package refuses it as package-qualified, and one of the
    /// package's own `extern_lib`s (whose recipe is not read) as such. Each row is read on both
    /// paths that classify an entry: the package's refusals, which classify each target's own
    /// entries and those it reaches, and the candidate, which classifies the entries it needs; a
    /// facet of a refusing target (`Through:static`) refuses on both. The package's own libraries
    /// and custom targets still do not, and a needed library whose module cannot be read refuses it
    /// as unread.
    #[test]
    fn unclassified_target_needs_entries_refuse_the_pinned_trust() {
        let lib = |name: &str, target_needs: &[&str]| {
            let mut l = make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
            l.target_needs = target_needs.iter().map(|n| n.to_string()).collect();
            l
        };
        let root = std::env::temp_dir().join(format!(
            "turbo_unclassified_target_needs_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        // Only `Base` has a source: the modules of `Unread` cannot be listed.
        fs::write(root.join("Base.lean"), "prelude\n").unwrap();
        let mut pkg = make_test_pkg(
            root.clone(),
            vec![
                lib("Base", &[]),
                lib("Slash", &["helper/tool"]),
                lib("Plus", &["+Helper.Mod"]),
                lib("Undeclared", &["missingTarget"]),
                lib("Through", &["Slash"]),
                lib("Own", &["Base", "widgetJs"]),
                lib("OwnFacet", &["Base:static"]),
                lib("OwnModuleFacet", &["+Base.Mod:c"]),
                lib("OtherModule", &["+Other.Mod"]),
                lib("QualifiedModuleFacet", &["@helper/+Gen:c"]),
                lib("Unread", &[]),
                lib("NeedsUnread", &["Unread"]),
                lib("NeedsExtern", &["ext"]),
                lib("ViaExtern", &["NeedsExtern"]),
                lib("ThroughFacet", &["Through:static"]),
                lib("ViaThroughFacet", &["ThroughFacet"]),
            ],
            Vec::new(),
        );
        pkg.custom_targets = vec!["widgetJs".to_string()];
        pkg.extern_libs.push(ExternLibConfig {
            name: "ext".to_string(),
            is_dynamic_recipe: true,
            static_artifact_path: None,
            static_artifact_blake3: None,
        });
        let refusals = pinned_trust_refusals(&pkg);
        let cfg = ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
            toolchain_lib_lean: root.join("tc_lib_lean"),
            toolchain_lib: root.join("tc_lib"),
            root_pkg: pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "canon_test".to_string(),
            is_untrusted: false,
        };
        use PinnedTrustRefusal::{ExternLibRecipe, NotOwnTarget, PackageQualified, UnreadModules};
        // `None`: the candidate has no `target_needs` (matched by hash); else what the pinned
        // grant's read of the module's targets says.
        type Read = Option<Result<(), PinnedTrustRefusal>>;
        let not_own: Read = Some(Err(NotOwnTarget));
        let qualified: Read = Some(Err(PackageQualified));
        let (none, own): (Read, Read) = (None, Some(Ok(())));
        let mut got = Vec::new();
        let mut expected = Vec::new();
        // Both expected columns are STATED per row: the package's named refusal (which follows
        // only the names, never the module reads), then the per-candidate read. A future row
        // writes its own two expectations instead of reworking a copied production split.
        let rows: [(&str, Option<PinnedTrustRefusal>, Read); 16] = [
            ("Base", None, none),
            ("Slash", Some(NotOwnTarget), not_own),
            ("Plus", Some(NotOwnTarget), not_own),
            ("Undeclared", Some(NotOwnTarget), not_own),
            ("Through", Some(NotOwnTarget), not_own),
            ("Own", None, own),
            ("OwnFacet", Some(NotOwnTarget), not_own),
            ("OwnModuleFacet", Some(NotOwnTarget), not_own),
            ("OtherModule", Some(NotOwnTarget), not_own),
            ("QualifiedModuleFacet", Some(PackageQualified), qualified),
            ("Unread", None, none),
            ("NeedsUnread", None, Some(Err(UnreadModules))),
            ("NeedsExtern", Some(ExternLibRecipe), Some(Err(ExternLibRecipe))),
            ("ViaExtern", Some(ExternLibRecipe), Some(Err(ExternLibRecipe))),
            ("ThroughFacet", Some(NotOwnTarget), not_own),
            ("ViaThroughFacet", Some(NotOwnTarget), not_own),
        ];
        for (module, named, trust) in rows {
            let candidates = resolve_trace_target_candidates(
                &cfg,
                &root,
                module,
                false,
                module,
                None,
                &LeanOptionsMap::new(),
                &[],
                &[],
            )
            .expect("candidates");
            let flags: Vec<(String, Read)> = candidates
                .into_iter()
                .map(|c| {
                    let has = c.target_needs_trust == TargetNeedsTrust::HasTargetNeeds;
                    let read = has.then(|| {
                        pinned_trust_targets_refusal(&cfg, &root, &c.target_name, false, module)
                    });
                    (c.target_name, read)
                })
                .collect();
            got.push((module, refusals.get(module).copied(), flags));
            expected.push((module, named, vec![(module.to_string(), trust)]));
        }
        assert_eq!(got, expected);
        let _ = fs::remove_dir_all(&root);
    }

    /// What Lake builds for a followed target beyond its modules' imports refuses the pinned trust
    /// too (measured on Lake v4.37.0-rc2): an executable links the `extern_lib`s of the package
    /// and of every package it depends on; a library links the package's `extern_lib`s into its
    /// shared library and into precompiled modules, but not into its static library or its
    /// `.olean`s; a module imported from another library of the package is built after that
    /// library's own `needs`, through which the trust is followed and refused as before; and a
    /// field the reader does not read (other than `needs`) names what Lake builds or links with
    /// nothing here reading it. A sibling whose only unread field is its `needs` keeps the trust.
    #[test]
    fn followed_targets_refuse_the_pinned_trust_for_what_lake_builds_beyond_imports() {
        let root = std::env::temp_dir().join(format!(
            "turbo_followed_target_builds_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, project, helper) = (root.join("dep"), root.join("app"), root.join("helper"));
        for dir in [&dep, &project, &helper] {
            fs::create_dir_all(dir).unwrap();
        }
        for (module, import) in [
            ("Base", None),
            ("Tool2", Some("Base")),
            ("Prec", None),
            ("Sh", None),
            ("St", None),
            ("Imp", Some("Prec")),
            ("Slides", None),
            ("Mid2", Some("Slides")),
            ("Runs2", None),
            ("Mid5", Some("Runs2")),
            ("Extra", None),
            ("Lnk", None),
            ("OwnN", None),
        ] {
            let import = import.map_or(String::new(), |m| format!("import {m}\n"));
            let path = dep.join(format!("{module}.lean"));
            fs::write(path, format!("prelude\n{import}")).unwrap();
        }
        let lib = |name: &str, target_needs: &[&str]| {
            let mut l = make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
            l.target_needs = target_needs.iter().map(|n| n.to_string()).collect();
            l
        };
        let mut prec = lib("Prec", &[]);
        prec.precompile_modules = Some(true);
        let mut sh = lib("Sh", &[]);
        sh.default_facets = vec!["LeanLib.sharedFacet".to_string()];
        let mut st = lib("St", &[]);
        st.default_facets = vec!["LeanLib.staticFacet".to_string()];
        let mut slides = lib("Slides", &["@helper/tool"]);
        slides.unsupported = Some("Unsupported `needs` package-qualified target".to_string());
        let mut extra = lib("Extra", &[]);
        extra.unsupported = Some("Unsupported `extraDepTargets` on library `Extra`".to_string());
        extra.unread_field = extra.unsupported.clone();
        let mut lnk = lib("Lnk", &[]);
        lnk.link_unsupported = Some("Unsupported `moreLinkObjs` on library `Lnk`".to_string());
        let mut own_n = lib("OwnN", &["Base"]);
        own_n.unsupported = Some("Unsupported `needs` sibling target `Base`".to_string());
        let mut pkg = make_test_pkg(
            dep.clone(),
            vec![
                lib("Base", &[]),
                prec,
                sh,
                st,
                lib("Imp", &[]),
                slides,
                lib("Mid2", &[]),
                lib("Runs2", &["Tool2"]),
                lib("Mid5", &[]),
                extra,
                lnk,
                own_n,
            ],
            Vec::new(),
        );
        pkg.name = "dep".to_string();
        pkg.base_name = "dep".to_string();
        pkg.exes.push(LeanExeConfig {
            src_dir_refused: false,
            name: "Tool2".to_string(),
            exe_name: None,
            src_dir: None,
            root: "Tool2".to_string(),
            support_interpreter: false,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: LeanOptionsMap::new(),
            platform_independent: None,
            is_default_target: false,
            needs: Vec::new(),
            target_needs: Vec::new(),
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
            unread_field: None,
            refused_src_dir: None,
        });
        let mut helper_pkg = make_test_pkg(helper.clone(), vec![lib("Helper", &[])], Vec::new());
        helper_pkg.name = "helper".to_string();
        helper_pkg.base_name = "helper".to_string();
        let ext = ExternLibConfig {
            name: "ext".to_string(),
            is_dynamic_recipe: true,
            static_artifact_path: None,
            static_artifact_blake3: None,
        };
        let root_pkg = make_test_pkg(project.clone(), vec![lib("App", &[])], Vec::new());
        use PinnedTrustRefusal::{ExternLibRecipe, PackageQualified, UnreadTargetConfig};
        let (p, e) = (Ok(()), Err(ExternLibRecipe));
        let (q, u) = (Err(PackageQualified), Err(UnreadTargetConfig));
        // Per row: no `extern_lib` in the workspace, one only in another package, one in the
        // package itself.
        let rows = [
            ("Base", [p, p, p]),
            ("Tool2", [p, e, e]),
            ("Prec", [p, p, e]),
            ("Sh", [p, p, e]),
            ("St", [p, p, p]),
            ("Imp", [p, p, e]),
            ("Mid2", [q, q, q]),
            ("Mid5", [p, e, e]),
            ("Extra", [u, u, u]),
            ("Lnk", [u, u, u]),
            ("OwnN", [p, p, p]),
        ];
        let mut got = Vec::new();
        let mut expected = Vec::new();
        for (variant, (in_helper, in_pkg)) in [(false, false), (true, false), (false, true)]
            .into_iter()
            .enumerate()
        {
            let (mut pkg, mut helper_pkg) = (pkg.clone(), helper_pkg.clone());
            if in_helper {
                helper_pkg.extern_libs.push(ext.clone());
            }
            if in_pkg {
                pkg.extern_libs.push(ext.clone());
            }
            // Distinct configs, as distinct workspaces have.
            pkg.config_digest = format!("followed_builds_{variant}");
            let cfg = ProjectConfig {
                toolchain: "leanprover/lean4:v4.31.0".to_string(),
                lean_bin: PathBuf::from("/nonexistent/lean"),
                lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
                toolchain_lib_lean: root.join("tc_lib_lean"),
                toolchain_lib: root.join("tc_lib"),
                root_pkg: root_pkg.clone(),
                manifest_packages: Vec::new(),
                dep_pkgs: vec![pkg.clone(), helper_pkg],
                canonical_config_digest: format!("followed_builds_canon_{variant}"),
                is_untrusted: false,
            };
            let refusals = pinned_trust_refusals(&pkg);
            // A clean candidate: the rows read what its entries reach.
            let cand = lib("Cand", &[]);
            let cand = Some(TrustCandidate::Lib(&cand));
            for (needed, trust) in rows {
                let target_needs = vec![needed.to_string()];
                let trust_got = target_needs_refusal(&cfg, &pkg, &refusals, cand, &target_needs);
                got.push((variant, needed, trust_got));
                expected.push((variant, needed, trust[variant]));
            }
        }
        assert_eq!(got, expected);
        let _ = fs::remove_dir_all(&root);
    }

    /// The memoized walk reads the project too (whether the package is the root, a root module
    /// that shadows an import, how an import resolves), so two projects that share a dependency
    /// directory do not share an answer: not across project roots with one config digest, nor
    /// across config digests of one root. The memo stays bounded.
    #[test]
    fn followed_target_walk_memo_keys_on_the_project() {
        let root = std::env::temp_dir().join(format!(
            "turbo_followed_target_memo_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, shadowing, plain) = (root.join("dep"), root.join("app1"), root.join("app2"));
        for dir in [&dep, &shadowing, &plain] {
            fs::create_dir_all(dir).unwrap();
        }
        fs::write(dep.join("Sib.lean"), "prelude\nimport Shadow\n").unwrap();
        fs::write(dep.join("Shadow.lean"), "prelude\n").unwrap();
        fs::write(shadowing.join("Shadow.lean"), "prelude\n").unwrap();
        let lib =
            |name: &str| make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
        let mut pkg = make_test_pkg(dep.clone(), vec![lib("Sib"), lib("Shadow")], Vec::new());
        pkg.name = "dep".to_string();
        pkg.base_name = "dep".to_string();
        pkg.config_digest = "followed_memo_dep".to_string();
        let cfg = |project: &Path, digest: &str| ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
            toolchain_lib_lean: root.join("tc_lib_lean"),
            toolchain_lib: root.join("tc_lib"),
            root_pkg: make_test_pkg(project.to_path_buf(), vec![lib("Shadow")], Vec::new()),
            manifest_packages: Vec::new(),
            dep_pkgs: vec![pkg.clone()],
            canonical_config_digest: digest.to_string(),
            is_untrusted: false,
        };
        let refusals = pinned_trust_refusals(&pkg);
        let needs = vec!["Sib".to_string()];
        let outside = Err(PinnedTrustRefusal::ImportsOutsidePackage);
        let cand = lib("Cand");
        let cand = Some(TrustCandidate::Lib(&cand));
        let trust = |cfg: &ProjectConfig| target_needs_refusal(cfg, &pkg, &refusals, cand, &needs);
        // The root package's own `Shadow` shadows the dependency's, so `Sib` imports outside it.
        assert_eq!(trust(&cfg(&shadowing, "followed_memo_a")), outside);
        // Another root, the same config digest: the import is the dependency's own.
        let plain_cfg = cfg(&plain, "followed_memo_a");
        assert_eq!(trust(&plain_cfg), Ok(()));
        // The first root without its `Shadow`, read again under a new config digest.
        fs::remove_file(shadowing.join("Shadow.lean")).unwrap();
        let edited = cfg(&shadowing, "followed_memo_b");
        assert_eq!(trust(&edited), Ok(()));
        // (The stale-grant case - the same root, digest and window refusing once `Shadow`
        // returns - is `followed_target_walk_memo_never_serves_a_stale_grant`'s own; this test
        // keeps the key dimensions and the cap.)
        // Every distinct key is a new entry; the map never holds more than its cap. Each missing
        // root must REFUSE: only an Err is cached (an Ok would insert nothing and let the cap
        // assertion pass vacuously over an empty map).
        for i in 0..OWN_TARGETS_MEMO_CAP + 8 {
            let mut other = pkg.clone();
            other.pkg_root = root.join(format!("missing_{i}"));
            assert_eq!(
                own_targets_refusal_memo(&plain_cfg, &other, &refusals, &["Sib"]),
                Err(PinnedTrustRefusal::UnreadModules),
                "missing_{i}"
            );
        }
        let memo = OWN_TARGETS_MEMO.get();
        let len = memo.map_or(0, |m| m.lock().map_or(0, |g| g.len()));
        assert!(
            len > 0 && len <= OWN_TARGETS_MEMO_CAP,
            "after {} cached refusals the cap branch must have run and kept entries: {len}",
            OWN_TARGETS_MEMO_CAP + 8
        );
        // The key keeps `pkg.pkg_root`: a fresh root whose `Sib.lean` reads cleanly answers
        // `Ok` right after the misses above cached their refusals. A key without the package
        // root would make every `missing_{i}` call share one entry, serve its cached `Err`
        // here, and keep `len` at 1 through the cap assertion.
        let readable = root.join("readable_sib");
        fs::create_dir_all(&readable).unwrap();
        fs::write(readable.join("Sib.lean"), "prelude\n").unwrap();
        let mut fresh = pkg.clone();
        fresh.pkg_root = readable;
        assert_eq!(
            own_targets_refusal_memo(&plain_cfg, &fresh, &refusals, &["Sib"]),
            Ok(()),
            "a readable root must not be served another root's cached refusal"
        );
        // The cap branch EVICTS (the map is cleared at the cap, so `missing_0`'s entry is gone
        // after {CAP}+8 distinct inserts): made readable, the first root recomputes `Ok`
        // instead of being served its stale refusal.
        let first_root = root.join("missing_0");
        fs::create_dir_all(&first_root).unwrap();
        fs::write(first_root.join("Sib.lean"), "prelude\n").unwrap();
        let mut first = pkg.clone();
        first.pkg_root = first_root;
        assert_eq!(
            own_targets_refusal_memo(&plain_cfg, &first, &refusals, &["Sib"]),
            Ok(()),
            "an entry the cap evicted recomputes instead of serving the stale refusal"
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// The walk's memo never serves a stale grant: under one project root, one config digest and
    /// one memo window, a root module added after a read that passed (it shadows an import of a
    /// followed target) refuses the next read.
    #[test]
    fn followed_target_walk_memo_never_serves_a_stale_grant() {
        let root = std::env::temp_dir().join(format!(
            "turbo_followed_target_stale_ok_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, project) = (root.join("dep"), root.join("app"));
        for dir in [&dep, &project] {
            fs::create_dir_all(dir).unwrap();
        }
        fs::write(dep.join("Sib.lean"), "prelude\nimport Shadow\n").unwrap();
        fs::write(dep.join("Shadow.lean"), "prelude\n").unwrap();
        let lib =
            |name: &str| make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
        let mut pkg = make_test_pkg(dep.clone(), vec![lib("Sib"), lib("Shadow")], Vec::new());
        pkg.name = "dep".to_string();
        pkg.base_name = "dep".to_string();
        pkg.config_digest = "followed_stale_ok_dep".to_string();
        let cfg = ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
            toolchain_lib_lean: root.join("tc_lib_lean"),
            toolchain_lib: root.join("tc_lib"),
            root_pkg: make_test_pkg(project.clone(), vec![lib("Shadow")], Vec::new()),
            manifest_packages: Vec::new(),
            dep_pkgs: vec![pkg.clone()],
            canonical_config_digest: "followed_stale_ok".to_string(),
            is_untrusted: false,
        };
        let refusals = pinned_trust_refusals(&pkg);
        let first = own_targets_refusal_memo(&cfg, &pkg, &refusals, &["Sib"]);
        fs::write(project.join("Shadow.lean"), "prelude\n").unwrap();
        let second = own_targets_refusal_memo(&cfg, &pkg, &refusals, &["Sib"]);
        let want = (Ok(()), Err(PinnedTrustRefusal::ImportsOutsidePackage));
        assert_eq!((first, second), want);
        let _ = fs::remove_dir_all(&root);
    }

    /// The candidate passes the refusals of a target it needs, and the walk resolves an import the
    /// way Lake does. Rows per workspace variant (no `extern_lib`; one in another package; one in
    /// the package; an unread field of the package itself, `unsupported`, `link_unsupported` or
    /// `native_unsupported`):
    /// - a candidate library with an unread field of its own refuses as unread;
    /// - a precompiling candidate refuses where the package declares an `extern_lib`;
    /// - a candidate executable refuses where any package of the workspace declares one; Lake
    ///   never builds an executable for an import, so this arm keeps the one rule for every
    ///   target rather than closing a reach an import could make;
    /// - a package-level unread field refuses every candidate of the package;
    /// - an import Lake resolves to the library covering the module, never to an executable whose
    ///   root it is (Lake's `findModule?` reads libraries only), takes that library's refusal,
    ///   and an import that a library needing nothing covers keeps the trust;
    /// - a library deserialized from a stored config that predates the unread-field record
    ///   refuses as unread.
    #[test]
    fn candidate_config_and_lake_import_resolution_take_the_refusals() {
        let root = std::env::temp_dir().join(format!(
            "turbo_candidate_config_refusals_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, project, helper) = (root.join("dep"), root.join("app"), root.join("helper"));
        for dir in [&dep, &project, &helper] {
            fs::create_dir_all(dir).unwrap();
        }
        for (module, import) in [
            ("Base", None),
            ("CandOk", None),
            ("CandExtra", None),
            ("CandPrec", None),
            ("CandTool", None),
            ("N9", Some("X9")),
            ("X9", None),
            ("M9", Some("Y9")),
            ("Y9", None),
            ("Stored", None),
            ("Reach", None),
            ("CustOk", None),
            ("CustPrec", None),
            ("CustExtra", None),
            ("CustStored", None),
            ("CustTool", None),
        ] {
            let import = import.map_or(String::new(), |m| format!("import {m}\n"));
            fs::write(
                dep.join(format!("{module}.lean")),
                format!("prelude\n{import}"),
            )
            .unwrap();
        }
        let with_unread = |mut lib: LeanLibConfig, why: &str| -> LeanLibConfig {
            lib.unread_field = Some(why.to_string());
            lib
        };
        let lib = |name: &str, glob: &str, target_needs: &[&str]| {
            let mut l = make_test_lean_lib(name, vec![GlobSpec::One(glob.to_string())], vec![]);
            l.target_needs = target_needs.iter().map(|n| n.to_string()).collect();
            l
        };
        let mut cand_extra = lib("CandExtra", "CandExtra", &["Base"]);
        cand_extra.unsupported =
            Some("Unsupported value for lean_lib field `extraDepTargets`".into());
        let cand_extra = with_unread(
            cand_extra,
            "Unsupported value for lean_lib field `extraDepTargets`",
        );
        let mut cand_prec = lib("CandPrec", "CandPrec", &["Base"]);
        cand_prec.precompile_modules = Some(true);
        // A stored config written before the unread-field record existed: the key is absent.
        let stored_form = |l: LeanLibConfig| {
            let mut v = serde_json::to_value(l).unwrap();
            v.as_object_mut().unwrap().remove("unread_field");
            serde_json::from_value::<LeanLibConfig>(v).unwrap()
        };
        let stored = stored_form(lib("Stored", "Stored", &[]));
        // Candidates that need only the package's custom target (ProofWidgets' shape).
        let cust = |name: &str| lib(name, name, &["widgetJsAll"]);
        let mut cust_prec = cust("CustPrec");
        cust_prec.precompile_modules = Some(true);
        let cust_extra = with_unread(
            cust("CustExtra"),
            "Unsupported value for lean_lib field `extraDepTargets`",
        );
        let mut base_pkg = make_test_pkg(
            dep.clone(),
            vec![
                lib("Base", "Base", &[]),
                lib("CandOk", "CandOk", &["Base"]),
                cand_extra,
                cand_prec,
                lib("N9", "N9", &[]),
                lib("B9", "X9", &["@helper/tool"]),
                lib("M9", "M9", &[]),
                lib("C9", "Y9", &[]),
                stored,
                cust("CustOk"),
                cust_prec,
                cust_extra,
                stored_form(cust("CustStored")),
            ],
            Vec::new(),
        );
        base_pkg.name = "dep".to_string();
        base_pkg.base_name = "dep".to_string();
        base_pkg.custom_targets.push("widgetJsAll".to_string());
        base_pkg.exes.push(LeanExeConfig {
            src_dir_refused: false,
            name: "CandTool".to_string(),
            exe_name: None,
            src_dir: None,
            root: "CandTool".to_string(),
            support_interpreter: false,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: LeanOptionsMap::new(),
            platform_independent: None,
            is_default_target: false,
            needs: Vec::new(),
            target_needs: vec!["Base".to_string()],
            unsupported: Some("Unsupported `needs` sibling target `Base`".to_string()),
            native_unsupported: None,
            link_unsupported: None,
            unread_field: None,
            refused_src_dir: None,
        });
        let mut e9 = base_pkg.exes[0].clone();
        e9.name = "E9".to_string();
        e9.root = "X9".to_string();
        e9.target_needs = Vec::new();
        e9.unsupported = None;
        // The no-needs control: `Y9` is also an executable's root, and the library covering it
        // needs nothing.
        let mut e10 = e9.clone();
        e10.name = "E10".to_string();
        e10.root = "Y9".to_string();
        let mut cust_tool = base_pkg.exes[0].clone();
        cust_tool.name = "CustTool".to_string();
        cust_tool.root = "CustTool".to_string();
        cust_tool.target_needs = vec!["widgetJsAll".to_string()];
        // The clone carries `CandTool`'s `unsupported` record; this row's refusal must come
        // from its own `target_needs`, not a fixture leftover.
        cust_tool.unsupported = None;
        base_pkg.exes.push(e9);
        base_pkg.exes.push(e10);
        base_pkg.exes.push(cust_tool);
        let mut helper_pkg = make_test_pkg(
            helper.clone(),
            vec![lib("Helper", "Helper", &[])],
            Vec::new(),
        );
        helper_pkg.name = "helper".to_string();
        helper_pkg.base_name = "helper".to_string();
        let ext = ExternLibConfig {
            name: "ext".to_string(),
            is_dynamic_recipe: true,
            static_artifact_path: None,
            static_artifact_blake3: None,
        };
        let root_pkg = make_test_pkg(project.clone(), vec![lib("App", "App", &[])], Vec::new());
        use PinnedTrustRefusal::{ExternLibRecipe, PackageQualified, UnreadTargetConfig};
        let (p, e, u, q) = (
            Ok(()),
            Err(ExternLibRecipe),
            Err(UnreadTargetConfig),
            Err(PackageQualified),
        );
        // Candidates, then the reached rows (a target needing N9, M9 or Stored), then candidates
        // that need only the package's custom target. The package's link and native fields
        // refuse only a candidate or reached target that links or precompiles; a field of the
        // package the reader did not read refuses only a candidate whose entries reach the
        // package's own targets.
        // Variants: none, helper extern, package extern, package unsupported, link, native.
        let rows: [(&str, [Result<(), PinnedTrustRefusal>; 6]); 12] = [
            ("CandOk", [p, p, p, u, p, p]),
            ("CandExtra", [u, u, u, u, u, u]),
            ("CandPrec", [p, p, e, u, u, u]),
            ("CandTool", [p, e, e, u, u, u]),
            ("needs N9", [q, q, q, u, q, q]),
            ("needs M9", [p, p, p, u, p, p]),
            ("needs Stored", [u, u, u, u, u, u]),
            ("CustOk", [p, p, p, p, p, p]),
            ("CustPrec", [p, p, e, p, u, u]),
            ("CustExtra", [u, u, u, u, u, u]),
            ("CustStored", [u, u, u, u, u, u]),
            ("CustTool", [p, e, e, p, u, u]),
        ];
        let mut got = Vec::new();
        let mut expected = Vec::new();
        for variant in 0..6 {
            let mut pkg = base_pkg.clone();
            let mut helper_pkg = helper_pkg.clone();
            match variant {
                1 => helper_pkg.extern_libs.push(ext.clone()),
                2 => pkg.extern_libs.push(ext.clone()),
                3 => {
                    pkg.unsupported =
                        Some("Unsupported value for package field `extraDepTargets`".into())
                }
                4 => pkg.link_unsupported = Some("Unsupported `moreLinkArgs` on package".into()),
                5 => pkg.native_unsupported = Some("Unsupported `moreLeancArgs` on package".into()),
                _ => {}
            }
            pkg.config_digest = format!("candidate_config_{variant}");
            let cfg = ProjectConfig {
                toolchain: "leanprover/lean4:v4.31.0".to_string(),
                lean_bin: PathBuf::from("/nonexistent/lean"),
                lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
                toolchain_lib_lean: root.join("tc_lib_lean"),
                toolchain_lib: root.join("tc_lib"),
                root_pkg: root_pkg.clone(),
                manifest_packages: Vec::new(),
                dep_pkgs: vec![pkg.clone(), helper_pkg],
                canonical_config_digest: format!("candidate_config_canon_{variant}"),
                is_untrusted: false,
            };
            for (row, trust) in &rows {
                // The candidate carries only its marker; the grant's read gives the refusal.
                let (rcfg, target, is_exe) = match *row {
                    "CandTool" | "CustTool" => (cfg.clone(), *row, true),
                    "needs N9" | "needs M9" | "needs Stored" => {
                        let needed = row.trim_start_matches("needs ").to_string();
                        // The reached rows read through a candidate that needs only them.
                        let mut cpkg = pkg.clone();
                        cpkg.libs.push(lib("Reach", "Reach", &[needed.as_str()]));
                        cpkg.config_digest.push_str(row);
                        let mut ccfg = cfg.clone();
                        ccfg.dep_pkgs[0] = cpkg;
                        ccfg.canonical_config_digest.push_str(row);
                        (ccfg, "Reach", false)
                    }
                    module => (cfg.clone(), module, false),
                };
                let marker = resolve_trace_target_candidates(
                    &rcfg,
                    &dep,
                    target,
                    is_exe,
                    target,
                    None,
                    &LeanOptionsMap::new(),
                    &[],
                    &[],
                )
                .and_then(|c| c.first().map(|c| c.target_needs_trust));
                let granted = pinned_trust_targets_refusal(&rcfg, &dep, target, is_exe, target);
                got.push((variant, *row, marker, granted));
                let has = Some(TargetNeedsTrust::HasTargetNeeds);
                expected.push((variant, *row, has, trust[variant]));
            }
        }
        assert_eq!(got, expected);
        let _ = fs::remove_dir_all(&root);
    }

    /// Every production line that names the `HasTargetNeeds` marker, the candidate's marker
    /// field (so every comparison shape, `!= NoTargetNeeds` included, is a named read) or the pin
    /// decision, as `item: token` by enclosing top-level item (comments and the `tests` module
    /// skipped). The scan stops at the file's first `#[cfg(test)] mod tests {` marker, so a
    /// production item written below it is not read.
    fn pin_trust_census(src: &str) -> Vec<String> {
        let prod = src
            .split("\n#[cfg(test)]\nmod tests {")
            .next()
            .unwrap_or(src);
        let tokens = [
            "HasTargetNeeds",
            "spec_in_clean_git_pinned_manifest_package",
            "target_needs_trust",
            "matchable_by_hash",
        ];
        let mut item = String::from("<file>");
        let mut out = Vec::new();
        for line in prod.lines() {
            let code = line.trim_start();
            if code.starts_with("//") {
                continue;
            }
            if !line.starts_with(char::is_whitespace) {
                let words: Vec<&str> = line.split_whitespace().collect();
                let head = words
                    .windows(2)
                    .find(|w| matches!(w[0], "fn" | "enum" | "struct"))
                    .map(|w| {
                        w[1].split(|c: char| !(c.is_alphanumeric() || c == '_'))
                            .next()
                    });
                if let Some(Some(name)) = head {
                    item = name.to_string();
                }
            }
            for token in tokens {
                for _ in code.matches(token) {
                    out.push(format!("{item}: {token}"));
                }
            }
        }
        out
    }

    /// The census of the pinned trust (H1's class): the trust is granted in one place,
    /// `pinned_trust_grant`, the only caller of the pin decision (private to this file, so the
    /// compiler holds that for every other file), and the `HasTargetNeeds` marker is named only
    /// where it is made (the enum, `needs_marker`, the candidates' builder) and by the grant. The
    /// candidate's marker field is private, so another file reads it only through
    /// `matchable_by_hash` - whose callers are therefore census tokens too, pinned per file
    /// below: a wrapper that grants on `!matchable_by_hash()` is a second grant site, and the
    /// token names it wherever it appears. A new site that names any of them fails this test;
    /// the planted controls prove it fires. The files read are the fixed list below, so a new
    /// submodule is not read until it is added to it.
    #[test]
    fn pinned_trust_is_granted_in_one_place() {
        let freshness = include_str!("freshness.rs");
        let want = [
            "TraceTargetCandidate: target_needs_trust",
            "TraceTargetCandidate: matchable_by_hash",
            "TraceTargetCandidate: target_needs_trust",
            "TargetNeedsTrust: HasTargetNeeds",
            "resolve_trace_target_candidates: target_needs_trust",
            "resolve_trace_target_candidates: target_needs_trust",
            "resolve_trace_target_candidates: target_needs_trust",
            "resolve_trace_target_candidates: target_needs_trust",
            "resolve_trace_target_candidates: HasTargetNeeds",
            "needs_marker: HasTargetNeeds",
            "spec_in_clean_git_pinned_manifest_package: spec_in_clean_git_pinned_manifest_package",
            "pinned_trust_grant: HasTargetNeeds",
            "pinned_trust_grant: target_needs_trust",
            "pinned_trust_grant: spec_in_clean_git_pinned_manifest_package",
            "lake_closure_export_info_inner: matchable_by_hash",
            "lake_closure_export_info_inner: matchable_by_hash",
            "find_dirty_modules_in_otherwise_fresh_dag_with_diag: matchable_by_hash",
            "find_dirty_modules_in_otherwise_fresh_dag_with_diag: matchable_by_hash",
            "probe_warm_on_disk_module_candidate: matchable_by_hash",
            "probe_warm_on_disk_module_candidate: matchable_by_hash",
        ];
        assert_eq!(pin_trust_census(freshness), want);
        // Every other file of the module builder and its readers, `host_effects.rs` and
        // `dep_cone.rs` included, each with its PINNED caller list (empty for most): a new
        // reader of the marker, by any name, moves its file's list.
        for (file, src, want) in [
            ("module_builder.rs", include_str!("../module_builder.rs"), &[][..]),
            ("dag.rs", include_str!("dag.rs"), &[][..]),
            ("dep_cone.rs", include_str!("dep_cone.rs"), &[][..]),
            ("host_effects.rs", include_str!("host_effects.rs"), &[][..]),
            (
                "publish.rs",
                include_str!("publish.rs"),
                &[
                    "seed_verified_fresh_modules_into_disposable_snapshot_with_diag: matchable_by_hash",
                    "seed_verified_fresh_modules_into_disposable_snapshot_with_diag: matchable_by_hash",
                ][..],
            ),
            ("pr_verify.rs", include_str!("../pr_verify.rs"), &[][..]),
            (
                "lake_build/build.rs",
                include_str!("../lake_build/build.rs"),
                &[][..],
            ),
            (
                "lake_build/cache.rs",
                include_str!("../lake_build/cache.rs"),
                &[][..],
            ),
            ("lake_build/env.rs", include_str!("../lake_build/env.rs"), &[][..]),
            (
                "lake_build/freshness.rs",
                include_str!("../lake_build/freshness.rs"),
                &[][..],
            ),
            (
                "lake_build/impact.rs",
                include_str!("../lake_build/impact.rs"),
                &[][..],
            ),
            (
                "lake_build/policy.rs",
                include_str!("../lake_build/policy.rs"),
                &[][..],
            ),
        ] {
            assert_eq!(pin_trust_census(src), want, "{file}");
        }
        // Must-fail controls: a new reader of the marker, a reader that compares the field with
        // `NoTargetNeeds` only, and a second pin decision in the closure export, each change the
        // census.
        let marker = "\n#[cfg(test)]\nmod tests {";
        let (prod, rest) = freshness
            .split_once(marker)
            .expect("the tests module marker");
        let planted_reader = format!(
            "{prod}\nfn planted_reader(c: &TraceTargetCandidate) -> bool {{\n    \
             c.target_needs_trust == TargetNeedsTrust::HasTargetNeeds\n}}\n{marker}{rest}"
        );
        let head = "\npub(super) fn lake_closure_export_info_inner(";
        let planted_decision = freshness.replacen(
            head,
            &format!(
                "{head}\n    let _ = spec_in_clean_git_pinned_manifest_package(cfg, spec, cache);"
            ),
            1,
        );
        let planted_shape = format!(
            "{prod}\nfn planted_shape(c: &TraceTargetCandidate) -> bool {{\n    \
             c.target_needs_trust != TargetNeedsTrust::NoTargetNeeds\n}}\n{marker}{rest}"
        );
        // The wrapper route: `!matchable_by_hash()` reads the same marker without naming it.
        let planted_wrapper = format!(
            "{prod}\nfn planted_wrapper(c: &TraceTargetCandidate) -> bool {{\n    \
             !c.matchable_by_hash()\n}}\n{marker}{rest}"
        );
        assert_ne!(planted_decision, freshness, "the closure export head");
        for planted in [planted_reader, planted_shape, planted_wrapper, planted_decision] {
            assert_ne!(pin_trust_census(&planted), want);
        }
    }

    /// A candidate whose config the package does not declare (no library or executable of the
    /// spec's name for the module) refuses the pinned trust when it has `target_needs`: there is
    /// no config to read its refusals from. With none it is matched by hash, as before.
    #[test]
    fn an_undeclared_candidate_with_target_needs_refuses_the_pinned_trust() {
        let root = std::env::temp_dir().join(format!(
            "turbo_undeclared_candidate_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, project) = (root.join("dep"), root.join("app"));
        for dir in [&dep, &project] {
            fs::create_dir_all(dir).unwrap();
        }
        fs::write(dep.join("Base.lean"), "prelude\n").unwrap();
        fs::write(dep.join("Loose.lean"), "prelude\n").unwrap();
        let lib =
            |name: &str| make_test_lean_lib(name, vec![GlobSpec::One(name.to_string())], vec![]);
        let mut pkg = make_test_pkg(dep.clone(), vec![lib("Base")], Vec::new());
        pkg.name = "dep".to_string();
        pkg.base_name = "dep".to_string();
        let cfg = ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
            toolchain_lib_lean: root.join("tc_lib_lean"),
            toolchain_lib: root.join("tc_lib"),
            root_pkg: make_test_pkg(project.clone(), vec![lib("App")], Vec::new()),
            manifest_packages: Vec::new(),
            dep_pkgs: vec![pkg],
            canonical_config_digest: "undeclared_candidate".to_string(),
            is_untrusted: false,
        };
        let mut got = Vec::new();
        for (target, is_exe, needs) in [
            ("Ghost", false, vec!["Base".to_string()]),
            ("GhostExe", true, vec!["Base".to_string()]),
            ("Ghost", false, Vec::new()),
        ] {
            let trust = resolve_trace_target_candidates(
                &cfg,
                &dep,
                target,
                is_exe,
                "Loose",
                None,
                &LeanOptionsMap::new(),
                &[],
                &needs,
            )
            .and_then(|c| c.first().map(|c| c.target_needs_trust));
            let granted = pinned_trust_targets_refusal(&cfg, &dep, target, is_exe, "Loose");
            got.push(format!("{target} {}: {trust:?} {granted:?}", needs.len()));
        }
        let want = [
            "Ghost 1: Some(HasTargetNeeds) Err(UnknownTarget)",
            "GhostExe 1: Some(HasTargetNeeds) Err(UnknownTarget)",
            "Ghost 0: Some(NoTargetNeeds) Err(UnknownTarget)",
        ];
        assert_eq!(got, want);
        let _ = fs::remove_dir_all(&root);
    }

    /// An import two dependency packages both cover refuses the trust (the walk does not pick
    /// between them, where Lake's `findModule?` would), and the same import covered by the
    /// walked package alone does not; the grant's own read refuses the same way.
    #[test]
    fn an_import_two_dependency_packages_cover_refuses_the_pinned_trust() {
        let root = std::env::temp_dir().join(format!(
            "turbo_two_dep_cover_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let (dep, project, other) = (root.join("dep"), root.join("app"), root.join("other"));
        for dir in [&dep, &project, &other] {
            fs::create_dir_all(dir).unwrap();
        }
        fs::write(dep.join("Base.lean"), "prelude\nimport Shared\n").unwrap();
        fs::write(dep.join("Shared.lean"), "prelude\n").unwrap();
        fs::write(dep.join("Cand.lean"), "prelude\n").unwrap();
        fs::write(other.join("Shared.lean"), "prelude\n").unwrap();
        let lib = |name: &str, glob: &str, target_needs: &[&str]| {
            let mut l = make_test_lean_lib(name, vec![GlobSpec::One(glob.to_string())], vec![]);
            l.target_needs = target_needs.iter().map(|n| n.to_string()).collect();
            l
        };
        let mut pkg = make_test_pkg(
            dep.clone(),
            vec![
                lib("Base", "Base", &[]),
                lib("SharedD", "Shared", &[]),
                lib("Cand", "Cand", &["Base"]),
            ],
            Vec::new(),
        );
        pkg.name = "dep".to_string();
        pkg.base_name = "dep".to_string();
        let mut other_pkg = make_test_pkg(
            other.clone(),
            vec![lib("SharedO", "Shared", &[])],
            Vec::new(),
        );
        other_pkg.name = "other".to_string();
        other_pkg.base_name = "other".to_string();
        let root_pkg = make_test_pkg(project.clone(), vec![lib("App", "App", &[])], Vec::new());
        let mut got = Vec::new();
        for (case, deps) in [
            ("two packages", vec![pkg.clone(), other_pkg]),
            ("one package", vec![pkg.clone()]),
        ] {
            let cfg = ProjectConfig {
                toolchain: "leanprover/lean4:v4.31.0".to_string(),
                lean_bin: PathBuf::from("/nonexistent/lean"),
                lean_githash: "0123456789abcdef0123456789abcdef01234567".to_string(),
                toolchain_lib_lean: root.join("tc_lib_lean"),
                toolchain_lib: root.join("tc_lib"),
                root_pkg: root_pkg.clone(),
                manifest_packages: Vec::new(),
                dep_pkgs: deps,
                canonical_config_digest: format!("two_dep_cover_{case}"),
                is_untrusted: false,
            };
            let trust = resolve_trace_target_candidates(
                &cfg,
                &dep,
                "Cand",
                false,
                "Cand",
                None,
                &LeanOptionsMap::new(),
                &[],
                &[],
            )
            .and_then(|c| c.first().map(|c| c.target_needs_trust));
            let granted = pinned_trust_targets_refusal(&cfg, &dep, "Cand", false, "Cand");
            got.push((case, trust, granted));
        }
        let has = Some(TargetNeedsTrust::HasTargetNeeds);
        let want = vec![
            (
                "two packages",
                has,
                Err(PinnedTrustRefusal::ImportsOutsidePackage),
            ),
            ("one package", has, Ok(())),
        ];
        assert_eq!(got, want);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn dual_homed_disjoint_needs_and_mismatched_options_args_fail_closed() -> Result<()> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_dual_homed_fail_closed_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(tmp.join("Compiler/SolidityImport"))?;

        let mod_name = "Compiler.SolidityImport.AbiByteLanes";
        let src_path = tmp.join("Compiler/SolidityImport/AbiByteLanes.lean");
        let src_raw = "prelude\ndef abiLane : Nat := 7\n";
        fs::write(&src_path, src_raw)?;
        let src_h = lake_hash_text(src_raw);
        let fake_githash = "fedcba9876543210fedcba9876543210fedcba98";

        let inputs = vec![
            make_test_input("inA", "Smoke/a", "1111111111111111", None),
            make_test_input("inB", "Smoke/b", "2222222222222222", None),
        ];

        let build_cfg = |libs: Vec<LeanLibConfig>| ProjectConfig {
            toolchain: "leanprover/lean4:v4.31.0".to_string(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_githash: fake_githash.to_string(),
            toolchain_lib_lean: tmp.join("tc_lib_lean"),
            toolchain_lib: tmp.join("tc_lib"),
            root_pkg: make_test_pkg(tmp.clone(), libs, inputs.clone()),
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "canon_test".to_string(),
            is_untrusted: false,
        };

        // Case A: Disjoint non-empty needs across two libs -> fails closed on BOTH full & depHash-only traces.
        let lib_a = make_test_lean_lib(
            "LibA",
            vec![GlobSpec::One(mod_name.to_string())],
            vec!["inA"],
        );
        let lib_b = make_test_lean_lib(
            "LibB",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec!["inB"],
        );
        let cfg_disjoint = build_cfg(vec![lib_a, lib_b]);
        let spec_disjoint =
            resolve_module_in_package(&cfg_disjoint.root_pkg, true, mod_name).unwrap();
        let dag_disjoint = build_module_dag(&cfg_disjoint, &["LibB".to_string()])?;
        let olean_path = spec_olean_path(&spec_disjoint);
        let lib_a_trace = build_expected_lake_module_inputs_value(
            &cfg_disjoint,
            &spec_disjoint.pkg_root,
            &spec_disjoint.pkg_name,
            &spec_disjoint.pkg_base_name,
            "LibA",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .unwrap();
        for full_trace in [true, false] {
            write_synthetic_lake_artifacts(
                &olean_path,
                fake_githash,
                lib_a_trace.clone(),
                full_trace,
            )?;
            let mut cache = LakeClosureCache {
                ignore_mtime_skew: true,
                post_lake_refresh: true,
                ..Default::default()
            };
            let mut visiting = HashSet::new();
            assert!(
                lake_closure_export_info(
                    &cfg_disjoint,
                    &spec_disjoint,
                    false,
                    &mut cache,
                    &mut visiting
                )
                .is_none(),
                "full_trace={full_trace}: disjoint non-empty needs must fail closed in lake_closure_export_info"
            );
            assert!(
                !are_dag_modules_fresh_by_lake_trace(&cfg_disjoint, &dag_disjoint),
                "full_trace={full_trace}: disjoint non-empty needs must fail closed in DAG verifier"
            );
        }

        // Case B: Mismatched lean_options / strong_args on the covering lib MUST fail closed
        //         even when extraDep matches!
        let mut smoke_with_opts = make_test_lean_lib(
            "SolidityImportSmoke",
            vec![GlobSpec::One(mod_name.to_string())],
            vec!["inA"],
        );
        smoke_with_opts.lean_options.insert(
            LeanName(vec![
                LeanNamePart::Str("pp".to_string()),
                LeanNamePart::Str("all".to_string()),
            ]),
            LeanOptionValue::Bool(true),
        );
        smoke_with_opts.more_lean_args = vec!["--threads=2".to_string()];
        let compiler_plain = make_test_lean_lib(
            "Compiler",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec![],
        );
        let cfg_opts = build_cfg(vec![smoke_with_opts.clone(), compiler_plain]);
        let spec_opts = resolve_module_in_package(&cfg_opts.root_pkg, true, mod_name).unwrap();
        let dag_opts = build_module_dag(&cfg_opts, &["Compiler".to_string()])?;
        let ws_inputs_opts = workspace_lake_inputs_digest(&cfg_opts)?;

        // Matching covering lib options + args + extraDep -> ACCEPTED.
        let good_opts_trace = build_expected_lake_module_inputs_value(
            &cfg_opts,
            &spec_opts.pkg_root,
            &spec_opts.pkg_name,
            &spec_opts.pkg_base_name,
            "SolidityImportSmoke",
            false,
            mod_name,
            false,
            None,
            &smoke_with_opts.lean_options,
            &smoke_with_opts.more_lean_args,
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .unwrap();
        // Same extraDep (inA) + args, but WRONG lean_options (empty) -> REJECTED.
        let wrong_opts_trace = build_expected_lake_module_inputs_value(
            &cfg_opts,
            &spec_opts.pkg_root,
            &spec_opts.pkg_name,
            &spec_opts.pkg_base_name,
            "SolidityImportSmoke",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &smoke_with_opts.more_lean_args,
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .unwrap();
        // Same extraDep (inA) + options, but WRONG strong_args (empty) -> REJECTED.
        let wrong_args_trace = build_expected_lake_module_inputs_value(
            &cfg_opts,
            &spec_opts.pkg_root,
            &spec_opts.pkg_name,
            &spec_opts.pkg_base_name,
            "SolidityImportSmoke",
            false,
            mod_name,
            false,
            None,
            &smoke_with_opts.lean_options,
            &[],
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .unwrap();

        for full_trace in [true, false] {
            write_synthetic_lake_artifacts(
                &olean_path,
                fake_githash,
                good_opts_trace.clone(),
                full_trace,
            )?;
            let mut cache = LakeClosureCache {
                ignore_mtime_skew: true,
                post_lake_refresh: true,
                ..Default::default()
            };
            let mut visiting = HashSet::new();
            assert!(
                lake_closure_export_info(&cfg_opts, &spec_opts, false, &mut cache, &mut visiting)
                    .is_some(),
                "full_trace={full_trace}: exact match of covering lib extraDep+options+args must be accepted"
            );
            assert!(are_dag_modules_fresh_by_lake_trace(&cfg_opts, &dag_opts));

            for (label, bad_trace) in [
                ("mismatched lean_options", wrong_opts_trace.clone()),
                ("mismatched strong_args", wrong_args_trace.clone()),
            ] {
                write_synthetic_lake_artifacts(
                    &olean_path,
                    fake_githash,
                    bad_trace,
                    full_trace,
                )?;
                let mut cache = LakeClosureCache {
                    ignore_mtime_skew: true,
                    ..Default::default()
                };
                let mut visiting = HashSet::new();
                assert!(
                    lake_closure_export_info(
                        &cfg_opts,
                        &spec_opts,
                        false,
                        &mut cache,
                        &mut visiting
                    )
                    .is_none(),
                    "full_trace={full_trace} ({label}): must fail closed in lake_closure_export_info"
                );
                assert!(
                    !are_dag_modules_fresh_by_lake_trace(&cfg_opts, &dag_opts),
                    "full_trace={full_trace} ({label}): must fail closed in DAG verifier"
                );
                let mut exp_memo = HashMap::new();
                let mut probe_manifest_cache = HashMap::new();
                assert!(
                    probe_warm_on_disk_module_candidate(
                        &cfg_opts,
                        &dag_opts,
                        &dag_opts.nodes[mod_name],
                        true,
                        &HashMap::new(),
                        &HashMap::new(),
                        &[],
                        &mut exp_memo,
                        &mut probe_manifest_cache,
                        Some(&ws_inputs_opts),
                        false,
                    )
                    .is_none(),
                    "full_trace={full_trace} ({label}): must fail closed in warm probe"
                );
            }
        }

        // Case C: Mix-and-match options/args across two 0-needs covering libs must fail closed
        //         (extraDep, lean_options, strong_args, platform_independent must match the SAME lib).
        let mut opt_lib = make_test_lean_lib(
            "OptLib",
            vec![GlobSpec::One(mod_name.to_string())],
            vec![],
        );
        opt_lib.lean_options.insert(
            LeanName(vec![
                LeanNamePart::Str("pp".to_string()),
                LeanNamePart::Str("all".to_string()),
            ]),
            LeanOptionValue::Bool(true),
        );
        let mut arg_lib = make_test_lean_lib(
            "ArgLib",
            vec![GlobSpec::AndSubmodules("Compiler".to_string())],
            vec![],
        );
        arg_lib.more_lean_args = vec!["--threads=4".to_string()];
        let cfg_mix = build_cfg(vec![opt_lib.clone(), arg_lib.clone()]);
        let spec_mix = resolve_module_in_package(&cfg_mix.root_pkg, true, mod_name).unwrap();
        let dag_mix = build_module_dag(&cfg_mix, &["ArgLib".to_string()])?;

        // Forged mix: OptLib's lean_options + ArgLib's strong_args -> REJECTED!
        let mixed_trace = build_expected_lake_module_inputs_value(
            &cfg_mix,
            &spec_mix.pkg_root,
            &spec_mix.pkg_name,
            &spec_mix.pkg_base_name,
            "OptLib",
            false,
            mod_name,
            false,
            None,
            &opt_lib.lean_options,
            &arg_lib.more_lean_args,
            &src_path,
            src_h,
            Vec::new(),
            &[],
        )
        .unwrap();
        write_synthetic_lake_artifacts(&olean_path, fake_githash, mixed_trace, true)?;
        let mut cache = LakeClosureCache {
            ignore_mtime_skew: true,
            post_lake_refresh: true,
            ..Default::default()
        };
        let mut visiting = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg_mix, &spec_mix, false, &mut cache, &mut visiting)
                .is_none(),
            "mix-and-match options from OptLib + args from ArgLib must be rejected"
        );
        assert!(
            !are_dag_modules_fresh_by_lake_trace(&cfg_mix, &dag_mix),
            "mix-and-match options/args must be rejected in DAG verifier"
        );

        let _ = fs::remove_dir_all(&tmp);
        Ok(())
    }

    #[test]
    fn dual_homed_seed_verified_fresh_modules_accepts_covering_lib_and_rejects_input_blind()
    -> Result<()> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_dual_homed_seed_snap_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let src_proj = tmp.join("src_proj");
        let dst_proj = tmp.join("dst_proj");

        // Compiler declared FIRST so build_module_dag attributes AbiByteLanes to Compiler (0 needs),
        // while SolidityImportSmoke declares needs := #[smokeSources].
        let lakefile = r#"import Lake
open Lake DSL
package verity

input_dir smokeSources where
  path := "Smoke/src"
  filter := .extension "sol"
  text := true

@[default_target]
lean_lib Compiler where
  globs := #[.andSubmodules `Compiler]

@[default_target]
lean_lib SolidityImportSmoke where
  globs := #[.one `Compiler.SolidityImport.AbiByteLanes]
  needs := #[smokeSources]
"#;
        let mod_name = "Compiler.SolidityImport.AbiByteLanes";
        let src_raw = "prelude\ndef abiLane : Nat := 42\n";

        for proj in [&src_proj, &dst_proj] {
            fs::create_dir_all(proj.join("Compiler/SolidityImport"))?;
            fs::create_dir_all(proj.join("Smoke/src"))?;
            fs::write(
                proj.join("lean-toolchain"),
                include_str!("../../../../lean/lean-toolchain"),
            )?;
            fs::write(proj.join("lakefile.lean"), lakefile)?;
            fs::write(proj.join("Smoke/src/a.sol"), "contract A {}\n")?;
            fs::write(
                proj.join("Compiler/SolidityImport/AbiByteLanes.lean"),
                src_raw,
            )?;
        }

        let Ok(src_cfg) = resolve_project_config_with_trust(&src_proj, false) else {
            let _ = fs::remove_dir_all(&tmp);
            return Ok(());
        };
        if src_cfg.lean_githash.len() != 40 || src_cfg.lean_githash == "lean-not-installed" {
            let _ = fs::remove_dir_all(&tmp);
            return Ok(());
        }

        let targets = vec!["Compiler".to_string(), "SolidityImportSmoke".to_string()];
        let src_dag = build_module_dag_for_trusted_statement(&src_cfg, &targets)?;
        assert_eq!(
            src_dag.nodes[mod_name].target_name, "SolidityImportSmoke",
            "DAG re-attributes module to covering SolidityImportSmoke even when Compiler (0 needs) is declared first"
        );

        let src_olean = src_proj.join(".lake/build/lib/lean/Compiler/SolidityImport/AbiByteLanes.olean");
        let dst_olean = dst_proj.join(".lake/build/lib/lean/Compiler/SolidityImport/AbiByteLanes.olean");
        let src_file = src_proj.join("Compiler/SolidityImport/AbiByteLanes.lean");
        let src_h = lake_hash_text(src_raw);

        let smoke_inputs = build_expected_lake_module_inputs_value(
            &src_cfg,
            &src_cfg.root_pkg.pkg_root,
            &src_cfg.root_pkg.name,
            &src_cfg.root_pkg.base_name,
            "SolidityImportSmoke",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_file,
            src_h,
            Vec::new(),
            &[],
        )
        .expect("smoke inputs");
        let compiler_inputs = build_expected_lake_module_inputs_value(
            &src_cfg,
            &src_cfg.root_pkg.pkg_root,
            &src_cfg.root_pkg.name,
            &src_cfg.root_pkg.base_name,
            "Compiler",
            false,
            mod_name,
            false,
            None,
            &LeanOptionsMap::new(),
            &[],
            &src_file,
            src_h,
            Vec::new(),
            &[],
        )
        .expect("compiler inputs");

        for full_trace in [true, false] {
            // 1. Trace built by SolidityImportSmoke -> MUST seed into dst_proj.
            let _ = fs::remove_dir_all(dst_proj.join(".lake"));
            write_synthetic_lake_artifacts(
                &src_olean,
                &src_cfg.lean_githash,
                smoke_inputs.clone(),
                full_trace,
            )?;
            seed_verified_fresh_modules_into_disposable_snapshot(&src_cfg, &dst_proj, &targets)?;
            assert!(
                dst_olean.is_file(),
                "full_trace={full_trace}: snapshot seeder must accept covering SolidityImportSmoke trace"
            );

            // 2. Input-blind trace built by Compiler (0 needs) -> MUST NOT seed into dst_proj.
            let _ = fs::remove_dir_all(dst_proj.join(".lake"));
            write_synthetic_lake_artifacts(
                &src_olean,
                &src_cfg.lean_githash,
                compiler_inputs.clone(),
                full_trace,
            )?;
            seed_verified_fresh_modules_into_disposable_snapshot(&src_cfg, &dst_proj, &targets)?;
            assert!(
                !dst_olean.exists(),
                "full_trace={full_trace}: snapshot seeder must REJECT input-blind Compiler trace"
            );
        }

        let _ = fs::remove_dir_all(&tmp);
        Ok(())
    }

    #[test]
    fn dual_homed_early_zero_needs_lib_native_write_then_verify() -> Result<()> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_dual_homed_early_write_verify_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(tmp.join("Smoke"))?;
        fs::write(
            tmp.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        // 0-needs `Early` declared BEFORE input-bearing `Smoke` (`needs := #[smokeSources]`).
        let lakefile = r#"import Lake
open Lake DSL
package demo

input_dir smokeSources where
  path := "Smoke"
  filter := .extension "sol"
  text := true

@[default_target]
lean_lib Early where
  globs := #[.one `Smoke.Both]

@[default_target]
lean_lib Smoke where
  globs := #[.one `Smoke.Both]
  leanOptions := #[⟨`pp.all, true⟩]
  needs := #[smokeSources]
"#;
        let mod_name = "Smoke.Both";
        let src_raw = "prelude\ndef both : Nat := 1\n";
        fs::write(tmp.join("lakefile.lean"), lakefile)?;
        fs::write(tmp.join("Smoke/a.sol"), "contract A {}\n")?;
        fs::write(tmp.join("Smoke/Both.lean"), src_raw)?;

        let Ok(cfg) = resolve_project_config_with_trust(&tmp, false) else {
            let _ = fs::remove_dir_all(&tmp);
            return Ok(());
        };
        if cfg.lean_githash.len() != 40 || cfg.lean_githash == "lean-not-installed" {
            let _ = fs::remove_dir_all(&tmp);
            return Ok(());
        }

        // Both default targets (`&[]`) and explicitly requesting `Early` must attribute `Smoke.Both`
        // to the covering library `Smoke` (inheriting its `needs` and `leanOptions`).
        let dag = build_module_dag(&cfg, &[])?;
        let dag_early_only = build_module_dag(&cfg, &["Early".to_string()])?;
        for (label, d) in [("default", &dag), ("Early-only", &dag_early_only)] {
            let node = &d.nodes[mod_name];
            assert_eq!(
                node.target_name, "Smoke",
                "{label}: build_module_dag must attribute Smoke.Both to covering lib Smoke, not Early"
            );
            assert_eq!(
                node.lean_options.get(&LeanName(vec![
                    LeanNamePart::Str("pp".to_string()),
                    LeanNamePart::Str("all".to_string()),
                ])),
                Some(&LeanOptionValue::Bool(true)),
                "{label}: build_module_dag must inherit covering lib Smoke's lean_options"
            );
        }

        let node = &dag.nodes[mod_name];
        fs::create_dir_all(node.olean_path.parent().unwrap())?;
        let mut olean_bytes = vec![0u8; 88];
        olean_bytes[0..5].copy_from_slice(b"olean");
        olean_bytes[5] = 2;
        olean_bytes[6] = 1;
        olean_bytes[7..13].copy_from_slice(b"4.36.0");
        olean_bytes[40..80].copy_from_slice(cfg.lean_githash.as_bytes());
        fs::write(&node.olean_path, &olean_bytes)?;
        fs::write(&node.ilean_path, b"{}")?;

        let art_digest = compute_olean_artifact_set_digest(&node.olean_path)?;
        let mut exp_memo = HashMap::new();
        write_lake_module_hashes_and_trace_with_memo(
            &cfg,
            &dag,
            node,
            &art_digest,
            Some(&art_digest),
            true,
            &[],
            &mut exp_memo,
        )?;

        // Verify pure Lake trace freshness (no `.turbo_verified_sources.json` manifest!).
        assert!(
            are_dag_modules_fresh_by_lake_trace(&cfg, &dag),
            "freshly written native trace for Smoke.Both (with Early declared before Smoke) must pass are_dag_modules_fresh_by_lake_trace"
        );
        let ws_inputs = workspace_lake_inputs_digest(&cfg)?;
        let mut probe_exp_memo = HashMap::new();
        let mut probe_manifest_cache = HashMap::new();
        assert!(
            probe_warm_on_disk_module_candidate(
                &cfg,
                &dag,
                node,
                true,
                &HashMap::new(),
                &HashMap::new(),
                &[],
                &mut probe_exp_memo,
                &mut probe_manifest_cache,
                Some(&ws_inputs),
                false,
            )
            .is_some(),
            "freshly written native trace for Smoke.Both must pass probe_warm_on_disk_module_candidate"
        );
        let spec = resolve_module_in_package(&cfg.root_pkg, true, mod_name).unwrap();
        let mut cache = LakeClosureCache {
            ignore_mtime_skew: true,
            post_lake_refresh: true,
            ..Default::default()
        };
        let mut visiting = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &spec, false, &mut cache, &mut visiting).is_some(),
            "freshly written native trace for Smoke.Both must pass lake_closure_export_info"
        );

        // Editing an `input_dir` file MUST invalidate the trace across all verifiers!
        fs::write(tmp.join("Smoke/a.sol"), "contract A { uint x; }\n")?;
        let cfg2 = resolve_project_config_with_trust(&tmp, false)?;
        let dag2 = build_module_dag(&cfg2, &[])?;
        let ws_inputs2 = workspace_lake_inputs_digest(&cfg2)?;
        assert!(
            !are_dag_modules_fresh_by_lake_trace(&cfg2, &dag2),
            "edited input_dir must invalidate Smoke.Both in are_dag_modules_fresh_by_lake_trace"
        );
        let mut probe_exp_memo2 = HashMap::new();
        let mut probe_manifest_cache2 = HashMap::new();
        assert!(
            probe_warm_on_disk_module_candidate(
                &cfg2,
                &dag2,
                &dag2.nodes[mod_name],
                true,
                &HashMap::new(),
                &HashMap::new(),
                &[],
                &mut probe_exp_memo2,
                &mut probe_manifest_cache2,
                Some(&ws_inputs2),
                false,
            )
            .is_none(),
            "edited input_dir must invalidate Smoke.Both in probe_warm_on_disk_module_candidate"
        );
        let spec2 = resolve_module_in_package(&cfg2.root_pkg, true, mod_name).unwrap();
        let mut cache2 = LakeClosureCache {
            ignore_mtime_skew: true,
            post_lake_refresh: true,
            ..Default::default()
        };
        let mut visiting2 = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg2, &spec2, false, &mut cache2, &mut visiting2).is_none(),
            "edited input_dir must invalidate Smoke.Both in lake_closure_export_info"
        );

        let _ = fs::remove_dir_all(&tmp);
        Ok(())
    }
}
