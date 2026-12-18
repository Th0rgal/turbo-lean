use crate::db::TurboStore;
use crate::pack::next_tmp_id;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::*;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ZygoteAuditModulesReply {
    pub ok: bool,
    #[serde(default)]
    pub audited: Option<Vec<String>>,
    #[serde(default)]
    pub violations: Vec<String>,
    #[serde(default)]
    pub csimp_entries: Vec<(String, String, String)>,
    #[serde(default)]
    pub module_csimp: std::collections::BTreeMap<String, Vec<String>>,
    /// `--shard` mode: the module's non-stub theorems, read from the kernel environment.
    #[serde(default)]
    pub decls: Option<Vec<String>>,
    /// `--shard` mode: newly declared non-stub theorems mapped to `statement-v1` kernel type hash.
    #[serde(default)]
    pub decl_types: Option<std::collections::BTreeMap<String, String>>,
    #[serde(default)]
    pub used_sorry: bool,
    #[serde(default)]
    pub sorry_decls: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct DumpModuleCsimpReply {
    pub ok: bool,
    #[serde(default)]
    pub error: Option<String>,
    #[serde(default)]
    pub modules: Vec<String>,
    #[serde(default)]
    pub non_sysroot_modules: Vec<String>,
    #[serde(default)]
    pub module_csimp: std::collections::BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub module_imports: std::collections::BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsCertPinInput {
    pub decl: String,
    pub kind: String,
    pub rel_file: String,
    pub start_line: usize,
    pub end_line: usize,
    pub expected_hash: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsCertSliceInput {
    pub rel_file: String,
    pub start_line: usize,
    pub end_line: usize,
    pub actual_hash: String,
    #[serde(default)]
    pub mentioned_decls: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsCertTwinInput {
    pub base_decl: String,
    pub twin_decl: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsCertInputContext {
    pub manifest_parse_ok: bool,
    pub mod_files: std::collections::BTreeMap<String, String>,
    pub pins: Vec<ProvedRunsCertPinInput>,
    pub slices: Vec<ProvedRunsCertSliceInput>,
    pub twin_pairs: Vec<ProvedRunsCertTwinInput>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsTrustBypassEntry {
    pub module: String,
    pub decl: String,
    pub user_decl: String,
    pub kind: String,
    #[serde(default)]
    pub line: usize,
    #[serde(default)]
    pub detail: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ProvedRunsAuditReply {
    pub ok: bool,
    #[serde(default)]
    pub error: Option<String>,
    #[serde(default)]
    pub audited: Vec<String>,
    #[serde(default)]
    pub root_mode: String,
    #[serde(default)]
    pub entry_roots: Vec<String>,
    #[serde(default)]
    pub reachable_count: usize,
    #[serde(default)]
    pub certificate_verified: bool,
    #[serde(default)]
    pub unwaiverable_violations: Vec<String>,
    #[serde(default)]
    pub trust_bypasses: Vec<ProvedRunsTrustBypassEntry>,
    #[serde(default)]
    pub csimp_pairs: Vec<(String, String, String)>,
    #[serde(default)]
    pub equiv_bridges: Vec<(String, String, String)>,
    #[serde(default)]
    pub kernel_twin_pairs: Vec<(String, String, String, String)>,
}

/// Verify that every expected `(decl_name, expected_kernel_type_hash)` pair was elaborated in the
/// kernel environment (matching exact declaration name or namespace-scoped `_turbo_verify_<n>_`
/// fast-verify wrapper) AND its canonical `statement-v1` kernel type hash matches `expected_hash`.
pub(crate) fn verify_attested_decl_types(
    got_decl_types: &std::collections::BTreeMap<String, String>,
    expected: &[(String, String)],
) -> Result<()> {
    for (exp_name, exp_hash) in expected {
        let mut saw_name = false;
        let mut matched_hash = false;
        let mut mismatched_got = None;
        for (got_name, got_hash) in got_decl_types {
            if crate::splitter::matches_attested_decl_or_fast_verify(got_name, exp_name) {
                saw_name = true;
                if got_hash == exp_hash {
                    matched_hash = true;
                    break;
                }
                mismatched_got = Some((got_name.as_str(), got_hash.as_str()));
            }
        }
        if !saw_name {
            anyhow::bail!(
                "[TurboLean.KernelGate] attested theorem `{}` missing from elaborated kernel environment (got {:?})",
                exp_name,
                got_decl_types.keys().collect::<Vec<_>>()
            );
        }
        if !matched_hash {
            let (got_name, got_hash) = mismatched_got.unwrap_or(("", ""));
            anyhow::bail!(
                "[TurboLean.KernelGate] kernel statement type mismatch for `{}` (elaborated as `{}` with hash `{}`, expected attested hash `{}`)",
                exp_name,
                got_name,
                got_hash,
                exp_hash
            );
        }
    }
    Ok(())
}

pub(crate) struct PinnedFfiPackage {
    pub name: &'static str,
    pub url: &'static str,
    pub rev: &'static str,
    pub module: &'static str,
    pub rel_src: &'static str,
    pub src_sha256: &'static str,
    pub decls: &'static [(&'static str, &'static str)],
}

pub(crate) const PINNED_FFI_PACKAGES: &[PinnedFfiPackage] = &[
    PinnedFfiPackage {
        name: "lean-sys",
        url: "https://github.com/Th0rgal/lean-sys.git",
        rev: "077775ba387f1eeb2976cb8763b4633b8d5ce313",
        module: "LeanSys.Posix",
        rel_src: "LeanSys/Posix.lean",
        src_sha256: "35aacd3f54a985e2365de92eea17d167a2945538c0533cebf2a44338936ce2d8",
        decls: &[
            ("LeanSys.Posix.rawOpenFlock", "leansys_open_flock"),
            ("LeanSys.Posix.rawFsCloneOrLink", "leansys_fs_clone_or_link"),
            ("LeanSys.Posix.rawWriteAll", "leansys_write_all"),
            ("LeanSys.Posix.rawPreadBa", "leansys_pread_ba"),
            ("LeanSys.Posix.rawSpawnGroup", "leansys_spawn_group"),
            ("LeanSys.Posix.rawKillWaitGroup", "leansys_kill_wait_group"),
            ("LeanSys.Posix.rawNetListen", "leansys_net_listen"),
            ("LeanSys.Posix.rawNetAcceptPoll", "leansys_net_accept_poll"),
        ],
    },
    PinnedFfiPackage {
        name: "evmyul",
        url: "https://github.com/lfglabs-dev/EVMYulLean.git",
        rev: "a132798069be50e8b03f88d6a96f2618c128ae7f",
        module: "EvmYul.FFI.ffi",
        rel_src: "EvmYul/FFI/ffi.lean",
        src_sha256: "c0b6b455399a476fd3c5be3fd3e1df5788a112dd92b520397512d073b6317562",
        decls: &[
            ("ffi.sha256", "sha256"),
            ("ffi.BLAKE2Compress", "blake2compressb64"),
            ("ffi.ByteArray.zeroes", "memset_zero"),
            ("ffi.keccak256", "keccak256"),
        ],
    },
];

pub(crate) fn hardcoded_pinned_ffi_allow_args(
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
) -> Vec<String> {
    use sha2::Digest;
    let mut out = Vec::new();
    let root = cfg
        .root_pkg
        .pkg_root
        .canonicalize()
        .unwrap_or_else(|_| cfg.root_pkg.pkg_root.clone());
    for pin in PINNED_FFI_PACKAGES {
        if !mod_names.iter().any(|m| m == pin.module) {
            continue;
        }
        let Some(mp) = cfg.manifest_packages.iter().find(|mp| {
            mp.name == pin.name
                && mp.pkg_type == "git"
                && mp.rev.as_deref() == Some(pin.rev)
                && mp.url.as_deref() == Some(pin.url)
        }) else {
            continue;
        };
        let Ok(dir) = mp.dir.canonicalize() else {
            continue;
        };
        if dir == root
            || !cfg
                .dep_pkgs
                .iter()
                .any(|d| d.pkg_root.canonicalize().ok().as_deref() == Some(dir.as_path()))
        {
            continue;
        }
        let root_src = cfg.root_pkg.pkg_root.join(&cfg.root_pkg.src_dir);
        if fs::symlink_metadata(root_src.join(pin.rel_src)).is_ok()
            || fs::symlink_metadata(cfg.root_pkg.pkg_root.join(pin.rel_src)).is_ok()
        {
            continue;
        }
        let src_path = dir.join(pin.rel_src);
        let src_ok = fs::symlink_metadata(&src_path)
            .map(|m| m.file_type().is_file())
            .unwrap_or(false)
            && fs::read(&src_path)
                .map(|b| format!("{:x}", sha2::Sha256::digest(&b)) == pin.src_sha256)
                .unwrap_or(false);
        if !src_ok {
            continue;
        }
        for (decl, sym) in pin.decls {
            out.push(format!("--ffi-allow={}={}={}", pin.module, decl, sym));
        }
    }
    out
}

pub(crate) fn pinned_ffi_allow_args(
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
) -> Vec<String> {
    let mut out = hardcoded_pinned_ffi_allow_args(cfg, mod_names);
    out.extend(project_ffi_allow_args(mod_names));
    out
}

/// Project-declared FFI from `turbo-lean.toml` (`[ffi] allow = ["Module=decl=c_symbol"]`), limited
/// to `mod_names`. The worker still requires each entry to be a safe `@[extern]` opaque defined in
/// that exact module and bound to that exact C symbol, so an entry cannot admit anything broader.
pub(crate) fn project_ffi_allow_args(mod_names: &[String]) -> Vec<String> {
    parse_project_ffi_allow(
        &std::env::var("TURBO_LEAN_ALLOWED_FFI").unwrap_or_default(),
        mod_names,
    )
}

pub(super) fn parse_project_ffi_allow(raw: &str, mod_names: &[String]) -> Vec<String> {
    raw.split(',')
        .map(str::trim)
        .filter_map(|entry| {
            let mut parts = entry.split('=');
            let (m, d, s) = (parts.next()?, parts.next()?, parts.next()?);
            (parts.next().is_none()
                && ![m, d, s].iter().any(|p| p.is_empty())
                && mod_names.iter().any(|n| n == m))
            .then(|| format!("--ffi-allow={m}={d}={s}"))
        })
        .collect()
}

pub(super) fn audit_batch_size() -> usize {
    std::env::var("TURBO_LEAN_AUDIT_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(8)
}

/// Materialize an immutable `ClosureSnapshot` over `mod_names` (and their full transitive
/// non-toolchain `.olean` closure) so multi-phase kernel replay, `--skip-child-replay` policy
/// audit, and `TurboStore` authority recording all read the exact same sealed snapshot bytes.
pub(crate) fn materialize_bound_audit_closure(
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
) -> Result<ClosureSnapshot> {
    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty())
        .then_some(cfg.toolchain_lib_lean.as_path());
    let csv = mod_names.join(",");
    bind_audit_closure(|| {
        let mut snap = ClosureSnapshot::take(&csv, lean_path_env, tc_opt);
        snap.materialize(tc_opt);
        snap
    })
}

/// Epoch-incremental variant of `materialize_bound_audit_closure`: reuses epoch-verified live
/// `.olean` digests and content-addressed blobs across sequential audit batches within one build.
pub(crate) fn materialize_bound_audit_closure_in_epoch(
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    epoch: &mut EpochAuditClosure,
) -> Result<ClosureSnapshot> {
    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty())
        .then_some(cfg.toolchain_lib_lean.as_path());
    let csv = mod_names.join(",");
    bind_audit_closure(|| {
        let mut snap = ClosureSnapshot::take_with_epoch(&csv, lean_path_env, tc_opt, epoch);
        snap.materialize_with_epoch(tc_opt, epoch);
        snap
    })
}

/// Retries of a closure bind that observed a concurrent change (#711: a late artifact write
/// that settles on re-run). Incomplete closures and I/O errors are not retried.
const AUDIT_CLOSURE_BIND_RETRIES: usize = 1;

/// Take and materialize a snapshot via `attempt` until it is `Bound`, retrying a `Changed`
/// binding at most `AUDIT_CLOSURE_BIND_RETRIES` times; otherwise fail closed naming the cause.
pub(super) fn bind_audit_closure(
    mut attempt: impl FnMut() -> ClosureSnapshot,
) -> Result<ClosureSnapshot> {
    let mut tries = 0;
    loop {
        let mut snap = attempt();
        if let Some(msg) = snap.materialize_error.take() {
            return Err(ClosureLowDisk(msg).into());
        }
        let binding = snap.binding();
        if snap.materialized.is_some() && binding == ClosureBinding::Bound {
            return Ok(snap);
        }
        let detail = snap.bind_failure_detail(binding);
        if binding != ClosureBinding::Changed || tries == AUDIT_CLOSURE_BIND_RETRIES {
            anyhow::bail!(
                "Failed to bind immutable `.olean` closure snapshot across kernel replay/audit phases after {} attempt(s): {detail}: fail-closed",
                tries + 1
            );
        }
        tries += 1;
        eprintln!("[turbo-lean] audit closure bind changed ({detail}); retry {tries}/{AUDIT_CLOSURE_BIND_RETRIES}");
        std::thread::sleep(std::time::Duration::from_millis(250));
    }
}

pub(crate) fn ensure_bound_audit_closure(
    snap: &ClosureSnapshot,
    phase: &'static str,
) -> Result<(String, PathBuf)> {
    run_digest_test_hook(phase);
    let Some(ref mat) = snap.materialized else {
        anyhow::bail!(
            "Immutable `.olean` closure snapshot missing materialized directory before `{}`: fail-closed",
            phase
        );
    };
    anyhow::ensure!(
        snap.binding() == ClosureBinding::Bound,
        "Immutable `.olean` closure snapshot lost binding before `{}`: fail-closed",
        phase
    );
    Ok((mat.search_path.clone(), mat.dir.clone()))
}

/// Fails if any module of `snap` no longer resolves along the live search path to the same
/// `.olean` and companions it was scanned from (`ClosureSnapshot::rebind` observed a change), so
/// authority computed from the snapshot is only published while the live closure still matches.
pub(crate) fn ensure_live_closure_unchanged(snap: &ClosureSnapshot, phase: &'static str) -> Result<()> {
    let binding = snap.rebind();
    anyhow::ensure!(
        binding != ClosureBinding::Changed,
        "Live `.olean` closure changed before `{}` ({}): fail-closed",
        phase,
        snap.bind_failure_detail(binding)
    );
    Ok(())
}

pub(crate) fn snapshot_parent_search_path(snap: &ClosureSnapshot) -> Option<String> {
    let mat = snap.materialized.as_ref()?;
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        let fd_root = format!("/proc/self/fd/{}", mat.dir_fd.as_raw_fd());
        Some(match &mat.toolchain_lib {
            Some(t) => format!("{fd_root}:{}", t.display()),
            None => fd_root,
        })
    }
    #[cfg(not(target_os = "linux"))]
    {
        Some(mat.search_path.clone())
    }
}

/// The pinned directory of `snap`'s materialized closure, which the worker reads (Linux only).
pub(crate) fn snapshot_pinned_dir_raw_fd(snap: &ClosureSnapshot) -> Option<i32> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        snap.materialized.as_ref().map(|m| m.dir_fd.as_raw_fd())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = snap;
        None
    }
}

pub(crate) fn ensure_live_closure_matches_snapshot(
    snap: &ClosureSnapshot,
    phase: &'static str,
) -> Result<()> {
    let _ = ensure_bound_audit_closure(snap, phase)?;
    anyhow::ensure!(
        snap.rebind() != ClosureBinding::Changed,
        "Caller live `.olean` closure mutated or swapped during `{}` relative to verified closure snapshot: fail-closed",
        phase
    );
    Ok(())
}

pub(crate) fn snapshot_module_artifact_set_digest(
    snap: &ClosureSnapshot,
    mod_name: &str,
) -> Option<String> {
    let (_, entry) = snap.entries.get(mod_name)?.as_ref()?;
    let mut h = blake3::Hasher::new();
    h.update(b"olean-art-v2\n");
    let main_hex = entry.hashes[0].as_deref()?;
    let mut main_bytes = [0u8; 32];
    for (i, b) in main_bytes.iter_mut().enumerate() {
        *b = u8::from_str_radix(main_hex.get(i * 2..i * 2 + 2)?, 16).ok()?;
    }
    h.update(&(5u64).to_le_bytes());
    h.update(b"olean");
    h.update(&(32u64).to_le_bytes());
    h.update(&main_bytes);
    // `OleanEntryDigest::hashes` order: [0]=olean, [1]=srv, [2]=priv, [3]=ilean, [4]=ir_sig, [5]=ir.
    // `olean_artifact_paths` order:     [0]=olean, [1]=srv, [2]=priv, [3]=ilean, [4]=ir,     [5]=ir_sig.
    for (tag, hash_idx) in [
        ("srv", 1usize),
        ("priv", 2),
        ("ilean", 3),
        ("ir", 5),
        ("ir_sig", 4),
    ] {
        match entry.hashes[hash_idx].as_deref() {
            Some(hex) => {
                let mut hb = [0u8; 32];
                for (i, b) in hb.iter_mut().enumerate() {
                    *b = u8::from_str_radix(hex.get(i * 2..i * 2 + 2)?, 16).ok()?;
                }
                h.update(&[1u8]);
                h.update(&(tag.len() as u64).to_le_bytes());
                h.update(tag.as_bytes());
                h.update(&(32u64).to_le_bytes());
                h.update(&hb);
            }
            None => {
                h.update(&[0u8]);
                h.update(&(tag.len() as u64).to_le_bytes());
                h.update(tag.as_bytes());
                h.update(&(0u64).to_le_bytes());
            }
        }
    }
    Some(h.finalize().to_hex().to_string())
}

pub(crate) fn validate_untrusted_audit_caller_paths(
    cfg: &crate::module_builder::ProjectConfig,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
) -> Result<()> {
    let tc_prefix = cfg
        .toolchain_lib
        .parent()
        .filter(|p| p.is_dir() && p.is_absolute() && *p != Path::new("/"))
        .ok_or_else(|| {
            anyhow::anyhow!(
                "Invalid toolchain prefix `{}` for bubblewrap sandbox: fail-closed sandbox gate",
                cfg.toolchain_lib.display()
            )
        })?;
    let bootstrap_env = build_auditor_bootstrap_env(cfg);
    let auditor_ld_library_path = bootstrap_env
        .get("LD_LIBRARY_PATH")
        .map(String::as_str)
        .unwrap_or("");
    if extra_ro_binds.is_empty() {
        crate::module_builder::validate_untrusted_sandbox_search_paths(
            cfg,
            tc_prefix,
            lean_path_env,
            auditor_ld_library_path,
        )?;
    }
    Ok(())
}

pub(crate) fn record_snapshot_modules_in_store(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    snap: &ClosureSnapshot,
    replayed_mods: &[String],
    audited_mods: &[String],
    live_lean_path_env: &str,
    extra_root_lib: Option<&Path>,
) -> Result<()> {
    snapshot_authority_recorder(store, cfg, snap, live_lean_path_env, extra_root_lib)?(
        replayed_mods,
        audited_mods,
    )
}

/// Which rows a module's accepted pass on the bound snapshot `snap` may record (C05 selection,
/// hashed). The fields are private to this module, so [`Self::for_pass`] is the only production
/// constructor and [`SnapshotRecordPlan::accept`] the only reader of the flags: no caller (the
/// native scheduler, `publish.rs`) can grant replay or audit rows by fabricating flags.
pub(crate) struct SnapshotAuthority {
    snap: std::sync::Arc<ClosureSnapshot>,
    record_rep: bool,
    record_aud: bool,
}

impl SnapshotAuthority {
    /// `replayed_now`: this pass replayed the module (an audit pass replays it too);
    /// `audited_now`: this pass policy-audited it; `already_replayed`: the snapshot's replay rows
    /// already cover it. A replay row only for a module replayed now, in a trusted build, not yet
    /// covered; an audit row only for a module audited now, in a trusted build.
    pub(crate) fn for_pass(
        snap: &std::sync::Arc<ClosureSnapshot>,
        replayed_now: bool,
        audited_now: bool,
        is_untrusted: bool,
        already_replayed: bool,
    ) -> Self {
        let record_rep = replayed_now && !is_untrusted && !already_replayed;
        let record_aud = audited_now && !is_untrusted;
        Self { snap: std::sync::Arc::clone(snap), record_rep, record_aud }
    }

    /// The bound snapshot the module was verified on.
    pub(crate) fn snapshot(&self) -> &std::sync::Arc<ClosureSnapshot> {
        &self.snap
    }

    /// Test fixtures only: an authority with the given flags.
    #[cfg(test)]
    pub(crate) fn for_test(snap: &std::sync::Arc<ClosureSnapshot>, record_rep: bool, record_aud: bool) -> Self {
        Self { snap: std::sync::Arc::clone(snap), record_rep, record_aud }
    }

    /// Test inspection only: `(record_rep, record_aud)`.
    #[cfg(test)]
    pub(crate) fn flags_for_test(&self) -> (bool, bool) {
        (self.record_rep, self.record_aud)
    }
}

/// Snapshot authority a native build grants, collected per accepted module and written once
/// the scheduler drains (C05 selection extraction, hashed in `VERIFIER_RUST_BOUNDARY`; it was
/// inline in `build_project_modules_native_inner`). A module is collected only in a kernel-audit
/// build of a trusted project, never for a hygiene negative control, and only for the replay and
/// audit halves its snapshot authority asks to record; modules are grouped by snapshot.
#[derive(Default)]
pub(crate) struct SnapshotRecordPlan {
    groups: Vec<(usize, std::sync::Arc<ClosureSnapshot>, Vec<String>, Vec<String>)>,
}

impl SnapshotRecordPlan {
    /// Collects `module`, whose compile step was accepted under snapshot authority `auth`.
    pub(crate) fn accept(&mut self, kernel_audit: bool, is_untrusted: bool, module: &str, auth: &SnapshotAuthority) {
        let SnapshotAuthority { snap, record_rep, record_aud } = auth;
        if !kernel_audit
            || is_untrusted
            || crate::splitter::hygiene_negative_control_module(module)
            || !(*record_rep || *record_aud)
        {
            return;
        }
        let ptr = std::sync::Arc::as_ptr(snap) as usize;
        let idx = match self.groups.iter().position(|(p, _, _, _)| *p == ptr) {
            Some(idx) => idx,
            None => {
                self.groups.push((ptr, std::sync::Arc::clone(snap), Vec::new(), Vec::new()));
                self.groups.len() - 1
            }
        };
        if *record_rep {
            self.groups[idx].2.push(module.to_string());
        }
        if *record_aud {
            self.groups[idx].3.push(module.to_string());
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Per group: snapshot identity, replay modules, audit modules.
    #[cfg(test)]
    pub(crate) fn selected(&self) -> Vec<(usize, Vec<String>, Vec<String>)> {
        self.groups.iter().map(|(p, _, r, a)| (*p, r.clone(), a.clone())).collect()
    }

    /// Writes the collected rows, one snapshot at a time, stopping at the first error. Nothing
    /// is written unless this is a kernel-audit build.
    pub(crate) fn record(
        self,
        kernel_audit: bool,
        store: &TurboStore,
        cfg: &crate::module_builder::ProjectConfig,
        live_lean_path_env: &str,
    ) -> Result<()> {
        if !kernel_audit {
            return Ok(());
        }
        for (_, snap, replayed, audited) in self.groups {
            record_snapshot_modules_in_store(store, cfg, &snap, &replayed, &audited, live_lean_path_env, None)?;
        }
        Ok(())
    }
}

/// The identity under which authority for snapshot module `m` is recorded and looked up: its
/// `.olean` inside the bound snapshot (`snap_batch` searches the snapshot's own directory, so its
/// artifact and transitive environment digests are of the snapshot bytes), and whether it binds
/// the kernel policy, decided by its original live identity (root package or dependency).
pub(crate) fn snapshot_module_authority_identity(
    snap: &ClosureSnapshot,
    snap_batch: &mut crate::module_builder::ReplayLookupBatchCache,
    live_batch: &crate::module_builder::ReplayLookupBatchCache,
    m: &str,
) -> Result<(PathBuf, bool)> {
    let Some(snap_olean) = snap_batch.resolve_module_olean(m) else {
        anyhow::bail!("Verified module `{m}` missing `.olean` in bound closure snapshot: fail-closed");
    };
    let Some((ref orig_olean, _)) = snap.entries.get(m).and_then(|e| e.as_ref()) else {
        anyhow::bail!("Verified module `{m}` missing origin entry in bound closure snapshot: fail-closed");
    };
    Ok((snap_olean, live_batch.is_root_module_olean(orig_olean)))
}

/// Records replay / audit authority for modules verified against `snap`, one batch per call.
/// Built once per snapshot, so its digest memos serve every batch recorded through it.
pub(crate) fn snapshot_authority_recorder<'a>(
    store: &'a TurboStore,
    cfg: &'a crate::module_builder::ProjectConfig,
    snap: &'a ClosureSnapshot,
    live_lean_path_env: &str,
    extra_root_lib: Option<&Path>,
) -> Result<impl FnMut(&[String], &[String]) -> Result<()> + 'a> {
    let (snap_lp, _) = ensure_bound_audit_closure(snap, "audit_record_authority")?;
    let parent_snap_lp = snapshot_parent_search_path(snap).unwrap_or(snap_lp);
    let live_batch = crate::module_builder::ReplayLookupBatchCache::new_with_extra_root_lib(
        store,
        cfg,
        live_lean_path_env,
        extra_root_lib,
    );
    let mut snap_batch = crate::module_builder::ReplayLookupBatchCache::new_with_extra_root_lib(
        store,
        cfg,
        &parent_snap_lp,
        extra_root_lib,
    );
    let record = move |replayed: &[String], audited: &[String]| -> Result<()> {
        let mods = replayed.iter().map(|m| (m, false));
        let mut rows = Vec::with_capacity(replayed.len() + audited.len());
        for (m, is_audit) in mods.chain(audited.iter().map(|m| (m, true))) {
            let (snap_olean, binds_policy) =
                snapshot_module_authority_identity(snap, &mut snap_batch, &live_batch, m)?;
            let dig = crate::module_builder::compute_replayed_olean_ilean_digest(&snap_olean)
                .with_context(|| {
                    format!(
                        "Failed to compute snapshot `.olean`+`.ilean` digest for `{}`",
                        m
                    )
                })?;
            let env_dig = snap_batch
                .compute_env_digest_with_binds_policy(cfg, &snap_olean, binds_policy)
                .with_context(|| {
                    format!(
                        "Failed to compute snapshot transitive import environment digest for `{}`",
                        m
                    )
                })?;
            rows.push((m, is_audit, dig, env_dig));
        }
        // The snapshot is re-checked once per batch, after every digest above was read and
        // before any row is written: each check re-stats the whole closure, so a check per
        // module made recording a large cone (Mathlib) quadratic.
        ensure_bound_audit_closure(snap, "audit_record_post")?;
        let (version, tc, roots) = (
            ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
            live_batch.disallowed_roots(),
        );
        for (m, is_audit, dig, env_dig) in rows {
            if is_audit {
                let policy_dig = compute_module_audit_policy_digest(cfg, m);
                store.record_kernel_audited_olean(
                    &dig,
                    &env_dig,
                    version,
                    tc,
                    &policy_dig,
                    m,
                    roots,
                )?;
            } else {
                store.record_kernel_replayed_olean(&dig, &env_dig, version, tc, m, roots)?;
            }
        }
        Ok(())
    };
    Ok(record)
}

/// Allowlist override env vars honored by `ZygoteWorker.lean` / host audit helpers.
/// `audit-spec --kernel` strips every one before spawning the kernel reader so caller-exported
/// environment variables can never weaken the kernel witness.
const KERNEL_AUDIT_CLEARED_ALLOW_ENVS: &[&str] = &[
    "TURBO_LEAN_ALLOWED_AXIOMS",
    "TURBO_LEAN_ALLOWED_AXIOMS_FROM_CONFIG",
    "TURBO_LEAN_ALLOWED_UNSAFE",
    "TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG",
    "TURBO_LEAN_ALLOWED_CSIMP",
    "TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG",
    "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
    "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG",
    "TURBO_LEAN_ALLOWED_FFI",
    "TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG",
    "TURBO_LEAN_TRUSTED_HOST_EFFECTS",
    "TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG",
    "TURBO_LEAN_TRUSTED_PURE_ELAB",
    "TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG",
    "TURBO_LEAN_ALLOW_MACRO_CMD",
    "TURBO_LEAN_ALLOW_MACRO_CMD_FROM_CONFIG",
];

/// The audit JSON contains user-controlled names. Only diagnostic output is evidence
/// of a runtime panic. Direct kernel replay has no JSON reply.
pub(crate) fn check_module_diagnostics(
    stdout: &str,
    stderr: &str,
    reply_line: Option<&str>,
    modules: &[String],
) -> Result<()> {
    if std::env::var("TURBO_LEAN_AUDIT_CPU").as_deref() == Ok("1") {
        for line in stderr.lines().filter(|l| l.starts_with("[audit-cpu] ")) {
            eprintln!("{line}");
        }
    }
    if let Some(line) = stderr
        .lines()
        .chain(stdout.lines().filter(|line| Some(line.trim()) != reply_line))
        .find(|line| is_runtime_panic_text(line))
    {
        anyhow::bail!(
            "[TurboLean.KernelReplay] runtime panic despite successful exit for {modules:?}: {line}"
        );
    }
    Ok(())
}

pub(crate) fn check_replay_diagnostics(
    out: &std::process::Output,
    modules: &[String],
) -> Result<()> {
    check_module_diagnostics(
        &String::from_utf8_lossy(&out.stdout),
        &String::from_utf8_lossy(&out.stderr),
        None,
        modules,
    )
}

/// Strictly validate a single-module `--audit-modules` subprocess reply for `audit-spec --kernel`.
/// Enforces the same fail-closed invariants as `parse_audit_modules_reply`: rejects empty/multi-line
/// or non-JSON stdout, missing/multiple/mismatched `audited` entries, `used_sorry` or non-empty
/// `sorry_decls`, `ok: true` with non-empty `violations` or non-zero exit, and exit 0 with
/// `ok: false` or violations. A legitimate kernel rejection (non-zero exit, `ok: false`, exact
/// matching `audited`, no `sorry` fields) returns `Ok(reply)` with `reply.ok == false` so the
/// caller can surface `kernel_violations`.
pub(crate) fn parse_module_kernel_audit_reply(
    out: &std::process::Output,
    mod_name: &str,
) -> Result<ZygoteAuditModulesReply> {
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let non_empty_lines: Vec<&str> = stdout_str
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if non_empty_lines.len() != 1 {
        anyhow::bail!(
            "In-kernel `.olean` auditor produced {} non-empty stdout lines (expected exactly 1 JSON object, exit={}):\nstdout: {}\nstderr: {}",
            non_empty_lines.len(),
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        );
    }
    let json_line = non_empty_lines[0];
    if !(json_line.starts_with('{') && json_line.ends_with('}')) {
        anyhow::bail!(
            "In-kernel `.olean` auditor stdout is not a JSON object (exit={}):\nstdout: {}\nstderr: {}",
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        );
    }
    let mut reply: ZygoteAuditModulesReply = serde_json::from_str(json_line).map_err(|e| {
        anyhow::anyhow!(
            "In-kernel `.olean` auditor gave no verdict (exit={}, {e}):\nstdout: {}\nstderr: {}",
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        )
    })?;
    let expected = [mod_name.to_string()];
    if reply.audited.as_deref() != Some(&expected[..]) {
        anyhow::bail!(
            "In-kernel `.olean` auditor `audited` list {:?} did not match requested `{mod_name}` (exit={}):\nstdout: {}\nstderr: {}",
            reply.audited,
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        );
    }
    if reply.used_sorry || !reply.sorry_decls.is_empty() {
        anyhow::bail!(
            "In-kernel `.olean` auditor reported `sorry` usage for `{mod_name}` (used_sorry={}, sorry_decls={:?}, exit={}): fail-closed",
            reply.used_sorry,
            reply.sorry_decls,
            out.status
        );
    }
    if reply.ok && !reply.violations.is_empty() {
        anyhow::bail!(
            "In-kernel `.olean` auditor returned contradictory `ok: true` with {} violation(s) for `{mod_name}` (exit={}): fail-closed",
            reply.violations.len(),
            out.status
        );
    }
    if reply.ok && !out.status.success() {
        anyhow::bail!(
            "In-kernel `.olean` auditor returned `ok: true` with non-zero exit status ({}) for `{mod_name}`: fail-closed",
            out.status
        );
    }
    if out.status.success() && (!reply.ok || !reply.violations.is_empty()) {
        anyhow::bail!(
            "In-kernel `.olean` auditor exited 0 with rejected verdict for `{mod_name}` (ok={}, violations={}): fail-closed",
            reply.ok,
            reply.violations.len()
        );
    }
    if reply.ok {
        check_module_diagnostics(&stdout_str, &stderr_str, Some(json_line), &expected)?;
    }
    if !reply.ok && reply.violations.is_empty() {
        reply.violations.push(format!(
            "[TurboLean.KernelGate] auditor rejected `{mod_name}` without a violation (exit={})",
            out.status
        ));
    }
    Ok(reply)
}

/// Read-only kernel audit for `audit-spec --kernel`: replay `mod_name` from a sealed `.olean`
/// closure snapshot through `--audit-modules` and return the auditor's verdict, including its
/// violations, without failing on them. `Err` means the reader itself could not run or answer.
pub(crate) fn read_module_kernel_audit_reply(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    lean_path_env: &str,
) -> Result<ZygoteAuditModulesReply> {
    anyhow::ensure!(
        !mod_name.trim().is_empty(),
        "In-kernel `.olean` audit received an empty module name: fail-closed"
    );
    let mod_names = vec![mod_name.to_string()];
    let snap = materialize_bound_audit_closure(cfg, &mod_names, lean_path_env)?;
    let (snap_lp, _) = ensure_bound_audit_closure(&snap, "audit_spec_kernel_before")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
    let lp = snapshot_parent_search_path(&snap).unwrap_or(snap_lp);
    let (mut cmd, timeout) = kernel_reader_command(&store.root, cfg, &lp, &[], false)?;
    for key in KERNEL_AUDIT_CLEARED_ALLOW_ENVS {
        cmd.env_remove(key);
    }
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("TURBO_LEAN_ALLOWED_") {
            cmd.env_remove(k);
        }
    }
    cmd.arg("--audit-modules");
    for a in hardcoded_pinned_ffi_allow_args(cfg, &mod_names) {
        cmd.arg(a);
    }
    cmd.arg(mod_name);
    let out = crate::module_builder::run_command_with_timeout_pinned_fd(
        &mut cmd, timeout, false, pinned_fd,
    )
    .context("Failed to execute in-kernel `.olean` auditor (`--audit-modules`)")?;
    ensure_live_closure_matches_snapshot(&snap, "audit_spec_kernel_after")?;
    parse_module_kernel_audit_reply(&out, mod_name)
}

/// Execute `--proved-runs-audit` inside a sealed `0o500` `.olean` closure snapshot for
/// `audit-spec --kernel --proved-runs`, returning the structured executable-reachability,
/// trust-boundary, `@[csimp]`, and in-kernel equivalence-bridge report.
pub(crate) fn read_proved_runs_kernel_audit_reply(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    cert_mods: &[String],
    cert_ctx: &ProvedRunsCertInputContext,
    lean_path_env: &str,
) -> Result<ProvedRunsAuditReply> {
    anyhow::ensure!(
        !mod_names.is_empty() && mod_names.iter().all(|m| !m.trim().is_empty()),
        "In-kernel `--proved-runs-audit` received empty module list: fail-closed"
    );
    let mut closure_mods: Vec<String> = mod_names.to_vec();
    for cm in cert_mods {
        if !cm.trim().is_empty() && !closure_mods.contains(cm) {
            closure_mods.push(cm.clone());
        }
    }
    let ctx_json = serde_json::to_vec(cert_ctx)
        .context("Failed to serialize ProvedRuns certificate context")?;
    let mut ctx_hex = String::with_capacity(ctx_json.len() * 2);
    for b in &ctx_json {
        use std::fmt::Write;
        let _ = write!(&mut ctx_hex, "{b:02x}");
    }
    let snap = materialize_bound_audit_closure(cfg, &closure_mods, lean_path_env)?;
    let (snap_lp, _) = ensure_bound_audit_closure(&snap, "proved_runs_audit_before")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
    let lp = snapshot_parent_search_path(&snap).unwrap_or(snap_lp);
    let (mut cmd, timeout) = kernel_reader_command(&store.root, cfg, &lp, &[], false)?;
    for key in KERNEL_AUDIT_CLEARED_ALLOW_ENVS {
        cmd.env_remove(key);
    }
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("TURBO_LEAN_ALLOWED_") {
            cmd.env_remove(k);
        }
    }
    cmd.arg("--proved-runs-audit");
    cmd.arg(format!("--cert-ctx-hex={ctx_hex}"));
    for cm in cert_mods {
        if !cm.trim().is_empty() {
            cmd.arg(format!("--cert-mod={}", cm.trim()));
        }
    }
    for m in &closure_mods {
        cmd.arg(m);
    }
    let out = crate::module_builder::run_command_with_timeout_pinned_fd(
        &mut cmd, timeout, false, pinned_fd,
    )
    .context("Failed to execute in-kernel `.olean` auditor (`--proved-runs-audit`)")?;
    ensure_live_closure_matches_snapshot(&snap, "proved_runs_audit_after")?;

    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let non_empty_lines: Vec<&str> = stdout_str
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if non_empty_lines.len() != 1 {
        anyhow::bail!(
            "In-kernel `--proved-runs-audit` produced {} non-empty stdout lines (expected 1 JSON object, exit={}):\nstdout: {}\nstderr: {}",
            non_empty_lines.len(),
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        );
    }
    let reply: ProvedRunsAuditReply = serde_json::from_str(non_empty_lines[0]).map_err(|e| {
        anyhow::anyhow!(
            "Malformed `--proved-runs-audit` JSON reply (exit={}, {e}):\nstdout: {}\nstderr: {}",
            out.status,
            stdout_str.trim(),
            stderr_str.trim()
        )
    })?;
    if !reply.ok || !out.status.success() {
        let err_detail = reply
            .error
            .unwrap_or_else(|| format!("exit={}, stderr={}", out.status, stderr_str.trim()));
        anyhow::bail!("In-kernel `--proved-runs-audit` failed: {err_detail}");
    }
    if reply.audited != closure_mods {
        anyhow::bail!(
            "In-kernel `--proved-runs-audit` audited {:?} did not match requested {:?}",
            reply.audited,
            closure_mods
        );
    }
    Ok(reply)
}

pub(crate) fn audit_compiled_modules_with_zygote(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
) -> Result<()> {
    audit_compiled_modules_with_zygote_options(
        store,
        cfg,
        mod_names,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
        false,
    )
}

pub(crate) fn audit_compiled_modules_with_zygote_options(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    allow_sorry_axiom: bool,
) -> Result<()> {
    let _ = audit_compiled_modules_with_zygote_snapshot(
        store,
        cfg,
        mod_names,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
        allow_sorry_axiom,
    )?;
    Ok(())
}

pub(crate) fn audit_compiled_modules_with_zygote_snapshot(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    allow_sorry_axiom: bool,
) -> Result<Option<ClosureSnapshot>> {
    if mod_names.is_empty() {
        return Ok(None);
    }
    let mut sorted: Vec<String> = mod_names.to_vec();
    sorted.sort();
    sorted.dedup();
    if is_untrusted {
        // Validate the caller's live search paths against the untrusted sandbox gate first, then
        // bind-mount only the immutable `ClosureSnapshot` directory inside `bwrap` so multi-module
        // closure pre-replay and `--skip-child-replay` policy audit read identical sealed bytes.
        validate_untrusted_audit_caller_paths(cfg, lean_path_env, extra_ro_binds)?;
    }
    let snap = materialize_bound_audit_closure(cfg, &sorted, lean_path_env)?;
    let (snap_lp, snap_dir) = ensure_bound_audit_closure(&snap, "audit_before_replay")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
    let parent_snap_lp = snapshot_parent_search_path(&snap).unwrap_or_else(|| snap_lp.clone());
    let snap_binds: Vec<PathBuf> = if is_untrusted {
        vec![snap_dir]
    } else {
        Vec::new()
    };
    // Pre-replay multi-module batches via topological `--kernel-replay-closure` slices against
    // the sealed snapshot `LEAN_PATH` so `--audit-modules --skip-child-replay` and authority
    // recording read the exact same immutable bytes.
    let pre_replayed = if sorted.len() > 1 {
        let replay_lp = if is_untrusted {
            &snap_lp
        } else {
            &parent_snap_lp
        };
        kernel_replay_modules_exec_pinned(
            &store.root,
            cfg,
            &sorted,
            replay_lp,
            &snap_binds,
            is_untrusted,
            pinned_fd,
            None,
        )?;
        true
    } else {
        false
    };
    let _ = ensure_bound_audit_closure(&snap, "audit_after_replay")?;
    let batch_sz = if pre_replayed && !is_untrusted {
        audit_batch_size().max(32)
    } else {
        audit_batch_size()
    };
    let chunks: Vec<&[String]> = sorted.chunks(batch_sz).collect();
    let should_record_chunk = |chunk: &[String]| -> bool {
        !is_untrusted
            && !allow_sorry_axiom
            && extra_ro_binds.is_empty()
            && !chunk.is_empty()
            && chunk
                .iter()
                .all(|m| snap.entries.get(m).and_then(|e| e.as_ref()).is_some())
    };
    // One budget-derived hard cap for every audit worker this function spawns, sized
    // from the budget at the SAME worker count the fan-out reads (`replay_jobs_env`,
    // so a pre-clamped `TURBO_LEAN_REPLAY_JOBS` drives both): the per-worker quotient
    // `export_replay_worker_budget` advertises, with the floor and headroom applied.
    // The fan-out below never runs wider than that parallelism, so worker count times
    // cap stays tied to the budget, and the sequential branches run under the same
    // share (sibling processes can hold the rest of the budget). Untrusted audits keep
    // the sandbox's own fixed RLIMIT_DATA (the callee ignores the cap when untrusted).
    let audit_budget = super::replay_worker_budget_with_jobs(super::replay_jobs_env(), is_untrusted);
    let audit_rlimit_mb = if is_untrusted {
        None
    } else {
        audit_budget.child_rlimit_mb()
    };
    if is_untrusted || chunks.len() <= 1 {
        for chunk in chunks {
            let (chunk_lp, _) = ensure_bound_audit_closure(&snap, "audit_before_chunk")?;
            audit_compiled_module_batch_exec_pinned(
                &store.root,
                cfg,
                chunk,
                &chunk_lp,
                &snap_binds,
                is_untrusted,
                allow_sorry_axiom,
                pre_replayed,
                pinned_fd,
                audit_rlimit_mb,
            )?;
            let _ = ensure_bound_audit_closure(&snap, "audit_after_chunk")?;
            if should_record_chunk(chunk) {
                record_snapshot_modules_in_store(
                    store,
                    cfg,
                    &snap,
                    chunk,
                    chunk,
                    lean_path_env,
                    None,
                )?;
            }
        }
        ensure_live_closure_matches_snapshot(&snap, "audit_complete")?;
        return Ok(Some(snap));
    }
    let parallelism = super::replay_jobs_env()
        .unwrap_or_else(|| {
            let cores = std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4);
            if pre_replayed {
                cores
            } else {
                cores.div_ceil(4).max(1)
            }
        })
        .min(chunks.len())
        .min(audit_budget.parallelism.max(1));
    if parallelism <= 1 {
        for chunk in chunks {
            let (chunk_lp, _) = ensure_bound_audit_closure(&snap, "audit_before_chunk")?;
            audit_compiled_module_batch_exec_pinned(
                &store.root,
                cfg,
                chunk,
                &chunk_lp,
                &[],
                false,
                allow_sorry_axiom,
                pre_replayed,
                pinned_fd,
                audit_rlimit_mb,
            )?;
            let _ = ensure_bound_audit_closure(&snap, "audit_after_chunk")?;
            if should_record_chunk(chunk) {
                record_snapshot_modules_in_store(
                    store,
                    cfg,
                    &snap,
                    chunk,
                    chunk,
                    lean_path_env,
                    None,
                )?;
            }
        }
        ensure_live_closure_matches_snapshot(&snap, "audit_complete")?;
        return Ok(Some(snap));
    }
    let bootstrap_env = build_auditor_bootstrap_env(cfg);
    let _ = ensure_zygote_binary_at(&store.root, &cfg.lean_bin, &bootstrap_env)?;
    let store_root = store.root.clone();
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
    let record_lock: std::sync::Mutex<()> = std::sync::Mutex::new(());
    std::thread::scope(|s| {
        for _ in 0..parallelism {
            s.spawn(|| loop {
                if first_err.lock().map(|g| g.is_some()).unwrap_or(true) {
                    break;
                }
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= chunks.len() {
                    break;
                }
                let chunk = chunks[idx];
                let res = ensure_bound_audit_closure(&snap, "audit_before_chunk").and_then(
                    |(chunk_lp, _)| {
                        audit_compiled_module_batch_exec_pinned(
                            &store_root,
                            cfg,
                            chunk,
                            &chunk_lp,
                            &[],
                            false,
                            allow_sorry_axiom,
                            pre_replayed,
                            pinned_fd,
                            audit_rlimit_mb,
                        )?;
                        let _ = ensure_bound_audit_closure(&snap, "audit_after_chunk")?;
                        Ok(())
                    },
                );
                let res = res.and_then(|()| {
                    if should_record_chunk(chunk) {
                        let _guard = record_lock
                            .lock()
                            .map_err(|_| anyhow::anyhow!("audit record mutex poisoned"))?;
                        let worker_store = TurboStore::open(Some(&store_root))?;
                        record_snapshot_modules_in_store(
                            &worker_store,
                            cfg,
                            &snap,
                            chunk,
                            chunk,
                            lean_path_env,
                            None,
                        )?;
                    }
                    Ok(())
                });
                if let Err(e) = res {
                    if let Ok(mut g) = first_err.lock() {
                        if g.is_none() {
                            *g = Some(e);
                        }
                    }
                    break;
                }
            });
        }
    });
    if let Some(e) = first_err.into_inner().ok().flatten() {
        return Err(e);
    }
    ensure_live_closure_matches_snapshot(&snap, "audit_complete")?;
    Ok(Some(snap))
}

/// Unified closure replay + soundness audit for `certify_head_statement_modules_and_replay` in
/// trusted mode: replays `audit_mods ∪ replay_only_mods` together in a single topological closure
/// batch pass so interleaved packages (e.g. `Verity.Core` -> `Compiler.*` -> `Verity.Macro`) do not
/// taint/fragment each other's closure slices, then runs `--audit-modules --skip-child-replay` over
/// `audit_mods` only and persists replay authority for both sets (including `extra_root_lib`
/// overlay `.olean` roots).
#[cfg(test)]
pub(crate) fn replay_and_audit_modules_with_zygote(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    audit_mods: &[String],
    replay_only_mods: &[String],
    lean_path_env: &str,
    extra_root_lib: Option<&Path>,
) -> Result<()> {
    let _ = replay_and_audit_modules_with_zygote_snapshot(
        store,
        cfg,
        audit_mods,
        replay_only_mods,
        lean_path_env,
        extra_root_lib,
    )?;
    Ok(())
}

pub(crate) fn replay_and_audit_modules_with_zygote_snapshot(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    audit_mods: &[String],
    replay_only_mods: &[String],
    lean_path_env: &str,
    extra_root_lib: Option<&Path>,
) -> Result<Option<ClosureSnapshot>> {
    let mut sorted_audit: Vec<String> = audit_mods.to_vec();
    sorted_audit.sort();
    sorted_audit.dedup();
    let mut union_mods: Vec<String> =
        Vec::with_capacity(sorted_audit.len() + replay_only_mods.len());
    union_mods.extend(sorted_audit.iter().cloned());
    union_mods.extend(replay_only_mods.iter().cloned());
    union_mods.sort();
    union_mods.dedup();
    if union_mods.is_empty() {
        return Ok(None);
    }
    let snap = materialize_bound_audit_closure(cfg, &union_mods, lean_path_env)?;
    // Authority is recorded per replay slice and per audit chunk as soon as it passed (#795), so
    // an interrupted or OOM-killed run resumes from the verified batches. A failed slice or chunk
    // records nothing, and audit rows follow only once every module replayed.
    let mut record = snapshot_authority_recorder(store, cfg, &snap, lean_path_env, extra_root_lib)?;
    replay_and_audit_on_bound_snapshot(
        &store.root,
        cfg,
        &snap,
        &union_mods,
        &sorted_audit,
        audit_batch_size().max(32),
        None,
        &mut record,
    )?;
    drop(record);
    ensure_live_closure_matches_snapshot(&snap, "replay_and_audit_complete")?;
    Ok(Some(snap))
}

/// Per-request `--audit-modules` policy for callers whose policy is a resolved request map (the
/// CoW pool) instead of this process's ambient env. When set it replaces the ambient
/// `allow_sorry` axiom env and `pinned_ffi_allow_args` on every audit command, bisected halves
/// included; it never touches kernel replay, which is policy-independent.
pub(crate) type AuditPolicyHook<'a> = &'a (dyn Fn(&mut Command, &[String]) + Sync);

/// Two-phase independent kernel replay (topological closure slices, parallel) of `union_mods`,
/// then a parallel `--audit-modules --skip-child-replay` pass over `sorted_audit` in chunks of
/// `audit_batch`, all reading the one already-bound `snap` (re-checked before and after every
/// phase and chunk). `record(replayed, audited)` runs on this thread as slices and chunks pass.
#[allow(clippy::too_many_arguments)]
pub(crate) fn replay_and_audit_on_bound_snapshot(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    snap: &ClosureSnapshot,
    union_mods: &[String],
    sorted_audit: &[String],
    audit_batch: usize,
    policy_hook: Option<AuditPolicyHook<'_>>,
    record: &mut dyn FnMut(&[String], &[String]) -> Result<()>,
) -> Result<()> {
    let (snap_lp, _) = ensure_bound_audit_closure(snap, "replay_and_audit_before_replay")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(snap);
    let parent_snap_lp = snapshot_parent_search_path(snap).unwrap_or_else(|| snap_lp.clone());
    kernel_replay_modules_exec_pinned(
        store_root,
        cfg,
        union_mods,
        &parent_snap_lp,
        &[],
        false,
        pinned_fd,
        Some(&mut |slice: &[String]| record(slice, &[])),
    )?;
    let _ = ensure_bound_audit_closure(snap, "replay_and_audit_after_replay")?;
    if !sorted_audit.is_empty() {
        let chunks: Vec<&[String]> = sorted_audit.chunks(audit_batch.max(1)).collect();
        // D3: audit children load their chunk's import closure too; weigh and admit them the
        // same way as replay slices (heaviest first, estimates within the memory budget).
        let audit_mem_budget_mb = replay_memory_budget_mb();
        // A budget no slice reaches a quarter of: estimates only, never split (audit chunks
        // are already sized by `audit_batch`).
        let chunk_est_mb: Vec<u64> = match audit_mem_budget_mb {
            Some(_) => {
                plan_memory_weighted_replay_slices(
                    cfg,
                    &parent_snap_lp,
                    chunks.iter().map(|c| c.to_vec()).collect(),
                    u64::MAX / 8,
                )
                .1
            }
            None => vec![0; chunks.len()],
        };
        let audit_admission =
            MemoryAdmission::new(audit_mem_budget_mb.map_or(0, replay_anon_budget_mb));
        let mut audit_order: Vec<usize> = (0..chunks.len()).collect();
        audit_order.sort_by_key(|&i| std::cmp::Reverse(chunk_est_mb[i]));
        // One budget-derived cap for this fan-out, sized at the same worker count the
        // fan-out reads (`replay_jobs_env`); the worker count below is clamped by the
        // budget's parallelism too. This path audits trusted artifacts only.
        let audit_budget = super::replay_worker_budget_with_jobs(super::replay_jobs_env(), false);
        let audit_rlimit_mb = audit_budget.child_rlimit_mb();
        let parallelism = super::replay_jobs_env()
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            })
            .min(chunks.len())
            .min(audit_budget.parallelism.max(1));
        if parallelism <= 1 {
            for chunk in chunks {
                let (chunk_lp, _) =
                    ensure_bound_audit_closure(snap, "replay_and_audit_before_chunk")?;
                audit_compiled_module_batch_exec_pinned_inner(
                    store_root,
                    cfg,
                    chunk,
                    &chunk_lp,
                    &[],
                    false,
                    false,
                    true,
                    pinned_fd,
                    audit_rlimit_mb,
                    false,
                    policy_hook,
                )?;
                let _ = ensure_bound_audit_closure(snap, "replay_and_audit_after_chunk")?;
                record(&[], chunk)?;
            }
        } else {
            let bootstrap_env = build_auditor_bootstrap_env(cfg);
            let _ = ensure_zygote_binary_at(store_root, &cfg.lean_bin, &bootstrap_env)?;
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
            let (done_tx, done_rx) = std::sync::mpsc::channel::<usize>();
            std::thread::scope(|s| {
                for _ in 0..parallelism {
                    let (done_tx, next_idx, first_err) = (done_tx.clone(), &next_idx, &first_err);
                    let chunks = &chunks;
                    let (audit_order, chunk_est_mb, audit_admission) =
                        (&audit_order, &chunk_est_mb, &audit_admission);
                    s.spawn(move || loop {
                        let failed = || first_err.lock().map(|g| g.is_some()).unwrap_or(true);
                        if failed() {
                            break;
                        }
                        let pos = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if pos >= audit_order.len() {
                            break;
                        }
                        let idx = audit_order[pos];
                        let Some(_slot) = audit_admission.acquire(chunk_est_mb[idx], &failed) else {
                            break;
                        };
                        if let Err(e) =
                            ensure_bound_audit_closure(snap, "replay_and_audit_before_chunk")
                                .and_then(|(chunk_lp, _)| {
                                    audit_compiled_module_batch_exec_pinned_inner(
                                        store_root,
                                        cfg,
                                        chunks[idx],
                                        &chunk_lp,
                                        &[],
                                        false,
                                        false,
                                        true,
                                        pinned_fd,
                                        audit_rlimit_mb,
                                        false,
                                        policy_hook,
                                    )?;
                                    let _ = ensure_bound_audit_closure(
                                        snap,
                                        "replay_and_audit_after_chunk",
                                    )?;
                                    Ok(())
                                })
                        {
                            if let Ok(mut g) = first_err.lock() {
                                if g.is_none() {
                                    *g = Some(e);
                                }
                            }
                            break;
                        }
                        let _ = done_tx.send(idx);
                    });
                }
                drop(done_tx);
                // Chunks are recorded on this thread (the store is not shared) as they pass.
                for idx in done_rx {
                    if let Err(e) = record(&[], chunks[idx]) {
                        if let Ok(mut g) = first_err.lock() {
                            g.get_or_insert(e);
                        }
                        break;
                    }
                }
            });
            if let Some(e) = first_err.into_inner().ok().flatten() {
                return Err(e);
            }
        }
    }
    Ok(())
}

pub(crate) fn compute_module_audit_policy_digest(
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
) -> String {
    let base_policy = crate::splitter::current_policy_identity();
    let ffi_args = pinned_ffi_allow_args(cfg, &[mod_name.to_string()]);
    if base_policy.is_empty() && ffi_args.is_empty() {
        return String::new();
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-audit-policy-v1\n");
    h.update(&(base_policy.len() as u64).to_le_bytes());
    h.update(base_policy.as_bytes());
    for a in &ffi_args {
        h.update(&(a.len() as u64).to_le_bytes());
        h.update(a.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

pub(super) fn replay_closure_batch_size() -> usize {
    std::env::var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(32)
}

pub(crate) fn verify_proof_irrelevant_olean_update_exec(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    old_olean_path: &Path,
    new_olean_path: &Path,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
) -> Result<bool> {
    if mod_name.trim().is_empty() || !old_olean_path.is_file() || !new_olean_path.is_file() {
        return Ok(false);
    }
    let (mut cmd, timeout) =
        kernel_reader_command(store_root, cfg, lean_path_env, extra_ro_binds, false)?;
    cmd.arg("--verify-proof-irrelevant-olean-update")
        .arg(mod_name)
        .arg(old_olean_path)
        .arg(new_olean_path);
    let out = crate::module_builder::run_command_with_timeout(&mut cmd, timeout, false)?;
    Ok(out.status.success())
}

/// Compute a global topological ordering of all non-toolchain `.olean` modules transitively
/// reachable from `mod_names`, then partition `mod_names` into topological closure slices of at
/// most `batch_size` such that no module outside a slice transitively bridges two modules in that
/// slice (so `importModulesCore` on the slice's frontier never imports any target in the slice).
/// The memory budget kernel replay plans against: an operator `TURBO_LEAN_MAX_MEMORY_MB`, else
/// the detected cgroup budget (D1). `None` (no budget known) keeps count-only scheduling.
pub(super) fn replay_memory_budget_mb() -> Option<u64> {
    let explicit = std::env::var("TURBO_LEAN_MAX_MEMORY_MB")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0);
    combine_replay_budgets(explicit, crate::shm_cache::cgroup_capped_budget_mb())
}

/// An operator budget never plans past the detected cgroup budget (#D3-02).
pub(super) fn combine_replay_budgets(explicit: Option<u64>, cgroup: Option<u64>) -> Option<u64> {
    match (explicit, cgroup) {
        (Some(e), Some(c)) => Some(e.min(c)),
        (e, c) => e.or(c),
    }
}

/// Share of the memory budget the admitted children's estimated private (anonymous) RSS may
/// use: the rest stays page cache for the shared, mmapped `.olean` closure they all read
/// (EXP-C03: admitting ~100% of `memory.high` to children left no page cache and livelocked in
/// reclaim). `TURBO_LEAN_REPLAY_ANON_BUDGET_PCT`, default 50.
pub(super) fn replay_anon_budget_mb(budget_mb: u64) -> u64 {
    let pct = std::env::var("TURBO_LEAN_REPLAY_ANON_BUDGET_PCT")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&p| (1..=100).contains(&p))
        .unwrap_or(50);
    (budget_mb.saturating_mul(pct) / 100).max(1)
}

/// Modules per slice once a slice's estimate exceeds a quarter of the budget: such a child loads
/// most of the closure anyway, so fewer modules per child bound the work lost to a failure and
/// let bisection reach single modules quickly.
const HEAVY_REPLAY_SLICE_MODULES: usize = 4;

/// Estimated peak RSS (MiB) of a replay child for `closure_bytes` of imported `.olean`s:
/// `TURBO_LEAN_REPLAY_CLOSURE_RSS_PCT` percent (default 150) of the closure plus 512 MiB.
pub(super) fn replay_slice_rss_estimate_mb(closure_bytes: u64) -> u64 {
    let pct = std::env::var("TURBO_LEAN_REPLAY_CLOSURE_RSS_PCT")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&p| p > 0)
        .unwrap_or(150);
    512u64.saturating_add((closure_bytes / (1024 * 1024)).saturating_mul(pct) / 100)
}

/// D3: split slices whose estimated child RSS exceeds a quarter of `budget_mb` into contiguous
/// runs of at most [`HEAVY_REPLAY_SLICE_MODULES`] (slices list their modules in global
/// topological order, so a contiguous run keeps the "no outside module bridges two members"
/// invariant), and return each slice's RSS estimate from the `.olean` bytes of the union of
/// its members' transitive (non-toolchain) import closures.
pub(super) fn plan_memory_weighted_replay_slices(
    cfg: &crate::module_builder::ProjectConfig,
    lean_path_env: &str,
    batches: Vec<Vec<String>>,
    budget_mb: u64,
) -> (Vec<Vec<String>>, Vec<u64>) {
    plan_replay_slices_with(batches, budget_mb, replay_module_cost_lookup(cfg, lean_path_env))
}

/// [`ModuleCost`] of a module along `lean_path_env` (then the toolchain).
pub(super) fn replay_module_cost_lookup<'a>(
    cfg: &'a crate::module_builder::ProjectConfig,
    lean_path_env: &str,
) -> impl Fn(&str) -> ModuleCost + 'a {
    let mut dirs: Vec<PathBuf> = std::env::split_paths(lean_path_env).collect();
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() && !dirs.contains(&cfg.toolchain_lib_lean) {
        dirs.push(cfg.toolchain_lib_lean.clone());
    }
    let tc_gh = (!cfg.lean_githash.is_empty()).then_some(cfg.lean_githash.as_str());
    move |m: &str| {
        let Some(p) = crate::module_builder::resolve_olean_along_search_dirs(&dirs, m) else {
            return ModuleCost::Unknown;
        };
        if !cfg.toolchain_lib_lean.as_os_str().is_empty()
            && crate::module_builder::is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, tc_gh, &p)
        {
            return ModuleCost::Toolchain;
        }
        match (
            crate::module_builder::read_olean_binary_imports_cached(&p),
            fs::metadata(&p),
        ) {
            (Ok((imps, _)), Ok(md)) => {
                ModuleCost::Known(imps.into_iter().map(|i| i.module).collect(), md.len())
            }
            _ => ModuleCost::Unknown,
        }
    }
}

/// Estimate input for one module of a replay slice's import closure.
#[derive(Clone)]
pub(super) enum ModuleCost {
    /// Non-toolchain module: its direct imports and its own `.olean` bytes.
    Known(Vec<String>, u64),
    /// A verified toolchain artifact: zero estimated cost, imports not followed.
    Toolchain,
    /// Unresolved, unreadable header or missing metadata (#D3-02): the slice's cost is unknown.
    Unknown,
}

/// RSS estimate of a set of modules replayed by one child, from the `.olean` bytes of the union of
/// their transitive (non-toolchain) import closures, shared dependencies counted once. The one
/// estimator for planned slices and for the parts a capacity split makes of them (EXP-C05 §7.8,
/// the shared closure-union approach), memoized per module.
pub(super) struct ClosureUnionEstimator<L> {
    lookup: L,
    memo: std::collections::HashMap<String, ModuleCost>,
}

impl<L: Fn(&str) -> ModuleCost> ClosureUnionEstimator<L> {
    pub(super) fn new(lookup: L) -> Self {
        Self { lookup, memo: std::collections::HashMap::new() }
    }

    /// [`replay_slice_rss_estimate_mb`] of the closure union of `members`, or
    /// [`UNKNOWN_SLICE_ESTIMATE_MB`] when any module of it has an unknown cost.
    pub(super) fn estimate(&mut self, members: &[String]) -> u64 {
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut work: Vec<String> = members.to_vec();
        let mut total = 0u64;
        while let Some(m) = work.pop() {
            if !seen.insert(m.clone()) {
                continue;
            }
            let cost = match self.memo.get(&m) {
                Some(c) => c.clone(),
                None => {
                    let c = (self.lookup)(&m);
                    self.memo.insert(m.clone(), c.clone());
                    c
                }
            };
            match cost {
                ModuleCost::Known(imps, bytes) => {
                    total = total.saturating_add(bytes);
                    work.extend(imps.into_iter().filter(|i| !seen.contains(i)));
                }
                ModuleCost::Toolchain => {}
                ModuleCost::Unknown => return UNKNOWN_SLICE_ESTIMATE_MB,
            }
        }
        replay_slice_rss_estimate_mb(total)
    }
}

/// Estimate of a slice whose closure cost is unknown: admitted only when nothing else runs.
pub(super) const UNKNOWN_SLICE_ESTIMATE_MB: u64 = u64::MAX / 4;

/// D3 planner over an injectable cost lookup: split slices whose estimate exceeds a quarter of
/// `budget_mb` into contiguous runs of at most [`HEAVY_REPLAY_SLICE_MODULES`] (slices list their
/// modules in global topological order, so a contiguous run keeps the "no outside module bridges
/// two members" invariant), and estimate each slice from the `.olean` bytes of the union of its
/// members' transitive import closures (shared dependencies counted once per slice). A slice
/// touching any [`ModuleCost::Unknown`] module gets [`UNKNOWN_SLICE_ESTIMATE_MB`].
pub(super) fn plan_replay_slices_with(
    batches: Vec<Vec<String>>,
    budget_mb: u64,
    lookup: impl Fn(&str) -> ModuleCost,
) -> (Vec<Vec<String>>, Vec<u64>) {
    let mut estimator = ClosureUnionEstimator::new(lookup);
    let mut estimate = |members: &[String]| estimator.estimate(members);
    let mut out_batches = Vec::with_capacity(batches.len());
    let mut out_est = Vec::with_capacity(batches.len());
    for batch in batches {
        let est = estimate(&batch);
        if est.saturating_mul(4) > budget_mb && batch.len() > HEAVY_REPLAY_SLICE_MODULES {
            for chunk in batch.chunks(HEAVY_REPLAY_SLICE_MODULES) {
                out_est.push(estimate(chunk));
                out_batches.push(chunk.to_vec());
            }
        } else {
            out_est.push(est);
            out_batches.push(batch);
        }
    }
    (out_batches, out_est)
}

/// Admission of replay children by estimated RSS (D3): a child starts only when the running
/// charges plus its own estimate fit the budget, or when nothing else runs (an over-budget slice
/// runs alone, bounded by the cgroup, or by its `RLIMIT_DATA` under an operator budget), but never
/// beside a resident process that it does not fit next to. A zero budget admits everything
/// (count-only scheduling).
///
/// D05-01 (EXP-C05 Stage 1): estimates can be far too low (a Mathlib slice of about 32 modules,
/// inferred from its argv word count, estimated under 4.8 GiB peaked at 34,081 MiB beside an
/// 11,876 MiB sibling and pinned the cgroup at
/// `memory.high`). So each admitted child is charged the larger of its estimate and its observed
/// anonymous RSS ([`Self::observe`]): a grown child holds the budget it really uses and blocks
/// further admissions. Above the preemption threshold ([`Self::with_preemption_mb`], off by
/// default pending evidence) with two or more children running, [`Self::preemption_victim`]
/// requests the cancellation of one child. The request goes through the child's owning wait
/// loop ([`crate::module_builder::ChildCancel`]). Only an attempt that cancellation actually
/// ended is replayed again later, alone ([`ReplayPreempted`], [`attempt_outcome`]).
pub(super) struct MemoryAdmission {
    budget_mb: u64,
    /// Measured headroom for a start with nothing of ours running (`None` from the probe:
    /// capacity unknown), and the bounded wait before such a start is declared exhausted.
    idle_headroom: Option<(IdleHeadroomProbe, std::time::Duration)>,
    /// Operator memory budget used as known capacity when the probe reports none (parity with
    /// the model's operator-only capacity): headroom is the budget less our resident and reserved
    /// memory. `None`: unknown capacity stays unknown.
    operator_fallback_mb: Option<u64>,
    /// Running children above this total (charges plus reserved plus resident) preempt the
    /// youngest; 0 disables preemption.
    preempt_mb: u64,
    state: std::sync::Mutex<AdmissionState>,
    cv: std::sync::Condvar,
    /// Held outside any slot (budget shaping): counts against the budget but does not keep an
    /// over-budget slice from running alone.
    reserved_mb: std::sync::atomic::AtomicU64,
    /// A resident process outside any slot (the replay spine server, H-C4c, C04-10): counts
    /// against the budget, and a slice running alone must fit beside it too.
    resident_mb: std::sync::atomic::AtomicU64,
}

/// The admitted slots, by admission order (ids only grow).
#[derive(Default)]
struct AdmissionState {
    /// Sum of the slots' charges.
    in_use_mb: u64,
    slots: std::collections::BTreeMap<u64, SlotCharge>,
    next_id: u64,
}

#[derive(Clone, Default)]
struct SlotCharge {
    est_mb: u64,
    /// Peak observed anonymous RSS of the slot's children.
    observed_mb: u64,
    /// The child currently running for the slot: telemetry only, never used to signal.
    pid: Option<i32>,
    /// Cancellation of the slot's children, delivered by their owning wait loop.
    cancel: std::sync::Arc<crate::module_builder::ChildCancel>,
}

impl SlotCharge {
    fn charge_mb(&self) -> u64 {
        self.est_mb.max(self.observed_mb)
    }
}

impl AdmissionState {
    fn recompute(&mut self) {
        self.in_use_mb = self.slots.values().map(SlotCharge::charge_mb).fold(0, u64::saturating_add);
    }
}

pub(super) struct AdmissionSlot<'a> {
    admission: &'a MemoryAdmission,
    id: u64,
}

impl AdmissionSlot<'_> {
    /// The child now running for this slot, or `None` once it exited. Used for memory and CPU
    /// telemetry only; cancellation goes through [`Self::cancel_token`].
    pub(super) fn set_pid(&self, pid: Option<i32>) {
        self.admission.with_slot(self.id, |c| c.pid = pid);
    }

    /// The cancellation token the slot's children run under (passed to their owning wait loop).
    pub(super) fn cancel_token(&self) -> std::sync::Arc<crate::module_builder::ChildCancel> {
        self.admission.with_slot(self.id, |c| c.cancel.clone()).unwrap_or_default()
    }

    /// Peak observed anonymous RSS of this slot's children (MiB).
    pub(super) fn observed_mb(&self) -> u64 {
        self.admission.with_slot(self.id, |c| c.observed_mb).unwrap_or(0)
    }
}

impl Drop for AdmissionSlot<'_> {
    fn drop(&mut self) {
        let mut g = self.admission.state.lock().unwrap_or_else(|e| e.into_inner());
        g.slots.remove(&self.id);
        g.recompute();
        drop(g);
        self.admission.cv.notify_all();
    }
}

/// Probe of [`MemoryAdmission`]'s idle headroom (MiB).
pub(super) type IdleHeadroomProbe = Box<dyn Fn() -> Option<u64> + Send + Sync>;

/// The outcome of [`MemoryAdmission::acquire_bounded`].
/// [`MemoryAdmission::gate_solo_unit`]: whether one unit of a slice running alone may start.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) enum UnitGate {
    Fits,
    /// The measured headroom stayed below the unit's estimate for the whole bounded wait.
    Exhausted { headroom_mb: u64, est_mb: u64 },
    Cancelled,
}

pub(super) enum Acquired<'a> {
    Slot(AdmissionSlot<'a>),
    /// `cancelled()` (another slice failed).
    Cancelled,
    /// Nothing of ours runs, the start's prediction is known, and the measured headroom stayed
    /// below it for the whole bounded wait. The child is never started into it.
    Exhausted { headroom_mb: u64, est_mb: u64 },
}

impl MemoryAdmission {
    pub(super) fn new(budget_mb: u64) -> Self {
        Self {
            budget_mb,
            idle_headroom: None,
            operator_fallback_mb: None,
            preempt_mb: 0,
            state: std::sync::Mutex::new(AdmissionState::default()),
            cv: std::sync::Condvar::new(),
            reserved_mb: std::sync::atomic::AtomicU64::new(0),
            resident_mb: std::sync::atomic::AtomicU64::new(0),
        }
    }

    /// Check a start with nothing of ours running against `probe` (Director: unknown capacity is
    /// not measured zero headroom). With headroom known and below the prediction, wait up to
    /// `wait` (rechecking), then report [`Acquired::Exhausted`].
    pub(super) fn with_idle_headroom(mut self, probe: IdleHeadroomProbe, wait: std::time::Duration) -> Self {
        self.idle_headroom = Some((probe, wait));
        self
    }

    /// Apply the operator budget even when an ancestor also reports a limit.
    pub(super) fn with_operator_fallback(mut self, mb: Option<u64>) -> Self {
        self.operator_fallback_mb = mb;
        self
    }

    /// Idle headroom now (Director reviews of `5b71cab`/`63e7ddd`): the tighter of the measured
    /// headroom (cgroup ancestry, else `MemAvailable`) and the operator budget less our resident
    /// process, both less our **reserved** memory. Reserved memory is ours but in no counter yet, so
    /// it is charged on every source, an idle start and every solo retry alike. The resident process
    /// is in the measured counters (it runs in our cgroup) but not in the operator budget, so it is
    /// charged there only; an exhausted idle start retires it and remeasures before any grant
    /// ([`Self::acquire_bounded`]). `None`: capacity unknown.
    fn idle_headroom_now(&self) -> Option<u64> {
        let (probe, _) = self.idle_headroom.as_ref()?;
        let reserved = self.reserved_mb.load(std::sync::atomic::Ordering::SeqCst);
        let resident = self.resident_mb.load(std::sync::atomic::Ordering::SeqCst);
        let measured = probe().map(|h| h.saturating_sub(reserved));
        let operator = self.operator_fallback_mb.map(|b| b.saturating_sub(resident).saturating_sub(reserved));
        match (measured, operator) {
            (Some(h), Some(cap)) => Some(h.min(cap)),
            (h, cap) => h.or(cap),
        }
    }

    /// Gate the start of one unit of a slice that runs alone (its slot held, no child of ours
    /// running): a known estimate above the measured idle headroom waits, rechecking on the
    /// condition variable's 500 ms timeout (never spinning), for at most the bounded wait, then
    /// reports [`UnitGate::Exhausted`]. Unknown capacity or an unknown-cost estimate starts.
    pub(super) fn gate_solo_unit(&self, est_mb: u64, cancelled: &dyn Fn() -> bool) -> UnitGate {
        let Some((_, wait)) = self.idle_headroom.as_ref() else {
            return UnitGate::Fits;
        };
        if est_mb >= UNKNOWN_SLICE_ESTIMATE_MB {
            return UnitGate::Fits;
        }
        let since = std::time::Instant::now();
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if cancelled() {
                return UnitGate::Cancelled;
            }
            match self.idle_headroom_now() {
                None => return UnitGate::Fits,
                Some(h) if est_mb <= h => return UnitGate::Fits,
                Some(h) if since.elapsed() >= *wait => return UnitGate::Exhausted { headroom_mb: h, est_mb },
                Some(_) => {}
            }
            g = self
                .cv
                .wait_timeout(g, std::time::Duration::from_millis(500))
                .map(|(g, _)| g)
                .unwrap_or_else(|e| e.into_inner().0);
        }
    }

    /// Preempt above `preempt_mb` (0: never; ignored under a zero budget).
    pub(super) fn with_preemption_mb(mut self, preempt_mb: u64) -> Self {
        self.preempt_mb = if self.budget_mb == 0 { 0 } else { preempt_mb };
        self
    }

    /// Whether children are sampled and may be preempted.
    pub(super) fn preempts(&self) -> bool {
        self.preempt_mb > 0
    }

    fn with_slot<R>(&self, id: u64, f: impl FnOnce(&mut SlotCharge) -> R) -> Option<R> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let r = g.slots.get_mut(&id).map(f);
        g.recompute();
        r
    }

    /// Record `rss_mb` of slot `id`'s current child: its charge becomes the peak observed RSS
    /// when that exceeds its estimate.
    pub(super) fn observe(&self, id: u64, rss_mb: u64) {
        self.with_slot(id, |c| c.observed_mb = c.observed_mb.max(rss_mb));
    }

    /// `(slot id, pid)` of every running child.
    pub(super) fn live_children(&self) -> Vec<(u64, i32)> {
        let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        g.slots.iter().filter_map(|(id, c)| c.pid.map(|p| (*id, p))).collect()
    }

    /// With at least two **live owned attempts** (slots whose child is running: a pid set by its
    /// owning spawn hook) and the total above the preemption threshold, request the cancellation
    /// of a victim and return its slot id.
    ///
    /// - The total counts every slot's charge. That includes reservations: admitted slots with no
    ///   live child, before their child spawns or between two children.
    /// - Reservations are never the anchor and never a victim. Among the live attempts, the one
    ///   with the largest charge is the anchor and keeps running, as it would alone; the victim is
    ///   the youngest other live attempt, so the least work is lost and the anchor's charge then
    ///   keeps new children out.
    /// - One at a time: `None` while an earlier request is still held.
    /// - A lone live attempt is never preempted, whatever the reservations beside it: it is
    ///   bounded by the cgroup and the stall stop.
    pub(super) fn preemption_victim(&self) -> Option<u64> {
        if self.preempt_mb == 0 {
            return None;
        }
        let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let live: Vec<(u64, &SlotCharge)> = g.slots.iter().filter(|(_, c)| c.pid.is_some()).map(|(id, c)| (*id, c)).collect();
        if live.len() < 2 || g.slots.values().any(|c| c.cancel.requested()) {
            return None;
        }
        let total = g
            .in_use_mb
            .saturating_add(self.reserved_mb.load(std::sync::atomic::Ordering::SeqCst))
            .saturating_add(self.resident_mb.load(std::sync::atomic::Ordering::SeqCst));
        if total <= self.preempt_mb {
            return None;
        }
        // Among the live attempts only: the largest charge (the oldest among equals) anchors.
        let anchor = live.iter().rev().max_by_key(|(_, c)| c.charge_mb()).map(|(id, _)| *id)?;
        let (id, victim) = live.iter().rev().find(|(id, _)| *id != anchor)?;
        victim.cancel.request();
        Some(*id)
    }

    /// Request the cancellation of every slot's children (a stopped run).
    pub(super) fn cancel_all(&self) {
        let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        for c in g.slots.values() {
            c.cancel.request();
        }
    }

    pub(super) fn set_resident(&self, mb: u64) {
        let _g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        self.resident_mb.store(mb, std::sync::atomic::Ordering::SeqCst);
        self.cv.notify_all();
    }

    /// The resident process is gone: atomically drop its resident share and hold `reserved_mb`
    /// as plain budget shaping instead (D04-01).
    pub(super) fn transition_resident_to_reserved(&self, reserved_mb: u64) {
        let _g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        self.resident_mb.store(0, std::sync::atomic::Ordering::SeqCst);
        self.reserved_mb.store(reserved_mb, std::sync::atomic::Ordering::SeqCst);
        self.cv.notify_all();
    }

    /// Slots currently held (test inspection).
    #[cfg(test)]
    pub(super) fn slot_count(&self) -> usize {
        self.state.lock().unwrap_or_else(|e| e.into_inner()).slots.len()
    }

    #[cfg(test)]
    pub(super) fn set_reserved(&self, mb: u64) {
        let _g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        self.reserved_mb.store(mb, std::sync::atomic::Ordering::SeqCst);
        self.cv.notify_all();
    }

    /// Wait for room for `est_mb`; `None` once `cancelled()` (another slice failed).
    pub(super) fn acquire(&self, est_mb: u64, cancelled: &dyn Fn() -> bool) -> Option<AdmissionSlot<'_>> {
        self.acquire_with(est_mb, cancelled, &|| {})
    }

    /// [`Self::acquire`]; when `est_mb` does not fit beside the resident reservation even with
    /// nothing else running, `retire_resident` is called (without the lock) and must end that
    /// resident process and clear its reservation (`set_resident(0)`) instead of the slice
    /// exceeding the budget.
    pub(super) fn acquire_with(
        &self,
        est_mb: u64,
        cancelled: &dyn Fn() -> bool,
        retire_resident: &dyn Fn(),
    ) -> Option<AdmissionSlot<'_>> {
        match self.acquire_bounded(est_mb, cancelled, retire_resident) {
            Acquired::Slot(s) => Some(s),
            Acquired::Cancelled | Acquired::Exhausted { .. } => None,
        }
    }

    /// [`Self::acquire_with`], reporting a start into known exhausted capacity
    /// ([`Acquired::Exhausted`]) instead of admitting it. When nothing of ours runs, the
    /// prediction is known (not the unknown-cost sentinel) and the probe measures less headroom
    /// than the prediction, the request waits on the condition variable and rechecks until the
    /// bounded wait expires. It stays cancellable throughout and never holds a slot while
    /// waiting, so no deadlock.
    pub(super) fn acquire_bounded(
        &self,
        est_mb: u64,
        cancelled: &dyn Fn() -> bool,
        retire_resident: &dyn Fn(),
    ) -> Acquired<'_> {
        let est = if self.budget_mb == 0 { 0 } else { est_mb };
        let mut exhausted_since: Option<std::time::Instant> = None;
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let mut retired = false;
        loop {
            // Checked before every grant, also after a wake-up that found room (#D3-01).
            if cancelled() {
                return Acquired::Cancelled;
            }
            let reserved = self.reserved_mb.load(std::sync::atomic::Ordering::SeqCst);
            let resident = self.resident_mb.load(std::sync::atomic::Ordering::SeqCst);
            let idle = g.slots.is_empty();
            let alone = idle && (resident == 0 || est.saturating_add(resident) <= self.budget_mb);
            let fits = self.budget_mb == 0
                || alone
                || g.in_use_mb.saturating_add(est).saturating_add(reserved).saturating_add(resident) <= self.budget_mb;
            // A start with nothing of ours running: unknown capacity starts alone; known exhausted
            // headroom waits (bounded), then is reported, never started into.
            let idle_exhausted = match &self.idle_headroom {
                Some((_, wait)) if fits && idle && est_mb < UNKNOWN_SLICE_ESTIMATE_MB => match self.idle_headroom_now() {
                    Some(h) if est_mb > h => {
                        let since = *exhausted_since.get_or_insert_with(std::time::Instant::now);
                        if since.elapsed() >= *wait {
                            return Acquired::Exhausted { headroom_mb: h, est_mb };
                        }
                        true
                    }
                    _ => false,
                },
                _ => false,
            };
            if fits && !idle_exhausted {
                break;
            }
            if idle && resident > 0 && !retired {
                retired = true;
                drop(g);
                retire_resident();
                g = self.state.lock().unwrap_or_else(|e| e.into_inner());
                continue;
            }
            g = self
                .cv
                .wait_timeout(g, std::time::Duration::from_millis(500))
                .map(|(g, _)| g)
                .unwrap_or_else(|e| e.into_inner().0);
        }
        let id = g.next_id;
        g.next_id += 1;
        g.slots.insert(id, SlotCharge { est_mb: est, ..SlotCharge::default() });
        g.recompute();
        Acquired::Slot(AdmissionSlot { admission: self, id })
    }
}

/// A replay attempt whose child the memory sampler killed to bring the running children back
/// under the budget (D05-01). No verdict: nothing is recorded and nothing is reported as a
/// failure; the slice is replayed again, alone.
#[derive(Debug)]
pub(super) struct ReplayPreempted;

impl std::fmt::Display for ReplayPreempted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("kernel replay child preempted by memory admission")
    }
}

impl std::error::Error for ReplayPreempted {}

/// Whether D05-01 threshold preemption is enabled: off by default pending VM evidence
/// (`TURBO_LEAN_REPLAY_PREEMPT=1` enables it). The stall stop does not depend on it.
pub(super) fn replay_preemption_enabled() -> bool {
    std::env::var("TURBO_LEAN_REPLAY_PREEMPT").is_ok_and(|v| v.trim() == "1")
}

/// Stall window (s) of the replay stall stop, or `None` when disabled
/// (`TURBO_LEAN_REPLAY_STALL_STOP=0`). `TURBO_LEAN_REPLAY_STALL_WINDOW_SECS` (default 120).
pub(super) fn replay_stall_window_s() -> Option<u64> {
    if std::env::var("TURBO_LEAN_REPLAY_STALL_STOP").is_ok_and(|v| v.trim() == "0") {
        return None;
    }
    Some(
        std::env::var("TURBO_LEAN_REPLAY_STALL_WINDOW_SECS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&s| s >= 10)
            .unwrap_or(120),
    )
}

/// The result of one replay child attempt (D05-01 repair). It is [`ReplayPreempted`] only when
/// the owning wait loop delivered the cancellation, **and** the reaped child terminated by that
/// signal, **and** the child had not already reported a rejection: an explicit rejection marker
/// on its stderr stands before the cancellation (`recovery::classify`). Otherwise (success, a
/// real rejection, a crash, an I/O or timeout error) it is the attempt's actual result, even if a
/// cancellation was requested.
pub(super) fn attempt_outcome(
    out: Result<std::process::Output>,
    cancel: Option<&crate::module_builder::ChildCancel>,
) -> Result<std::process::Output> {
    match (out, cancel) {
        (Ok(o), Some(c))
            if c.cancelled(&o.status)
                && super::recovery::classify(
                    super::recovery::ChildEnd::of(&o.status),
                    true,
                    super::recovery::OomEvidence::Unknown,
                    true,
                    &String::from_utf8_lossy(&o.stderr),
                ) == Some(super::recovery::FailureClass::Resource) =>
        {
            crate::shm_cache::forgive_child_exit_status(&o.status);
            Err(anyhow::Error::new(ReplayPreempted))
        }
        (out, _) => out,
    }
}

/// One replay child's end, for the slice ladder ([`climb_slice_ladder`]).
pub(super) enum UnitEnd {
    Passed,
    /// A typed batch-only incompatibility (reported before any replay): not a verdict.
    Incompatible((String, String, String), std::process::ExitStatus),
    /// A failed end: its class, the child's status (none when admission cancelled it before an
    /// end was observed) and the run's error text.
    Failed { class: super::recovery::FailureClass, status: Option<std::process::ExitStatus>, detail: String },
}

/// How one call of [`climb_slice_ladder`] ended without an error.
pub(super) enum LadderEnd {
    /// Every unit of the final rung passed; the failed children were forgiven.
    Committed,
    /// A unit must run alone and the caller runs several workers: the ladder and the failed
    /// exit statuses, to continue in the one-worker solo pass.
    Deferred(super::recovery::Ladder, Vec<std::process::ExitStatus>),
}

/// One slice's §7.6 ladder (shared `recovery::Ladder`), from its current rung to a verdict
/// (EXP-C05, hashed):
/// - a unit that must run alone waits for the solo pass when `defer_solo` (several workers);
/// - **every** unit that runs alone is first gated against the measured idle headroom with its
///   own estimate (`gate`): known exhausted headroom splits the unit (`split_front_for_capacity`)
///   and a single module that does not fit stops the run as infeasible at this capacity, without
///   starting it (per-retry exhausted capacity);
/// - a resource failure climbs; any other failure stops with the child's own report;
/// - typed batch-only isolation runs each member alone, counted against the attempt budget, and
///   any member's failure is its verdict;
/// - on commit, the failed children's exit statuses are forgiven; any stop keeps them.
pub(super) fn climb_slice_ladder(
    slice: &[String],
    mut ladder: super::recovery::Ladder,
    mut failed_ends: Vec<std::process::ExitStatus>,
    defer_solo: bool,
    gate: &mut dyn FnMut(&[String]) -> UnitGate,
    run_unit: &mut dyn FnMut(&[String]) -> Result<UnitEnd>,
) -> Result<LadderEnd> {
    let mut last_detail = String::new();
    loop {
        match ladder.next() {
            super::recovery::Step::Commit => {
                for status in &failed_ends {
                    crate::shm_cache::forgive_child_exit_status(status);
                }
                return Ok(LadderEnd::Committed);
            }
            // A child's verdict keeps its own report; a ladder limit (attempt budget,
            // incomplete coverage) names itself and the slice.
            super::recovery::Step::Fail(reason) => {
                if !last_detail.is_empty() && reason.ends_with(&last_detail) {
                    anyhow::bail!("{last_detail}");
                }
                anyhow::bail!(
                    "[TurboLean.KernelReplay] {reason}: slice of {} module(s) from `{}` after {} child run(s); stopping, nothing recorded for the slice",
                    slice.len(),
                    slice[0],
                    ladder.runs
                );
            }
            super::recovery::Step::Infeasible(m) => anyhow::bail!(
                "[TurboLean.KernelReplay] kernel replay infeasible at this capacity: `{m}` failed for resources replaying alone (retry ladder of a slice of {} module(s), {} child run(s)); stopping, nothing recorded for the slice:\n{last_detail}",
                slice.len(),
                ladder.runs
            ),
            super::recovery::Step::Run { unit, solo } => {
                if solo && defer_solo {
                    return Ok(LadderEnd::Deferred(ladder, failed_ends));
                }
                if solo {
                    match gate(&unit) {
                        UnitGate::Fits => {}
                        UnitGate::Cancelled => anyhow::bail!("kernel replay cancelled"),
                        UnitGate::Exhausted { headroom_mb, est_mb } => {
                            if ladder.split_front_for_capacity() {
                                eprintln!(
                                    "[turbo-lean] kernel replay unit of {} module(s) from `{}` is predicted at {est_mb} MiB above the measured headroom of {headroom_mb} MiB; splitting it",
                                    unit.len(),
                                    unit[0]
                                );
                                continue;
                            }
                            anyhow::bail!(
                                "[TurboLean.KernelReplay] kernel replay infeasible at this capacity: `{}` is predicted at {est_mb} MiB, but the measured headroom (limit − committed memory over the cgroup ancestry, or the operator budget) stayed at {headroom_mb} MiB with nothing of ours running; stopping without starting it, nothing recorded for its slice of {} module(s)",
                                unit[0],
                                slice.len()
                            );
                        }
                    }
                }
                ladder.started();
                match run_unit(&unit)? {
                    UnitEnd::Passed => ladder.on_success(),
                    UnitEnd::Incompatible((first, second, constant), status) => {
                        failed_ends.push(status);
                        eprintln!(
                            "[turbo-lean] kernel replay slice of {} module(s): `{first}` and `{second}` both declare `{constant}` and neither imports the other (batch-only); replaying each module alone",
                            unit.len()
                        );
                        for m in &unit {
                            match gate(std::slice::from_ref(m)) {
                                UnitGate::Fits => {}
                                UnitGate::Cancelled => anyhow::bail!("kernel replay cancelled"),
                                UnitGate::Exhausted { headroom_mb, est_mb } => anyhow::bail!(
                                    "kernel replay infeasible at this capacity: isolated module `{m}` needs {est_mb} MiB, idle headroom {headroom_mb} MiB"
                                ),
                            }
                            ladder.started();
                            if let UnitEnd::Failed { detail, .. } = run_unit(std::slice::from_ref(m))? {
                                anyhow::bail!("{detail}");
                            }
                        }
                        ladder.on_success();
                    }
                    UnitEnd::Failed { class, status, detail } => {
                        if class == super::recovery::FailureClass::Resource {
                            eprintln!(
                                "[turbo-lean] kernel replay of {} module(s) from `{}` failed for resources ({:?}, run {}); climbing the retry ladder",
                                unit.len(),
                                unit[0],
                                ladder.rung(),
                                ladder.runs
                            );
                            failed_ends.extend(status);
                        }
                        last_detail = detail;
                        ladder.on_failure(class, &last_detail);
                    }
                }
            }
        }
    }
}

/// Anonymous RSS (MiB) of process `pid`, from `/proc/<pid>/status`.
pub(super) fn process_anon_rss_mb(pid: i32) -> Option<u64> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let kb: u64 = status.lines().find_map(|l| l.strip_prefix("RssAnon:"))?.split_whitespace().next()?.parse().ok()?;
    Some(kb / 1024)
}

/// Telemetry and stall policy of [`drive_replay_slices`].
pub(super) struct ReplayMonitor<'m> {
    /// Anonymous RSS (MiB) of a running child (admission charges).
    pub sample_anon: &'m (dyn Fn(i32) -> Option<u64> + Sync),
    /// User CPU ticks of a running child (progress).
    pub sample_utime: &'m (dyn Fn(i32) -> Option<u64> + Sync),
    /// Effective ancestor memory pressure.
    pub pressure: &'m (dyn Fn() -> super::stall::Pressure + Sync),
    /// Monotonic seconds.
    pub now_s: &'m (dyn Fn() -> u64 + Sync),
    pub tick: std::time::Duration,
    /// The stall detector samples every this many ticks.
    pub sample_every: u32,
    /// Stall window (s); `None` disables the stall stop.
    pub stall_window_s: Option<u64>,
}

/// D05-01 parallel slice driver.
///
/// **Scheduling.** Up to `parallelism` workers take slices in `order`, admit each with `est` and
/// run it with `run`. The first error cancels the rest: no later admission.
///
/// **Capacity.** A start with nothing of ours running into known exhausted headroom
/// ([`Acquired::Exhausted`]) calls `split`: when it re-planned the slice (a capacity split), the
/// slice is set aside for the solo pass; otherwise the run stops as infeasible.
///
/// **Retries.** A slice whose attempt ends in [`ReplayPreempted`] is set aside and run again
/// after the parallel phase, alone. The executor returns it for a resource failure of the
/// parallel attempt (a delivered and observed cancellation, see [`attempt_outcome`], or a resource
/// end per `recovery::classify`); `run` then continues the slice's `recovery::Ladder` in the solo
/// pass. Any other result is the slice's verdict.
///
/// **Recording.** `record` sees every slice that replayed successfully exactly once, on the
/// calling thread, as soon as it completes. After the first recording error no later slice is
/// recorded.
///
/// **Monitoring.** While workers run (in both the parallel and the solo pass), a monitor thread:
/// - always charges every running child its observed anonymous RSS (admission and the
///   calibration log depend on it, whether or not preemption or the stall stop is on);
/// - with preemption enabled (off by default), requests the cancellation of the
///   [`MemoryAdmission::preemption_victim`];
/// - feeds the [`super::stall::StallDetector`] with effective ancestor pressure, completions and
///   the children's user CPU. On a diagnosed stall (sustained pressure, no progress), it stops the
///   run, one child included: the stall error is set first, every running child is then
///   cancelled through its owning wait loop (reaped before its slot is released), and the run
///   returns the error without retrying anything.
#[allow(clippy::too_many_arguments)]
pub(super) fn drive_replay_slices<'a>(
    order: &[usize],
    parallelism: usize,
    admission: &'a MemoryAdmission,
    est: &(dyn Fn(usize) -> u64 + Sync),
    retire: &(dyn Fn() + Sync),
    split: &(dyn Fn(usize) -> bool + Sync),
    run: &(dyn Fn(usize, Option<AdmissionSlot<'a>>, &dyn Fn() -> bool) -> Result<()> + Sync),
    monitor: &ReplayMonitor<'_>,
    record: &mut dyn FnMut(usize) -> Result<()>,
) -> Result<()> {
    let deferred = drive_replay_pass(order, parallelism, admission, est, retire, split, run, monitor, record)?;
    if deferred.is_empty() {
        return Ok(());
    }
    eprintln!("[turbo-lean] kernel replay: replaying {} deferred slice(s) alone", deferred.len());
    // Alone, one worker, still monitored (the stall stop covers a lone child). Nothing can be
    // cancelled for retry here: preemption needs two running slots, and a stall stop is an error.
    let again = drive_replay_pass(&deferred, 1, admission, est, retire, split, run, monitor, record)?;
    anyhow::ensure!(again.is_empty(), "kernel replay: a slice was cancelled in its solo replay: fail-closed");
    Ok(())
}

/// One pass of [`drive_replay_slices`]: the slices whose attempt was cancelled (to replay alone).
#[allow(clippy::too_many_arguments)]
fn drive_replay_pass<'a>(
    order: &[usize],
    parallelism: usize,
    admission: &'a MemoryAdmission,
    est: &(dyn Fn(usize) -> u64 + Sync),
    retire: &(dyn Fn() + Sync),
    split: &(dyn Fn(usize) -> bool + Sync),
    run: &(dyn Fn(usize, Option<AdmissionSlot<'a>>, &dyn Fn() -> bool) -> Result<()> + Sync),
    monitor: &ReplayMonitor<'_>,
    record: &mut dyn FnMut(usize) -> Result<()>,
) -> Result<Vec<usize>> {
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
    let set_err = |e: anyhow::Error| {
        if let Ok(mut g) = first_err.lock() {
            g.get_or_insert(e);
        }
    };
    let deferred: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());
    let completions = std::sync::atomic::AtomicU64::new(0);
    let (done_tx, done_rx) = std::sync::mpsc::channel::<usize>();
    std::thread::scope(|s| {
        for _ in 0..parallelism.max(1) {
            let done_tx = done_tx.clone();
            let (next_idx, first_err, set_err, deferred, completions) =
                (&next_idx, &first_err, &set_err, &deferred, &completions);
            s.spawn(move || loop {
                let failed = || first_err.lock().map(|g| g.is_some()).unwrap_or(true);
                if failed() {
                    break;
                }
                let pos = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if pos >= order.len() {
                    break;
                }
                let idx = order[pos];
                let slot = match admission.acquire_bounded(est(idx), &failed, retire) {
                    Acquired::Slot(slot) => slot,
                    Acquired::Cancelled => break,
                    // §7.8: a slice that can be split is re-planned into serial parts for the
                    // solo pass (each gated with its own estimate); a single module cannot be.
                    Acquired::Exhausted { .. } if split(idx) => {
                        deferred.lock().unwrap_or_else(|e| e.into_inner()).push(idx);
                        continue;
                    }
                    Acquired::Exhausted { headroom_mb, est_mb } => {
                        set_err(anyhow::anyhow!(
                            "[TurboLean.KernelReplay] kernel replay infeasible at this capacity: replay slice {idx} is predicted at {est_mb} MiB, but the measured headroom (limit − committed memory over the cgroup ancestry) stayed at {headroom_mb} MiB with nothing of ours running; stopping without starting it"
                        ));
                        break;
                    }
                };
                match run(idx, Some(slot), &failed) {
                    Ok(()) => {
                        completions.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        let _ = done_tx.send(idx);
                    }
                    Err(e) if e.is::<ReplayPreempted>() => {
                        deferred.lock().unwrap_or_else(|e| e.into_inner()).push(idx);
                    }
                    Err(e) => {
                        set_err(e);
                        break;
                    }
                }
            });
        }
        drop(done_tx);
        // The sole sender lives until the recorder drains or unwinds. Its drop interrupts
        // the monitor's wait so short passes do not pay the remainder of a sampling interval.
        let (_monitor_stop, stop_rx) = std::sync::mpsc::channel::<()>();
        // Observation (admission charges, calibration) always runs, in the parallel and the solo
        // pass alike; preemption and the stall stop are gated separately below.
        {
            let (set_err, completions) = (&set_err, &completions);
            s.spawn(move || {
                let mut detector = monitor.stall_window_s.map(super::stall::StallDetector::new);
                let mut stopped = false;
                let mut tick = 0u32;
                while matches!(stop_rx.try_recv(), Err(std::sync::mpsc::TryRecvError::Empty)) {
                    let live = admission.live_children();
                    for &(id, pid) in &live {
                        if let Some(mb) = (monitor.sample_anon)(pid) {
                            admission.observe(id, mb);
                        }
                    }
                    if !stopped && admission.preempts() {
                        if let Some(id) = admission.preemption_victim() {
                            eprintln!(
                                "[turbo-lean] kernel replay: running children exceed the memory budget; cancelling slot {id} through its wait loop"
                            );
                        }
                    }
                    tick = tick.wrapping_add(1);
                    if let Some(d) = detector.as_mut().filter(|_| !stopped && tick % monitor.sample_every.max(1) == 0) {
                        // User ticks of exactly the running set, `(slot, pid)` pairs, read now for
                        // every member: no tick carried over from an earlier sample or another pid.
                        // A gap (any member unreadable) is unknown progress, not zero progress;
                        // the detector restarts its window on a gap or a change of set.
                        let mut ids = live.clone();
                        ids.sort_unstable();
                        let mut set_id = 0xcbf2_9ce4_8422_2325u64;
                        let mut ticks = 0u64;
                        let mut all_read = true;
                        for &(slot, pid) in &ids {
                            for b in slot.to_le_bytes().iter().chain(pid.to_le_bytes().iter()) {
                                set_id = (set_id ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3);
                            }
                            match (monitor.sample_utime)(pid) {
                                Some(u) => ticks = ticks.saturating_add(u),
                                None => all_read = false,
                            }
                        }
                        let p = (monitor.pressure)();
                        let health = d.assess(super::stall::Sample {
                            t_s: (monitor.now_s)(),
                            high_events: p.high_events,
                            psi_full_avg10: p.psi_full_avg10,
                            scope: p.scope,
                            completions: completions.load(std::sync::atomic::Ordering::SeqCst),
                            live_set: (!ids.is_empty()).then_some(set_id),
                            // Nothing running: no CPU evidence at all (the detector clears its
                            // history and never accumulates such samples).
                            children_utime: (all_read && !ids.is_empty()).then_some(ticks),
                            running: live.len(),
                        });
                        if health == super::stall::Health::Stalled && !live.is_empty() {
                            stopped = true;
                            set_err(anyhow::anyhow!(
                                "[TurboLean.KernelReplay] kernel replay stalled: sustained memory pressure (cgroup `memory.high` events / PSI) without progress for {} s with {} child(ren) running; stopping (infeasible at this capacity, nothing recorded for the stalled slices)",
                                monitor.stall_window_s.unwrap_or(0),
                                live.len()
                            ));
                            admission.cancel_all();
                        }
                    }
                    if !matches!(stop_rx.recv_timeout(monitor.tick), Err(std::sync::mpsc::RecvTimeoutError::Timeout)) {
                        break;
                    }
                }
            });
        }
        // A panic in the recorder below must stop the workers now, not after they drain the
        // remaining slices (minutes on a cold Mathlib closure) and `scope` re-raises it.
        struct StopWorkersOnPanic<F: Fn()>(F);
        impl<F: Fn()> Drop for StopWorkersOnPanic<F> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    (self.0)();
                }
            }
        }
        let _stop = StopWorkersOnPanic(|| {
            set_err(anyhow::anyhow!("kernel replay slice recorder panicked"));
        });
        let mut recording_failed = false;
        for idx in done_rx {
            if recording_failed {
                continue;
            }
            if let Err(e) = record(idx) {
                recording_failed = true;
                set_err(e);
            }
        }
    });
    if let Some(e) = first_err.into_inner().unwrap_or(None) {
        return Err(e);
    }
    let mut deferred = deferred.into_inner().unwrap_or_else(|e| e.into_inner());
    deferred.sort_unstable();
    Ok(deferred)
}

/// One-shot release of a resident process's admission share (D04-01): `release` always ends the
/// resident process via `stop` (which may find it already gone) and, exactly once, moves its
/// share from resident to plain reservation, whether or not this call was the one that stopped it.
pub(super) struct ResidentBudgetRelease {
    released: std::sync::atomic::AtomicBool,
    reserved_after_mb: u64,
}

impl ResidentBudgetRelease {
    pub(super) fn new(reserved_after_mb: u64) -> Self {
        Self { released: std::sync::atomic::AtomicBool::new(false), reserved_after_mb }
    }

    pub(super) fn release(&self, admission: &MemoryAdmission, stop: impl FnOnce() -> bool) {
        let _ = stop();
        if !self.released.swap(true, std::sync::atomic::Ordering::SeqCst) {
            admission.transition_resident_to_reserved(self.reserved_after_mb);
        }
    }
}

pub(super) fn build_replay_closure_batches(
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    batch_size: usize,
) -> Result<Vec<Vec<String>>> {
    let mut dirs: Vec<PathBuf> = std::env::split_paths(lean_path_env).collect();
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() && !dirs.contains(&cfg.toolchain_lib_lean) {
        dirs.push(cfg.toolchain_lib_lean.clone());
    }
    let tc_gh = if cfg.lean_githash.is_empty() {
        None
    } else {
        Some(cfg.lean_githash.as_str())
    };
    let target_set: std::collections::HashSet<String> = mod_names.iter().cloned().collect();
    let mut path_memo: std::collections::HashMap<String, Option<PathBuf>> =
        std::collections::HashMap::new();
    let resolve_non_tc = |m: &str,
                          memo: &mut std::collections::HashMap<String, Option<PathBuf>>|
     -> Result<Option<PathBuf>> {
        if let Some(cached) = memo.get(m) {
            return Ok(cached.clone());
        }
        let Some(p) = crate::module_builder::resolve_olean_along_search_dirs(&dirs, m) else {
            return Ok(None);
        };
        if !cfg.toolchain_lib_lean.as_os_str().is_empty()
            && crate::module_builder::is_verified_toolchain_olean_file(
                &cfg.toolchain_lib_lean,
                tc_gh,
                &p,
            )
        {
            memo.insert(m.to_string(), None);
            return Ok(None);
        }
        memo.insert(m.to_string(), Some(p.clone()));
        Ok(Some(p))
    };

    // Iterative post-order DFS over all reachable non-toolchain `.olean`s for topological order.
    enum Frame {
        Enter(String),
        Exit(String),
    }
    let mut state: std::collections::HashMap<String, u8> = std::collections::HashMap::new(); // 1=visiting, 2=done
    let mut topo_all: Vec<String> = Vec::new();
    let mut roots: Vec<String> = target_set.iter().cloned().collect();
    roots.sort();
    for root in roots {
        if state.get(&root) == Some(&2) {
            continue;
        }
        let mut stack = vec![Frame::Enter(root)];
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(m) => {
                    match state.get(&m).copied() {
                        Some(2) => continue,
                        Some(1) => {
                            // Import cycle: fall back to single-module batches so replayAuditedModule reports cleanly.
                            return Ok(mod_names.iter().map(|s| vec![s.clone()]).collect());
                        }
                        _ => {}
                    }
                    let Some(path) = resolve_non_tc(&m, &mut path_memo)? else {
                        state.insert(m, 2);
                        continue;
                    };
                    let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(&path)?;
                    state.insert(m.clone(), 1);
                    stack.push(Frame::Exit(m));
                    for imp in imps.into_iter().rev() {
                        if state.get(&imp.module) != Some(&2) {
                            stack.push(Frame::Enter(imp.module));
                        }
                    }
                }
                Frame::Exit(m) => {
                    state.insert(m.clone(), 2);
                    topo_all.push(m);
                }
            }
        }
    }

    let (mut batches, seen_targets) = partition_replay_targets(
        topo_all,
        &target_set,
        batch_size,
        replay_batch_byte_budget(),
        |m| {
            let Some(Some(p)) = path_memo.get(m) else {
                return Ok((Vec::new(), 0));
            };
            let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(p)?;
            let bytes = fs::metadata(p).map_or(0, |md| md.len());
            Ok((imps.into_iter().map(|i| i.module).collect(), bytes))
        },
    )?;
    // Any target module whose `.olean` was missing on disk (so `resolve_non_tc` returned `None`)
    // MUST still be passed to `--kernel-replay-module` so it fails closed with the exact Lean error!
    for m in mod_names {
        if !seen_targets.contains(m) {
            batches.push(vec![m.clone()]);
        }
    }
    Ok(batches)
}

/// Default cap on the summed `.olean` bytes of one replay closure slice (#795): the slice child
/// loads all its members, so heavy modules (TauCeti, Mathlib) replay a few at a time or alone
/// instead of 32 at once. `TURBO_LEAN_REPLAY_BATCH_MAX_MB` overrides it.
const REPLAY_BATCH_BYTE_BUDGET_MB: u64 = 128;

fn replay_batch_byte_budget() -> u64 {
    std::env::var("TURBO_LEAN_REPLAY_BATCH_MAX_MB")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
        .unwrap_or(REPLAY_BATCH_BYTE_BUDGET_MB)
        .saturating_mul(1024 * 1024)
}

/// Partition the targets of `topo` (dependencies first) into slices of at most `batch_size`
/// modules and `byte_budget` summed `.olean` bytes; a target at or over the budget replays alone.
/// `info(m)` gives `m`'s direct imports and `.olean` size. Scanning while tracking `tainted`
/// (non-slice modules that transitively import the current slice) and flushing whenever a target
/// imports a tainted module guarantees no frontier import outside a slice can reach the slice.
/// Returns the slices and the targets seen in `topo`.
pub(super) fn partition_replay_targets(
    topo: Vec<String>,
    targets: &std::collections::HashSet<String>,
    batch_size: usize,
    byte_budget: u64,
    mut info: impl FnMut(&str) -> Result<(Vec<String>, u64)>,
) -> Result<(Vec<Vec<String>>, std::collections::HashSet<String>)> {
    let mut batches: Vec<Vec<String>> = Vec::new();
    let mut cur_batch: Vec<String> = Vec::new();
    let mut cur_bytes = 0u64;
    let mut cur_set = std::collections::HashSet::new();
    let mut tainted = std::collections::HashSet::new();
    let mut seen_targets = std::collections::HashSet::new();
    for m in topo {
        let (direct_imps, bytes) = info(&m)?;
        if targets.contains(&m) {
            seen_targets.insert(m.clone());
            let touches_tainted = direct_imps.iter().any(|imp| tainted.contains(imp));
            let over_budget = cur_bytes.max(bytes) >= byte_budget
                || cur_bytes.saturating_add(bytes) > byte_budget;
            if !cur_batch.is_empty()
                && (cur_batch.len() >= batch_size || touches_tainted || over_budget)
            {
                batches.push(std::mem::take(&mut cur_batch));
                cur_set.clear();
                tainted.clear();
                cur_bytes = 0;
            }
            cur_set.insert(m.clone());
            cur_batch.push(m);
            cur_bytes = cur_bytes.saturating_add(bytes);
        } else if !cur_set.is_empty()
            && direct_imps
                .iter()
                .any(|imp| cur_set.contains(imp) || tainted.contains(imp))
        {
            tainted.insert(m);
        }
    }
    if !cur_batch.is_empty() {
        batches.push(cur_batch);
    }
    Ok((batches, seen_targets))
}

pub(crate) fn kernel_replay_modules_exec_pinned(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    pinned_dir_raw_fd: Option<i32>,
    mut on_slice_replayed: Option<&mut dyn FnMut(&[String]) -> Result<()>>,
) -> Result<()> {
    for m in mod_names {
        anyhow::ensure!(
            !m.trim().is_empty(),
            "Kernel replay received an empty module name: fail-closed"
        );
    }
    if mod_names.is_empty() {
        return Ok(());
    }
    let worker_budget = if is_untrusted {
        1
    } else {
        super::replay_jobs_env().unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        })
    };
    let explicit_batch_cap = std::env::var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0);
    let slice_cap = if is_untrusted {
        replay_closure_batch_size().min(32)
    } else if let Some(explicit) = explicit_batch_cap {
        explicit
    } else {
        let base_cap = replay_closure_batch_size();
        if worker_budget > 1 && mod_names.len() > worker_budget {
            mod_names.len().div_ceil(worker_budget).clamp(16, base_cap)
        } else {
            base_cap
        }
    };
    let batches = build_replay_closure_batches(cfg, mod_names, lean_path_env, slice_cap)
        .unwrap_or_else(|_| mod_names.iter().map(|s| vec![s.clone()]).collect());
    // D3: weigh every slice by the `.olean` bytes of the import closure its child loads, split
    // heavy slices, and admit slices so their estimates fit the memory budget (heaviest first).
    let mem_budget_mb = (!is_untrusted).then(replay_memory_budget_mb).flatten();
    let (batches, slice_est_mb) = match mem_budget_mb {
        Some(budget_mb) => plan_memory_weighted_replay_slices(cfg, lean_path_env, batches, budget_mb),
        None => {
            let n = batches.len();
            (batches, vec![0; n])
        }
    };
    // One replay budget for this fan-out, sized at the same worker count the fan-out
    // reads (`replay_jobs_env`, so a pre-clamped `TURBO_LEAN_REPLAY_JOBS` drives both):
    // the worker count is clamped by the budget's own parallelism (how many estimated
    // workers fit `--max-memory-mb`), and the hard `RLIMIT_DATA` cap is the per-worker
    // share at that clamp, floored and widened by the headroom. Untrusted replays stay
    // single-worker under the sandbox's own fixed cap.
    let replay_budget =
        super::replay_worker_budget_with_jobs(super::replay_jobs_env(), is_untrusted);
    let parallelism = if is_untrusted {
        1
    } else {
        super::replay_jobs_env()
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            })
            .min(batches.len())
            .min(replay_budget.parallelism.max(1))
    };
    // Without an operator budget no `RLIMIT_DATA` is applied: the cgroup bounds RSS and admission
    // the concurrency (`ReplayWorkerBudget::child_rlimit_mb`).
    let per_worker_rlimit_mb = if is_untrusted { None } else { replay_budget.child_rlimit_mb() };
    // EXP-C04 H-C4c (opt-in, trusted only): slices whose closure lies in one shared spine replay in
    // CoW forks of a spine server; everything else (and any spine non-pass) uses the classic child.
    let spine = match mem_budget_mb {
        Some(budget_mb) if !is_untrusted && super::spine::replay_spine_enabled() => {
            super::spine::SpineRouting::start(
                store_root,
                cfg,
                lean_path_env,
                &batches,
                budget_mb,
                // The whole budget as the server's `RLIMIT_DATA`, under an operator budget only.
                replay_budget.per_worker_memory_mb.map(|_| budget_mb),
                pinned_dir_raw_fd,
                std::time::Duration::from_millis(super::audit_timeout_ms(false))
                    .max(std::time::Duration::from_secs(600)),
                replay_module_cost_lookup(cfg, lean_path_env),
            )
        }
        _ => None,
    };
    let routes = |i: usize| spine.as_ref().is_some_and(|sp| sp.routes(i));
    // C04-09: classic children (and spine fallbacks) keep their own cap; spine forks are capped by
    // the spine's own permits (`TURBO_LEAN_REPLAY_SPINE_JOBS`), held for each fork's lifetime.
    let classic_permits = super::spine::Permits::new(parallelism);
    let parallelism = spine.as_ref().map_or(parallelism, |sp| parallelism.max(sp.jobs));
    let anon_budget_mb = mem_budget_mb.map_or(0, replay_anon_budget_mb);
    // While the spine is resident the children share its pages instead of each mapping their own
    // closure, so they may use `TURBO_LEAN_REPLAY_SPINE_ANON_PCT`% (default 75) of the budget,
    // minus the spine; afterwards the classic share applies again.
    let spine_anon_mb = match (&spine, mem_budget_mb) {
        (Some(_), Some(b)) => (b.saturating_mul(
            std::env::var("TURBO_LEAN_REPLAY_SPINE_ANON_PCT")
                .ok()
                .and_then(|s| s.trim().parse::<u64>().ok())
                .filter(|p| (1..=100).contains(p))
                .unwrap_or(75),
        ) / 100)
            .max(anon_budget_mb),
        _ => anon_budget_mb,
    };
    // D05-01: children are charged their observed RSS, and above the whole replay budget the
    // youngest of several running children is preempted and replayed again alone.
    let preempt_mb = if replay_preemption_enabled() { mem_budget_mb.unwrap_or(0) } else { 0 };
    let start_wait = std::time::Duration::from_secs(
        std::env::var("TURBO_LEAN_REPLAY_START_WAIT_SECS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .unwrap_or(60),
    );
    let mut admission = MemoryAdmission::new(spine_anon_mb).with_preemption_mb(preempt_mb);
    if !is_untrusted {
        admission = admission
            .with_idle_headroom(Box::new(super::stall::ancestor_idle_headroom_mb), start_wait)
            .with_operator_fallback(mem_budget_mb);
    }
    if let Some(sp) = &spine {
        admission.set_resident(sp.spine_est_mb);
    }
    // Stopping the spine returns its share: the classic children's share applies again. The
    // release is decoupled from who stopped the server (D04-01): a server that already died
    // inside a failed exchange (`SpineForks::with_server`) must still free its resident share,
    // or an oversized classic fallback would wait for it forever.
    let spine_budget = ResidentBudgetRelease::new(spine_anon_mb.saturating_sub(anon_budget_mb));
    let stop_spine = |why: &str| {
        spine_budget.release(&admission, || spine.as_ref().is_some_and(|sp| sp.retire(why)));
    };
    // C04-10: a slice that does not fit beside the resident spine stops it first.
    let retire_spine = || stop_spine("a slice does not fit beside it in the memory budget");
    // EXP-C05 §7.6: each slice climbs the one production ladder (`recovery::Ladder`, shared with
    // the model): the parallel attempt; then, deferred to the solo pass, the whole slice alone,
    // its halves alone, a failing half's singletons alone. A singleton failing for resources
    // while alone is infeasible at this capacity. Only a resource failure (`recovery::classify`
    // on the child's own end and report) climbs; anything else stops the run at once. A deferred
    // slice's ladder and the exit statuses of its failed children wait here for the solo pass;
    // the statuses are forgiven only once the slice commits, so a stop keeps them in the ledger.
    let ladders: std::sync::Mutex<
        std::collections::HashMap<usize, (super::recovery::Ladder, Vec<std::process::ExitStatus>)>,
    > = Default::default();
    // A slice parked on its ladder (deferred to the solo pass) is admitted without a charge:
    // each of its units is gated inside the run against the measured headroom
    // (`MemoryAdmission::gate_solo_unit`).
    let slot_est_mb = |i: usize| {
        if ladders.lock().unwrap_or_else(|e| e.into_inner()).contains_key(&i) {
            return 0;
        }
        match &spine {
            Some(sp) if sp.routes(i) => sp.fork_est_mb[i],
            _ => slice_est_mb[i],
        }
    };
    let mut order: Vec<usize> = (0..batches.len()).collect();
    order.sort_by_key(|&i| (!routes(i), std::cmp::Reverse(slice_est_mb[i])));
    if let Some(b) = mem_budget_mb {
        let top: Vec<String> = order.iter().take(3).map(|&i| slice_est_mb[i].to_string()).collect();
        eprintln!(
            "[turbo-lean] kernel replay plan: {} slice(s) of {} module(s), budget {b} MiB (children admitted within {} MiB), heaviest estimates [{}] MiB",
            batches.len(),
            mod_names.len(),
            spine_anon_mb,
            top.join(", ")
        );
    }
    // One child of `slice` under `slot`. The monitor sees its pid for telemetry. A cancellation
    // is delivered by the child's owning wait loop, and the attempt is "cancelled" only when that
    // delivery succeeded and the child died of it; otherwise its actual result stands
    // (`attempt_outcome`, D05-01 repair).
    let run_child = |cmd: &mut Command, timeout: std::time::Duration, slot: Option<&AdmissionSlot<'_>>| {
        let cancel = slot.map(AdmissionSlot::cancel_token);
        let out = crate::module_builder::run_command_with_timeout_pinned_fd_observed(
            cmd,
            timeout,
            is_untrusted,
            pinned_dir_raw_fd,
            &|pid| {
                if let Some(s) = slot {
                    s.set_pid(i32::try_from(pid).ok());
                }
            },
            cancel.as_deref(),
        );
        if let Some(s) = slot {
            s.set_pid(None);
        }
        attempt_outcome(out, cancel.as_deref())
    };
    // One child replaying `unit`. `Err` stops the run (spawn failure, timeout, failing
    // diagnostics after a clean exit); a failed end goes to the ladder.
    let run_unit = |unit: &[String], slot: Option<&AdmissionSlot<'_>>| -> Result<UnitEnd> {
        let (mut cmd, base_timeout) =
            kernel_reader_command(store_root, cfg, lean_path_env, extra_ro_binds, is_untrusted)?;
        if let Some(mb) = per_worker_rlimit_mb {
            ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
        }
        let timeout = if unit.len() == 1 {
            cmd.args(["--kernel-replay-module", &unit[0]]);
            base_timeout
        } else {
            cmd.arg("--kernel-replay-closure");
            cmd.args(unit.iter().map(|s| s.as_str()));
            if is_untrusted {
                base_timeout
            } else {
                base_timeout.max(std::time::Duration::from_secs(600))
            }
        };
        let out = match run_child(&mut cmd, timeout, slot) {
            Ok(out) => out,
            // A delivered and observed cancellation whose child's own report is a resource end
            // (`attempt_outcome`): a resource failure of this unit.
            Err(e) if e.is::<ReplayPreempted>() => {
                return Ok(UnitEnd::Failed {
                    class: super::recovery::FailureClass::Resource,
                    status: None,
                    detail: format!("kernel replay of {} module(s) from `{}` cancelled by memory admission", unit.len(), unit[0]),
                })
            }
            Err(e) => {
                return Err(super::reader_timeout_context(
                    e,
                    &format!("independent kernel replay of {} module(s)", unit.len()),
                    timeout,
                    "raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`",
                    "Failed to execute independent kernel replay",
                ))
            }
        };
        if out.status.success() {
            check_replay_diagnostics(&out, unit)?;
            return Ok(UnitEnd::Passed);
        }
        if let Some(isolate) = replay_slice_incompatibility(&out, unit) {
            return Ok(UnitEnd::Incompatible(isolate, out.status));
        }
        let stderr = String::from_utf8_lossy(&out.stderr);
        let class = super::recovery::classify(
            super::recovery::ChildEnd::of(&out.status),
            slot.is_some_and(|s| s.cancel_token().delivered()),
            // No attempt-private cgroup, so no OOM attribution: shared-level `oom_kill` is pressure,
            // not victim attribution, and an unowned SIGKILL stays unexplained.
            super::recovery::OomEvidence::for_attempt(None),
            true,
            &stderr,
        )
        .unwrap_or(super::recovery::FailureClass::Unexplained);
        let note = ReplayWorkerBudget::memory_kill_note(&out.status, &stderr, per_worker_rlimit_mb);
        let detail = if unit.len() == 1 {
            format!(
                "[TurboLean.KernelReplay] independent kernel re-check of `{}` failed ({class:?}, exit={}):\n{}{note}",
                unit[0],
                out.status,
                stderr.trim()
            )
        } else {
            format!(
                "[TurboLean.KernelReplay] independent kernel replay of {} module(s) [{}] failed ({class:?}, exit={}); not retried:\n{}{note}",
                unit.len(),
                unit.iter().take(8).map(|m| format!("`{m}`")).collect::<Vec<_>>().join(", ")
                    + if unit.len() > 8 { ", …" } else { "" },
                out.status,
                stderr.trim()
            )
        };
        Ok(UnitEnd::Failed { class, status: Some(out.status), detail })
    };
    // Closure-union estimates of the units a capacity split makes (§7.8, shared approach).
    let estimator = std::sync::Mutex::new(ClosureUnionEstimator::new(replay_module_cost_lookup(cfg, lean_path_env)));
    let unit_est = |unit: &[String]| estimator.lock().unwrap_or_else(|e| e.into_inner()).estimate(unit);
    let run_replay_slice = |idx: usize, slot: Option<&AdmissionSlot<'_>>, failed: &dyn Fn() -> bool| -> Result<()> {
        let slice = &batches[idx];
        let resumed = ladders.lock().unwrap_or_else(|e| e.into_inner()).remove(&idx);
        // With several workers, a unit that must run alone waits for the one-worker solo pass.
        let defer_solo = resumed.is_none() && parallelism > 1;
        let (ladder, failed_ends) =
            resumed.unwrap_or_else(|| (super::recovery::Ladder::new(slice.clone()), Vec::new()));
        let mut gate = |unit: &[String]| admission.gate_solo_unit(unit_est(unit), failed);
        let mut run = |unit: &[String]| run_unit(unit, slot);
        match climb_slice_ladder(slice, ladder, failed_ends, defer_solo, &mut gate, &mut run)? {
            LadderEnd::Committed => Ok(()),
            LadderEnd::Deferred(ladder, failed_ends) => {
                eprintln!(
                    "[turbo-lean] kernel replay slice of {} module(s) from `{}` must run alone; replaying it after the parallel pass",
                    slice.len(),
                    slice[0]
                );
                ladders.lock().unwrap_or_else(|e| e.into_inner()).insert(idx, (ladder, failed_ends));
                Err(anyhow::Error::new(ReplayPreempted))
            }
        }
    };
    // §7.3a/§7.8: a slice whose start alone meets known exhausted headroom is split instead of
    // stopping the run: its ladder takes the capacity split (serial parts), and it is replayed
    // in the solo pass, each part gated against the measured headroom with its own estimate.
    // A single module cannot be split: the driver stops as infeasible.
    let split_for_capacity = |idx: usize| -> bool {
        let mut parked = ladders.lock().unwrap_or_else(|e| e.into_inner());
        if parked.contains_key(&idx) {
            return false;
        }
        let mut ladder = super::recovery::Ladder::new(batches[idx].clone());
        if !ladder.split_front_for_capacity() {
            return false;
        }
        eprintln!(
            "[turbo-lean] kernel replay slice of {} module(s) from `{}` does not fit the measured idle headroom; splitting it and replaying its parts alone",
            batches[idx].len(),
            batches[idx][0]
        );
        parked.insert(idx, (ladder, Vec::new()));
        true
    };
    // A routed slice passes only on the spine's exact clean verdict; otherwise its fork slot is
    // traded for a classic one and the classic child decides (and reports) as without the spine.
    let run_routed = |idx: usize, slot: Option<AdmissionSlot<'_>>, failed: &dyn Fn() -> bool| -> Result<()> {
        let slice = &batches[idx];
        let mut slot = slot;
        // A slice resumed on the retry ladder already left the spine.
        let resumed = ladders.lock().unwrap_or_else(|e| e.into_inner()).contains_key(&idx);
        if let Some(sp) = spine.as_ref().filter(|sp| !resumed && sp.routes(idx)) {
            let timeout = std::time::Duration::from_millis(super::audit_timeout_ms(false))
                .max(std::time::Duration::from_secs(if slice.len() > 1 { 600 } else { 0 }));
            let outcome = sp.replay(slice, timeout);
            if sp.finish_one() {
                stop_spine("every routed slice finished");
            }
            match outcome {
                super::spine::SpineOutcome::Passed => return Ok(()),
                super::spine::SpineOutcome::Refused(r) => eprintln!(
                    "[turbo-lean] kernel replay spine refused {slice:?} ({r}); replaying it classically"
                ),
                super::spine::SpineOutcome::Failed(e) => eprintln!(
                    "[turbo-lean] kernel replay spine did not pass {slice:?}; replaying it classically: {e}"
                ),
            }
            // Director `c05-b88e-spine-reviewed.patch`: the classic fallback is admitted like any
            // start, and known exhausted headroom is reported as such, not as a cancellation.
            if slot.take().is_some() {
                slot = Some(match admission.acquire_bounded(slice_est_mb[idx], failed, &retire_spine) {
                    Acquired::Slot(s) => s,
                    Acquired::Cancelled => anyhow::bail!("kernel replay cancelled"),
                    Acquired::Exhausted { headroom_mb, est_mb } => anyhow::bail!(
                        "[TurboLean.KernelReplay] kernel replay infeasible at this capacity: classic fallback for slice {idx} needs {est_mb} MiB, idle headroom {headroom_mb} MiB"
                    ),
                });
            }
        }
        let res = {
            let _classic = classic_permits.acquire();
            run_replay_slice(idx, slot.as_ref(), failed)
        };
        // D05-01 calibration: a slice that outgrew its estimate says by how much.
        if let Some(s) = &slot {
            let (observed, est) = (s.observed_mb(), slice_est_mb[idx]);
            if observed > est && est > 0 {
                eprintln!(
                    "[turbo-lean] kernel replay slice peaked at {observed} MiB anon (estimate {est} MiB): {} module(s) from `{}`",
                    slice.len(),
                    slice[0]
                );
            }
        }
        drop(slot);
        res
    };
    if parallelism > 1 {
        let bootstrap_env = build_auditor_bootstrap_env(cfg);
        let _ = ensure_zygote_binary_at(store_root, &cfg.lean_bin, &bootstrap_env)?;
    }
    // One worker keeps the batch order; several take the heaviest first. Either way the monitor
    // runs, so the stall stop also covers a lone child.
    let order: Vec<usize> = if parallelism <= 1 { (0..batches.len()).collect() } else { order };
    let started = std::time::Instant::now();
    let monitor = ReplayMonitor {
        sample_anon: &process_anon_rss_mb,
        sample_utime: &super::stall::process_user_ticks,
        pressure: &super::stall::ancestor_pressure,
        now_s: &|| started.elapsed().as_secs(),
        tick: std::time::Duration::from_millis(500),
        sample_every: 10,
        stall_window_s: replay_stall_window_s(),
    };
    let mut record = |idx: usize| -> Result<()> {
        match on_slice_replayed.as_mut() {
            Some(f) => f(&batches[idx]),
            None => Ok(()),
        }
    };
    drive_replay_slices(
        &order,
        parallelism,
        &admission,
        &slot_est_mb,
        &retire_spine,
        &split_for_capacity,
        &run_routed,
        &monitor,
        &mut record,
    )
}

/// Independent kernel replay (`--kernel-replay-closure` / `--kernel-replay-module`, one OS child
/// per bounded topological slice so import regions are reclaimed between batches) of trusted
/// dependency artifacts that skip the full policy audit: their declarations are rechecked against
/// their frontier imports before anything imports them.
pub(crate) fn kernel_replay_modules_with_zygote(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
) -> Result<()> {
    if mod_names.is_empty() {
        return Ok(());
    }
    let mut sorted: Vec<String> = mod_names.to_vec();
    sorted.sort();
    sorted.dedup();
    let snap = materialize_bound_audit_closure(cfg, &sorted, lean_path_env)?;
    let (snap_lp, _) = ensure_bound_audit_closure(&snap, "kernel_replay_before_replay")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
    let parent_snap_lp = snapshot_parent_search_path(&snap).unwrap_or(snap_lp);
    // Authority is recorded per slice as soon as that slice replayed (each row covers one module
    // against its own import environment), so an interrupted first replay resumes where it stopped.
    let mut record = snapshot_authority_recorder(store, cfg, &snap, lean_path_env, None)?;
    kernel_replay_modules_exec_pinned(
        &store.root,
        cfg,
        &sorted,
        &parent_snap_lp,
        &[],
        false,
        pinned_fd,
        Some(&mut |slice: &[String]| record(slice, &[])),
    )?;
    ensure_live_closure_matches_snapshot(&snap, "kernel_replay_complete")
}

pub(crate) fn build_auditor_bootstrap_env(
    cfg: &crate::module_builder::ProjectConfig,
) -> std::collections::HashMap<String, String> {
    let mut bootstrap_env = std::collections::HashMap::new();
    bootstrap_env.insert(
        "LEAN".to_string(),
        cfg.lean_bin.to_string_lossy().to_string(),
    );
    let tc_lp = cfg.toolchain_lib_lean.to_string_lossy().to_string();
    if !tc_lp.is_empty() {
        bootstrap_env.insert("LEAN_PATH".to_string(), tc_lp.clone());
    }
    let mut tc_ld_parts = Vec::new();
    if !tc_lp.is_empty() {
        tc_ld_parts.push(tc_lp);
    }
    let tc_lib = cfg.toolchain_lib.to_string_lossy().to_string();
    if !tc_lib.is_empty() && !tc_ld_parts.contains(&tc_lib) {
        tc_ld_parts.push(tc_lib);
    }
    if !tc_ld_parts.is_empty() {
        bootstrap_env.insert("LD_LIBRARY_PATH".to_string(), tc_ld_parts.join(":"));
    }
    bootstrap_env.insert(
        "PATH".into(),
        crate::module_builder::verifier_path(&cfg.lean_bin),
    );
    bootstrap_env.insert("ELAN_TOOLCHAIN".to_string(), cfg.toolchain.clone());
    bootstrap_env
}

/// Derive `LEAN_SYSROOT` strictly from the verified toolchain `lean_bin` binary path
/// (never from ambient `LEAN_SYSROOT`), verifying the resolved directory is absolute,
/// non-root, and contains `lib/lean`.
pub(crate) fn derive_lean_sysroot_from_bin(lean_bin: &Path) -> Option<PathBuf> {
    let canon_bin = lean_bin.canonicalize().ok()?;
    let sysroot = canon_bin.parent()?.parent()?.to_path_buf();
    if sysroot.is_dir()
        && sysroot.is_absolute()
        && sysroot != Path::new("/")
        && sysroot.join("lib").join("lean").is_dir()
    {
        Some(sysroot)
    } else {
        None
    }
}

/// The audited `.olean` reader process (the zygote binary with initializers disabled; sandboxed
/// for untrusted inputs), shared by module audits and declaration-identity readout.
pub(crate) fn kernel_reader_command(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
) -> Result<(Command, std::time::Duration)> {
    let bootstrap_env = build_auditor_bootstrap_env(cfg);
    let auditor_ld_library_path = bootstrap_env
        .get("LD_LIBRARY_PATH")
        .map(String::as_str)
        .unwrap_or("");
    let derived_sysroot = derive_lean_sysroot_from_bin(&cfg.lean_bin);
    let zygote_bin = ensure_zygote_binary_at(store_root, &cfg.lean_bin, &bootstrap_env)?;
    let canon_zygote = zygote_bin.canonicalize().unwrap_or(zygote_bin);

    let stack_kb = if is_untrusted {
        "262144".to_string()
    } else {
        std::env::var("LEAN_STACK_SIZE_KB").unwrap_or_else(|_| "262144".to_string())
    };
    let timeout_ms = audit_timeout_ms(is_untrusted);

    let cmd = if is_untrusted {
        let bwrap_path = crate::module_builder::probe_bwrap_sandbox(&cfg.root_pkg.pkg_root)
            .ok_or_else(|| {
            anyhow::anyhow!(
                "Untrusted kernel `.olean` audit requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
            )
        })?;
        let tc_prefix = cfg
            .toolchain_lib
            .parent()
            .filter(|p| p.is_dir() && p.is_absolute() && *p != Path::new("/"))
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "Invalid toolchain prefix `{}` for bubblewrap sandbox: fail-closed sandbox gate",
                    cfg.toolchain_lib.display()
                )
            })?;
        if extra_ro_binds.is_empty() {
            crate::module_builder::validate_untrusted_sandbox_search_paths(
                cfg,
                tc_prefix,
                lean_path_env,
                auditor_ld_library_path,
            )?;
        }
        let mut c = Command::new(bwrap_path);
        c.args([
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
            "--setenv",
            "PATH",
            "/usr/bin:/bin",
            "--setenv",
            "LEAN",
            &cfg.lean_bin.to_string_lossy(),
            "--setenv",
            "LEAN_PATH",
            lean_path_env,
            "--setenv",
            "LEAN_STACK_SIZE_KB",
            &stack_kb,
        ]);
        if !auditor_ld_library_path.is_empty() {
            c.args(["--setenv", "LD_LIBRARY_PATH", auditor_ld_library_path]);
        }
        if let Some(ref sysroot) = derived_sysroot {
            if tc_prefix.canonicalize().ok().as_deref() == Some(sysroot.as_path()) {
                c.args(["--setenv", "LEAN_SYSROOT", &tc_prefix.to_string_lossy()]);
            }
        }
        for (key, allow) in request_policy(&Default::default()) {
            c.args(["--setenv", &key, &allow]);
        }
        c.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
        for sys_p in [
            "/usr",
            "/bin",
            "/lib",
            "/lib64",
            "/etc/ld.so.cache",
            "/etc/localtime",
        ] {
            c.args(["--ro-bind-try", sys_p, sys_p]);
        }
        c.arg("--ro-bind").arg(tc_prefix).arg(tc_prefix);
        c.arg("--ro-bind")
            .arg(&cfg.root_pkg.pkg_root)
            .arg(&cfg.root_pkg.pkg_root);
        for dp in &cfg.dep_pkgs {
            if !dp.pkg_root.starts_with(&cfg.root_pkg.pkg_root) {
                c.arg("--ro-bind").arg(&dp.pkg_root).arg(&dp.pkg_root);
            }
        }
        for extra in extra_ro_binds {
            if extra.exists() {
                c.arg("--ro-bind").arg(extra).arg(extra);
            }
        }
        c.arg("--ro-bind").arg(&canon_zygote).arg(&canon_zygote);
        c.arg("--chdir").arg(&cfg.root_pkg.pkg_root);
        c.arg(&canon_zygote);
        crate::module_builder::scrub_untrusted_env(&mut c);
        c
    } else {
        let mut c = Command::new(&canon_zygote);
        c.current_dir(&cfg.root_pkg.pkg_root)
            .env("PATH", crate::module_builder::verifier_path(&cfg.lean_bin))
            .env("LEAN", &cfg.lean_bin)
            .env("LEAN_PATH", lean_path_env)
            .env("LD_LIBRARY_PATH", auditor_ld_library_path)
            .env("LEAN_STACK_SIZE_KB", &stack_kb);
        if let Some(ref sysroot) = derived_sysroot {
            c.env("LEAN_SYSROOT", sysroot);
        } else {
            c.env_remove("LEAN_SYSROOT");
        }
        c
    };
    Ok((cmd, std::time::Duration::from_millis(timeout_ms)))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn audit_compiled_module_batch_exec_pinned(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    allow_sorry_axiom: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
) -> Result<()> {
    audit_compiled_module_batch_exec_pinned_inner(
        store_root,
        cfg,
        mod_names,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
        allow_sorry_axiom,
        skip_child_replay,
        pinned_dir_raw_fd,
        per_worker_rlimit_mb,
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn audit_compiled_module_batch_exec_pinned_inner(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    allow_sorry_axiom: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
    ancestor_decorates: bool,
    policy_hook: Option<AuditPolicyHook<'_>>,
) -> Result<()> {
    if mod_names.is_empty() || mod_names.iter().any(|m| m.trim().is_empty()) {
        anyhow::bail!("In-kernel `.olean` audit received an empty module name: fail-closed");
    }
    let (mut cmd, timeout) =
        kernel_reader_command(store_root, cfg, lean_path_env, extra_ro_binds, is_untrusted)?;
    // The budget-derived hard cap reaches `--audit-modules` workers too, so
    // `--max-memory-mb` means the same thing on the audit path as on the replay path.
    // Untrusted audits keep the sandbox's own fixed RLIMIT_DATA instead.
    if !is_untrusted {
        if let Some(mb) = per_worker_rlimit_mb {
            ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
        }
    }
    if let (Some(hook), false) = (policy_hook, is_untrusted) {
        cmd.arg("--audit-modules");
        hook(&mut cmd, mod_names);
    } else {
        if allow_sorry_axiom && !is_untrusted {
            let mut allowed = crate::splitter::allowed_axioms();
            if !allowed.iter().any(|a| a == "sorryAx") {
                allowed.push("sorryAx".to_string());
            }
            cmd.env(crate::splitter::ALLOWED_AXIOMS_ENV, allowed.join(","));
        }
        cmd.arg("--audit-modules");
        if allow_sorry_axiom && !is_untrusted {
            cmd.arg("--allow-sorry");
        }
        for a in pinned_ffi_allow_args(cfg, mod_names) {
            cmd.arg(a);
        }
    }
    if skip_child_replay {
        cmd.arg("--skip-child-replay");
    }
    for m in mod_names {
        cmd.arg(m);
    }

    let applied_rlimit_mb = if is_untrusted {
        None
    } else {
        per_worker_rlimit_mb
    };
    let out = crate::module_builder::run_command_with_timeout_pinned_fd(
        &mut cmd,
        timeout,
        is_untrusted,
        pinned_dir_raw_fd,
    );
    let batch_status = out.as_ref().ok().map(|o| o.status);
    match classify_audit_attempt(out, mod_names, applied_rlimit_mb) {
        AuditAttempt::Pass => Ok(()),
        // Only a positively evidenced resource failure is retried on smaller batches: a worker
        // loads the UNION of its modules' import closures, so halves with smaller unions (and,
        // further down, single modules) can pass where the whole batch could not. Everything
        // else is the batch's verdict and is never retried: a structured rejection,
        // violations, an invalid OK reply or module list, failing diagnostics, a timeout, an
        // unexplained signal, a spawn or transport error. (Sibling roots that cannot be
        // imported together, such as two `main`s, are isolated by the worker itself before
        // any verdict: `auditModuleSlice` audits the halves in fresh child processes and
        // validates every child reply strictly.) When a batch's own death was an allocation
        // failure under the per-worker cap AND the halves still report a cap-shaped failure,
        // the outermost CAPPED level decorates it with that attribution and the knobs that
        // move it.
        AuditAttempt::Resource(_) if mod_names.len() > 1 => {
            let batch_capped = applied_rlimit_mb.is_some();
            let mid = mod_names.len() / 2;
            let halved = audit_compiled_module_batch_exec_pinned_inner(
                store_root,
                cfg,
                &mod_names[..mid],
                lean_path_env,
                extra_ro_binds,
                is_untrusted,
                allow_sorry_axiom,
                skip_child_replay,
                pinned_dir_raw_fd,
                per_worker_rlimit_mb,
                ancestor_decorates || batch_capped,
                policy_hook,
            )
            .and_then(|_| {
                audit_compiled_module_batch_exec_pinned_inner(
                    store_root,
                    cfg,
                    &mod_names[mid..],
                    lean_path_env,
                    extra_ro_binds,
                    is_untrusted,
                    allow_sorry_axiom,
                    skip_child_replay,
                    pinned_dir_raw_fd,
                    per_worker_rlimit_mb,
                    ancestor_decorates || batch_capped,
                    policy_hook,
                )
            });
            match halved {
                Ok(()) => {
                    // Both halves audited cleanly: the batch child's failure was
                    // recovered, so clear its recorded exit the way the scheduler and
                    // the kernel-replay recovery do, or a later real failure's receipt
                    // would show this recovered crash.
                    if let Some(st) = batch_status {
                        crate::shm_cache::forgive_child_exit_status(&st);
                    }
                    Ok(())
                }
                // The whole-batch attribution goes on exactly once, at the OUTERMOST
                // level whose own batch death was a definite cap hit: a capped level
                // under a capped ancestor leaves the decoration to that ancestor
                // (`ancestor_decorates`), and a capped level under only uncapped
                // ancestors decorates itself, so the advice survives an outer death
                // that was not cap-shaped. It goes on only when the surviving error
                // itself names the memory cap: a real soundness rejection that
                // bisection isolated keeps its own message outermost, so a `{}`
                // consumer sees the rejection, never memory advice. The wording avoids
                // the substrings `error_names_memory_cap` and
                // `error_names_definite_memory_cap` check, so the decoration alone can
                // never re-classify an error as a cap hit.
                Err(he)
                    if batch_capped
                        && !ancestor_decorates
                        && ReplayWorkerBudget::error_names_memory_cap(&he) =>
                {
                    Err(he.context(format!(
                        "whole-batch attribution: the {}-module batch first died under \
                         its per-worker memory limit of {} MiB; smaller slices were \
                         retried (shrink the per-worker closure union with \
                         `TURBO_LEAN_AUDIT_BATCH_SIZE`, or raise `--max-memory-mb` / \
                         TURBO_LEAN_MAX_MEMORY_MB, or lower the worker count)",
                        mod_names.len(),
                        applied_rlimit_mb.unwrap_or_default()
                    )))
                }
                Err(he) => Err(he),
            }
        }
        AuditAttempt::Resource(e) | AuditAttempt::Terminal(e) => Err(e),
    }
}

/// A typed batch-only incompatibility from a classic `--kernel-replay-closure` child
/// (`sliceIncompatibility` in `ZygoteWorker.lean`), reported **before any replay**. It is
/// accepted only when all of these hold:
/// - exit code 3;
/// - exactly one non-empty stdout line, the JSON object
///   `{"slice_incompatible":{"first","second","constant"}}`;
/// - two distinct members of `slice` named in it;
/// - no rejection marker on stderr.
///
/// Nothing was verified, so the members are replayed apart, each its own verdict. Never
/// inferred from generic stderr.
pub(super) fn replay_slice_incompatibility(out: &std::process::Output, slice: &[String]) -> Option<(String, String, String)> {
    if out.status.code() != Some(3) {
        return None;
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    if super::recovery::REJECTION_MARKERS.iter().any(|m| stderr.contains(m)) {
        return None;
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Reason { first: String, second: String, constant: String }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Reply { slice_incompatible: Reason }
    // Parsed from the raw bytes (never a lossy repair): exactly one non-blank line, typed with
    // no unknown field at either level and no duplicate field; invalid UTF-8 fails the parse.
    let mut lines = out.stdout.split(|&b| b == b'\n').map(<[u8]>::trim_ascii).filter(|l| !l.is_empty());
    let line = lines.next()?;
    // Serde accepts positional arrays for derived structs. Require objects at both levels,
    // then decode the original bytes with the typed schema to reject duplicate fields.
    use std::collections::BTreeMap;
    serde_json::from_slice::<BTreeMap<String, BTreeMap<String, String>>>(line).ok()?;
    let Reason { first, second, constant } = serde_json::from_slice::<Reply>(line).ok()?.slice_incompatible;
    if lines.next().is_some() {
        return None;
    }
    (first != second && slice.contains(&first) && slice.contains(&second) && !constant.is_empty())
        .then_some((first, second, constant))
}

/// One `--audit-modules` child attempt, classified from its raw output before any formatting.
pub(super) enum AuditAttempt {
    Pass,
    /// A positively evidenced resource failure: no structured reply, and an allocation failure
    /// without any rejection (`recovery::classify` = `Resource`). The only retryable failure.
    Resource(anyhow::Error),
    /// The batch's verdict, never retried: a structured rejection, violations, an invalid OK
    /// reply or module list, failing diagnostics, a timeout, an unexplained signal, a spawn or
    /// transport error.
    Terminal(anyhow::Error),
}

/// Whether a failed audit child (its reply did not pass) failed for resources, the only failure
/// any audit path may retry: blank stdout (no structured verdict of any shape) and a
/// `recovery::classify` of `Resource` on its own end and report (no owned cancellation, no
/// attempt-private OOM evidence; rejection markers win over allocation markers). One rule for the
/// zygote audit executor and the native scheduler's audit chunks (`module_builder::host_effects`).
pub(crate) fn audit_child_failure_is_resource(o: &std::process::Output) -> bool {
    o.stdout.iter().all(u8::is_ascii_whitespace)
        && super::recovery::classify(
            super::recovery::ChildEnd::of(&o.status),
            false,
            super::recovery::OomEvidence::for_attempt(None),
            true,
            &String::from_utf8_lossy(&o.stderr),
        ) == Some(super::recovery::FailureClass::Resource)
}

/// Classify one audit child.
///
/// - A spawn, transport or timeout error is terminal.
/// - A reply carrying a structured JSON verdict is never a resource failure, whatever stderr
///   says: it passes only by `parse_audit_modules_reply`'s strict rules, otherwise it is
///   terminal.
/// - Only blank stdout permits resource recovery: the child's end is then classified by
///   [`audit_child_failure_is_resource`]. Only `Resource` is retryable.
///
/// The error text keeps the memory-cap note (attribution only; it never drives classification).
pub(super) fn classify_audit_attempt(
    out: Result<std::process::Output>,
    mod_names: &[String],
    applied_rlimit_mb: Option<u64>,
) -> AuditAttempt {
    let o = match out {
        Ok(o) => o,
        Err(e) => return AuditAttempt::Terminal(e),
    };
    let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
    match parse_audit_modules_reply(&o, mod_names) {
        Ok(_) => AuditAttempt::Pass,
        Err(e) => {
            let resource = audit_child_failure_is_resource(&o);
            let e = super::append_memory_kill_note(e, &o.status, &stderr, applied_rlimit_mb);
            if resource {
                AuditAttempt::Resource(e)
            } else {
                AuditAttempt::Terminal(e)
            }
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct OleanPublicDeclSig {
    pub name: String,
    pub kind: String,
    pub type_hash: String,
    #[serde(default)]
    pub body_hash: String,
    pub reducibility: String,
    pub inline: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct OleanPublicSignatureReply {
    pub ok: bool,
    pub module: String,
    pub is_module: bool,
    #[serde(default)]
    pub has_opaque_ext: bool,
    pub public_sig_digest: String,
    #[serde(default)]
    pub exported_imports: Vec<String>,
    #[serde(default)]
    pub simp_entries: Vec<String>,
    #[serde(default)]
    pub csimp_entries: Vec<String>,
    #[serde(default)]
    pub instance_entries: Vec<String>,
    #[serde(default)]
    pub decls: Vec<OleanPublicDeclSig>,
}

pub(crate) fn read_module_public_signature_with_zygote(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
) -> Result<OleanPublicSignatureReply> {
    let trimmed = mod_name.trim();
    anyhow::ensure!(
        !trimmed.is_empty(),
        "Cannot read `.olean` public signature for empty module name"
    );
    let (mut cmd, timeout) =
        kernel_reader_command(store_root, cfg, lean_path_env, extra_ro_binds, is_untrusted)?;
    cmd.arg("--public-sig").arg(trimmed);
    let out = crate::module_builder::run_command_with_timeout(&mut cmd, timeout, is_untrusted)
        .with_context(|| format!("Failed to run `--public-sig` reader for `{trimmed}`"))?;
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let json_line = stdout_str
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}'))
        .unwrap_or("");
    let parsed: OleanPublicSignatureReply =
        serde_json::from_str(json_line).with_context(|| {
            format!(
                "`--public-sig` reader failed closed for `{trimmed}` (exit={}):\nstdout: {}\nstderr: {}",
                out.status,
                stdout_str.trim(),
                stderr_str.trim()
            )
        })?;
    anyhow::ensure!(
        out.status.success() && parsed.ok && parsed.public_sig_digest.len() == 64,
        "`--public-sig` reader rejected `{trimmed}` (exit={}):\nstdout: {}\nstderr: {}",
        out.status,
        stdout_str.trim(),
        stderr_str.trim()
    );
    Ok(parsed)
}

/// Strictly parse a [`crate::kernel::CompiledModuleCsimpObservation`] from a `--public-sig` reply,
/// failing closed on any malformed `csimp_entries` token.
#[allow(dead_code)]
pub(crate) fn parse_csimp_observation_from_public_sig(
    reply: &OleanPublicSignatureReply,
) -> Result<crate::kernel::CompiledModuleCsimpObservation> {
    let mut entries = crate::kernel::parse_public_signature_csimp_entries(&reply.csimp_entries)?;
    entries.sort();
    entries.dedup();
    Ok(crate::kernel::CompiledModuleCsimpObservation {
        imports: reply.exported_imports.clone(),
        entries,
    })
}

/// Read and strictly parse a compiled module's `@[csimp]` / `local csimp` observation from its
/// `.olean` public signature (`--public-sig`), returning both the parsed observation and the raw
/// validated `csimp_entries` tokens.
#[allow(dead_code)]
pub(crate) fn read_compiled_module_csimp_observation(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
) -> Result<(crate::kernel::CompiledModuleCsimpObservation, Vec<String>)> {
    let reply = read_module_public_signature_with_zygote(
        store_root,
        cfg,
        mod_name,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
    )?;
    let obs = parse_csimp_observation_from_public_sig(&reply)?;
    Ok((obs, reply.csimp_entries))
}

/// Canonical CAS action key for a module's compiled `csimp` observation metadata, keyed strictly
/// by its `.olean` artifact-set BLAKE3 digest.
pub(crate) fn csimp_observation_cache_action_key(olean_digest: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-csimp-obs-v1\n");
    h.update(&(olean_digest.len() as u64).to_le_bytes());
    h.update(olean_digest.as_bytes());
    format!("csimp_obs:{}", h.finalize().to_hex())
}

/// Read and strictly validate a cached `thm:csimp_posture` metadata blob from a CAS `BlobEntry`
/// list. Returns `Ok(None)` when no `thm:csimp_posture` blob is present, `Ok(Some(obs))` when
/// valid, and `Err(...)` fail-closed if the blob is missing/corrupt/hash-mismatched or fails
/// `parse_compiled_csimp_observation_json`.
pub(crate) fn read_cached_csimp_posture_blob(
    store: &TurboStore,
    outputs: &[crate::db::BlobEntry],
) -> Result<Option<crate::kernel::CompiledModuleCsimpObservation>> {
    let mut found: Option<crate::kernel::CompiledModuleCsimpObservation> = None;
    for entry in outputs.iter().filter(|e| e.rel_path == "thm:csimp_posture") {
        let bytes = store.read_blob_verified(&entry.blob_hash).with_context(|| {
            format!(
                "[TurboLean.KernelGate] missing or unreadable cached `thm:csimp_posture` blob `{}` (fail-closed)",
                entry.blob_hash
            )
        })?;
        anyhow::ensure!(
            bytes.len() as u64 == entry.size_bytes
                && blake3::hash(&bytes).to_hex().as_str() == entry.blob_hash,
            "[TurboLean.KernelGate] tampered `thm:csimp_posture` blob `{}` (size/hash mismatch, fail-closed)",
            entry.blob_hash
        );
        let obs = crate::kernel::parse_compiled_csimp_observation_json(&bytes)?;
        found = Some(obs);
    }
    Ok(found)
}

/// Persist a validated compiled `csimp` observation into CAS keyed by `olean_digest`.
pub(crate) fn store_compiled_module_csimp_observation(
    store: &mut TurboStore,
    toolchain: &str,
    olean_digest: &str,
    imports: &[String],
    raw_csimp_entries: &[String],
    trust_domain: &str,
) -> Result<crate::kernel::CompiledModuleCsimpObservation> {
    let bytes = crate::kernel::serialize_compiled_csimp_observation_json(imports, raw_csimp_entries)?;
    let obs = crate::kernel::parse_compiled_csimp_observation_json(&bytes)?;
    let action_key = csimp_observation_cache_action_key(olean_digest);
    let blob_hash = blake3::hash(&bytes).to_hex().to_string();
    let sz = bytes.len() as u64;
    let items = vec![(
        blob_hash,
        bytes,
        "csimp_posture".to_string(),
        "thm:csimp_posture".to_string(),
        sz,
    )];
    if let crate::db::SingleflightOutcome::Leader(mut lease) =
        store.acquire_singleflight(&action_key, toolchain, "csimp_obs", trust_domain)?
    {
        let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
        let ingest = (trust_domain == "trusted")
            .then(|| store.native_ingest_guard())
            .transpose()?;
        let entries = store.stage_blob_batch(&items, trust_domain, 0, ingest.as_ref().map(|g| (g, &mut lease)))?;
        if let Err(e) = store.publish_action(&lease, &entries, 0, 0, 0, trust_domain) {
            store.remove_singleflight_done(&lease.action_key);
            drop(lease);
            return Err(e);
        }
    }
    Ok(obs)
}

/// Load a module's compiled `csimp` observation from CAS by `olean_digest` (failing closed on
/// tampered/malformed metadata!), or read it live via `--public-sig` and cache it when absent.
#[allow(dead_code)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn load_or_read_compiled_module_csimp_observation(
    store: &mut TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    olean_digest: &str,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    trust_domain: &str,
    is_untrusted: bool,
) -> Result<crate::kernel::CompiledModuleCsimpObservation> {
    let action_key = csimp_observation_cache_action_key(olean_digest);
    if let Some(outputs) = store.get_cached_action(&action_key, trust_domain)? {
        let Some(obs) = read_cached_csimp_posture_blob(store, &outputs)? else {
            anyhow::bail!(
                "[TurboLean.KernelGate] cached csimp observation for `{mod_name}` missing `thm:csimp_posture` blob (fail-closed)"
            );
        };
        return Ok(obs);
    }
    let (obs, raw_entries) = read_compiled_module_csimp_observation(
        &store.root,
        cfg,
        mod_name,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
    )?;
    let _ = store_compiled_module_csimp_observation(
        store,
        &cfg.toolchain,
        olean_digest,
        &obs.imports,
        &raw_entries,
        trust_domain,
    );
    Ok(obs)
}

fn merge_dump_module_csimp_replies(
    mut left: DumpModuleCsimpReply,
    right: DumpModuleCsimpReply,
) -> DumpModuleCsimpReply {
    left.ok = left.ok && right.ok;
    left.modules.extend(right.modules);
    left.modules.sort();
    left.modules.dedup();
    left.non_sysroot_modules.extend(right.non_sysroot_modules);
    left.non_sysroot_modules.sort();
    left.non_sysroot_modules.dedup();
    for (m, mut entries) in right.module_csimp {
        let slot = left.module_csimp.entry(m).or_default();
        slot.append(&mut entries);
        slot.sort();
        slot.dedup();
    }
    for (m, mut imps) in right.module_imports {
        let slot = left.module_imports.entry(m).or_default();
        slot.append(&mut imps);
        slot.sort();
        slot.dedup();
    }
    left
}

/// Read exact per-module scoped `@[csimp]` / `@[scoped csimp]` entries and non-sysroot import
/// graph across `mod_names` (and all their transitive non-sysroot imports, including external
/// `.lake/packages/*` modules) in ONE `--dump-module-csimp` subprocess, bisecting automatically if
/// sibling root modules collide on a shared declaration (e.g. multiple `lean_exe` `main` roots).
/// Works for both `module` and non-`module` Lean 4 files.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dump_module_csimp_with_zygote(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    pinned_dir_raw_fd: Option<i32>,
) -> Result<DumpModuleCsimpReply> {
    if mod_names.is_empty() {
        return Ok(DumpModuleCsimpReply {
            ok: true,
            ..Default::default()
        });
    }
    let (mut cmd, timeout) =
        kernel_reader_command(store_root, cfg, lean_path_env, extra_ro_binds, is_untrusted)?;
    cmd.arg("--dump-module-csimp");
    for m in mod_names {
        let trimmed = m.trim();
        anyhow::ensure!(
            !trimmed.is_empty(),
            "`--dump-module-csimp` received an empty module name: fail-closed"
        );
        cmd.arg(trimmed);
    }
    let out = crate::module_builder::run_command_with_timeout_pinned_fd(
        &mut cmd,
        timeout,
        is_untrusted,
        pinned_dir_raw_fd,
    )
    .with_context(|| format!("Failed to run `--dump-module-csimp` for {:?}", mod_names))?;
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let json_line = stdout_str
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}'))
        .unwrap_or("");
    let parsed: DumpModuleCsimpReply = serde_json::from_str(json_line).with_context(|| {
        format!(
            "`--dump-module-csimp` failed closed (exit={}, modules={:?}):\nstdout: {}\nstderr: {}",
            out.status,
            mod_names,
            stdout_str.trim(),
            stderr_str.trim()
        )
    })?;
    if !(out.status.success() && parsed.ok) {
        let err_detail = parsed.error.as_deref().unwrap_or(stderr_str.trim());
        if mod_names.len() > 1 && err_detail.contains("environment already contains") {
            let mid = mod_names.len() / 2;
            let left = dump_module_csimp_with_zygote(
                store_root,
                cfg,
                &mod_names[..mid],
                lean_path_env,
                extra_ro_binds,
                is_untrusted,
                pinned_dir_raw_fd,
            )?;
            let right = dump_module_csimp_with_zygote(
                store_root,
                cfg,
                &mod_names[mid..],
                lean_path_env,
                extra_ro_binds,
                is_untrusted,
                pinned_dir_raw_fd,
            )?;
            return Ok(merge_dump_module_csimp_replies(left, right));
        }
        anyhow::bail!(
            "`--dump-module-csimp` rejected {:?} (exit={}): {}",
            mod_names,
            out.status,
            err_detail
        );
    }
    Ok(parsed)
}

/// Convert a [`DumpModuleCsimpReply`] into validated per-module
/// `(CompiledModuleCsimpObservation, raw_tokens)` entries (failing closed on malformed entries).
pub(crate) fn parse_dump_module_csimp_reply(
    reply: &DumpModuleCsimpReply,
) -> Result<
    std::collections::BTreeMap<
        String,
        (crate::kernel::CompiledModuleCsimpObservation, Vec<String>),
    >,
> {
    let mut all_mods: std::collections::BTreeSet<String> =
        reply.non_sysroot_modules.iter().cloned().collect();
    for m in reply.module_csimp.keys() {
        all_mods.insert(m.clone());
    }
    for m in reply.module_imports.keys() {
        all_mods.insert(m.clone());
    }
    let mut out = std::collections::BTreeMap::new();
    for m in all_mods {
        let mut raw = reply.module_csimp.get(&m).cloned().unwrap_or_default();
        raw.sort();
        raw.dedup();
        let mut entries = crate::kernel::parse_public_signature_csimp_entries(&raw)?;
        entries.sort();
        entries.dedup();
        let mut imports = reply.module_imports.get(&m).cloned().unwrap_or_default();
        imports.sort();
        imports.dedup();
        out.insert(
            m,
            (
                crate::kernel::CompiledModuleCsimpObservation { imports, entries },
                raw,
            ),
        );
    }
    Ok(out)
}

/// Return `true` when `canon_dir` lies inside a Git repository that tracks ANY file under `.lake`
/// or a package's configured `build_dir` (e.g. an attacker PR running `git add -f .lake/build` to
/// smuggle forged `.olean` / `.trace` artifacts). Fails closed (`true`) if `canon_dir` is inside a
/// Git repository and `git ls-files` cannot be executed cleanly.
fn repo_tracks_lake_build_artifacts(
    cfg: &crate::module_builder::ProjectConfig,
    canon_dir: &Path,
) -> bool {
    let mut cur = Some(canon_dir);
    let mut in_git_repo = false;
    while let Some(dir) = cur {
        if dir.join(".git").exists() {
            in_git_repo = true;
            break;
        }
        cur = dir.parent();
    }
    if !in_git_repo {
        return false;
    }
    let mut pathspecs: Vec<PathBuf> = vec![PathBuf::from(".lake")];
    if !cfg.root_pkg.build_dir.as_os_str().is_empty()
        && !pathspecs.contains(&cfg.root_pkg.build_dir)
    {
        pathspecs.push(cfg.root_pkg.build_dir.clone());
    }
    for dp in &cfg.dep_pkgs {
        if let Ok(rel_pkg) = dp.pkg_root.strip_prefix(canon_dir) {
            if !rel_pkg.as_os_str().is_empty() {
                let dp_lake = rel_pkg.join(".lake");
                if !pathspecs.contains(&dp_lake) {
                    pathspecs.push(dp_lake);
                }
                if !dp.build_dir.as_os_str().is_empty() {
                    let dp_build = rel_pkg.join(&dp.build_dir);
                    if !pathspecs.contains(&dp_build) {
                        pathspecs.push(dp_build);
                    }
                }
            }
        }
    }
    let Ok(mut cmd) = crate::trusted_tools::git(canon_dir) else {
        return true;
    };
    cmd.arg("-C").arg(canon_dir).args(["ls-files", "-z", "--"]);
    for ps in &pathspecs {
        cmd.arg(ps);
    }
    match cmd.output() {
        Ok(out) if out.status.success() => !out.stdout.is_empty(),
        _ => true,
    }
}

#[test]
fn tracked_files_in_dot_build_dirs() -> Result<()> {
    check_tracked_build_dirs(".", "././")
}

#[test]
fn tracked_files_in_empty_build_dirs() -> Result<()> {
    check_tracked_build_dirs("", "")
}

#[cfg(test)]
fn check_tracked_build_dirs(root_dir: &str, dep_dir: &str) -> Result<()> {
    use crate::module_builder::{resolve_package_config, ProjectConfig};

    let dir = std::env::temp_dir().join(format!("tracked-build-{}", next_tmp_id()));
    let dep = dir.join("vendor/dep");
    fs::create_dir_all(&dep)?;
    let git = |args: &[&str]| -> Result<()> {
        let mut cmd = crate::trusted_tools::git(&dir)?;
        anyhow::ensure!(cmd.arg("-C").arg(&dir).args(args).output()?.status.success());
        Ok(())
    };
    git(&["init", "-q"])?;
    fs::write(dir.join("lakefile.toml"), format!("name = \"app\"\nbuildDir = \"{root_dir}\"\n"))?;
    fs::write(dep.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage dep where\n  buildDir := \"{dep_dir}\"\n"))?;
    let mut cfg = ProjectConfig {
        root_pkg: resolve_package_config(&dir, true)?,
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
    assert_eq!(cfg.root_pkg.build_dir.as_os_str(), ".");
    assert_eq!(cfg.dep_pkgs[0].build_dir.as_os_str(), ".");
    assert!(!repo_tracks_lake_build_artifacts(&cfg, &dir));
    fs::write(dir.join("README.md"), "root")?;
    git(&["add", "README.md"])?;
    assert!(repo_tracks_lake_build_artifacts(&cfg, &dir));
    cfg.root_pkg.build_dir = ".lake/build".into();
    assert!(!repo_tracks_lake_build_artifacts(&cfg, &dir));
    fs::write(dep.join("README.md"), "dependency")?;
    git(&["add", "vendor/dep/README.md"])?;
    assert!(repo_tracks_lake_build_artifacts(&cfg, &dir));
    fs::remove_dir_all(dir)?;
    Ok(())
}

/// Return `true` only if `olean_path`'s sibling `.trace` file is a real (non-synthetic) Lake trace
/// containing an `"inputs"` field. Path-independent synthetic traces (`"synthetic": true` or
/// missing `"inputs"`) are rejected for posture freshness unless both `.turbo_verified_sources.json`
/// and `TurboStore` independently vouch for the artifact.
fn trace_is_non_synthetic_with_inputs(olean_path: &Path) -> bool {
    let Ok(bytes) = std::fs::read(olean_path.with_extension("trace")) else {
        return false;
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return false;
    };
    if val.get("synthetic").and_then(|v| v.as_bool()) == Some(true) {
        return false;
    }
    crate::module_builder::lake_trace_inputs(&val).is_some()
}

/// Determine which DAG modules (in topological wave order) are missing, stale relative to their
/// current `.lean` source / Lake inputs / upstream imports, tainted by disallowed elab host
/// effects, backed only by a synthetic `.trace`, or living in a repo with git-tracked `.lake`/build
/// artifacts — so `compute_project_transitive_csimp_posture_digest` never attests stale, partial,
/// or forged `.olean`s on disk.
fn find_stale_or_missing_posture_modules(
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    canon_dir: &Path,
    store: &TurboStore,
    lean_path_env: &str,
) -> Vec<String> {
    // Defense in depth: never trust on-disk `.olean`/`.trace` files when Git tracks any file under
    // `.lake` or `build_dir` (`git add -f .lake/build` smuggling vector).
    if repo_tracks_lake_build_artifacts(cfg, canon_dir) {
        return dag.topological_order.clone();
    }

    let mut manifest_and_store_fresh: std::collections::HashSet<String> =
        std::collections::HashSet::new();
    let mut manifest_mismatched: std::collections::HashSet<String> =
        std::collections::HashSet::new();
    if !crate::lake_build::lake_inputs_changed_since_manifest(canon_dir) {
        if let Some(manifest) = crate::lake_build::load_verified_project_manifest(canon_dir) {
            let mut closure_cache = crate::module_builder::LakeClosureCache::for_project(cfg);
            let mut replay_batch =
                crate::module_builder::ReplayLookupBatchCache::new(store, cfg, lean_path_env);
            for mod_name in &dag.topological_order {
                let Some(node) = dag.nodes.get(mod_name) else {
                    continue;
                };
                if !node.is_root_pkg {
                    continue;
                }
                let upstream_bad = node
                    .direct_dag_deps
                    .iter()
                    .any(|imp| !manifest_and_store_fresh.contains(imp));
                let rel_src = node
                    .src_path
                    .strip_prefix(canon_dir)
                    .ok()
                    .map(|p| p.to_string_lossy().replace('\\', "/"));
                let Some(rel_src) = rel_src else {
                    continue;
                };
                let Some(entry) = manifest.modules.get(&rel_src) else {
                    continue;
                };
                let entry_fresh = !upstream_bad
                    && entry.kernel_audited
                    && entry.src_blake3 == node.src_blake3
                    && entry.lake_inputs_digest == manifest.lake_inputs_digest
                    && node.olean_path.is_file()
                    && crate::module_builder::compute_olean_artifact_set_digest_with_policy(
                        &node.olean_path,
                        true,
                    )
                    .ok()
                    .as_deref()
                        == Some(entry.olean_artifact_digest.as_str())
                    && std::fs::read_to_string(&node.src_path)
                        .ok()
                        .is_some_and(|src_raw| {
                            if blake3::hash(src_raw.as_bytes()).to_hex().as_str()
                                != node.src_blake3
                                || crate::module_builder::node_source_has_disallowed_elab_host_effects(
                                    cfg, node, &src_raw,
                                )
                            {
                                return false;
                            }
                            let hdr = crate::module_builder::parse_header_info(&src_raw);
                            hdr.header_error.is_none()
                                && crate::module_builder::verified_entry_imports_current_for_header(
                                    entry,
                                    &hdr,
                                    |imp, pin_spec| {
                                        crate::module_builder::import_pin_current_with_policy(
                                            cfg,
                                            &manifest.dep_import_memo,
                                            &mut closure_cache,
                                            imp,
                                            pin_spec,
                                            true,
                                        )
                                    },
                                )
                        });
                if entry_fresh {
                    // Require independent HMAC-verified `TurboStore` audit authority alongside
                    // `.turbo_verified_sources.json` so forged checkout manifests cannot bypass
                    // posture recompilation.
                    let in_store = replay_batch.is_audited_in_store(
                        store,
                        cfg,
                        lean_path_env,
                        mod_name,
                        &node.olean_path,
                    );
                    if in_store {
                        manifest_and_store_fresh.insert(mod_name.clone());
                    }
                } else {
                    manifest_mismatched.insert(mod_name.clone());
                }
            }
        }
    }
    if manifest_and_store_fresh.len() == dag.nodes.len() {
        return Vec::new();
    }

    let empty_proof_only: std::collections::HashSet<(String, String)> =
        std::collections::HashSet::new();
    let trace_dirty_set: std::collections::HashSet<String> =
        match crate::module_builder::find_dirty_modules_in_otherwise_fresh_dag_with_diag(
            cfg,
            dag,
            usize::MAX,
            &empty_proof_only,
        ) {
            Ok(d) => d.into_iter().collect(),
            Err(_) => dag
                .topological_order
                .iter()
                .filter(|m| !manifest_and_store_fresh.contains(*m))
                .cloned()
                .collect(),
        };

    // Cascade dirtiness strictly in topological order so no module with a dirty/missing ancestor
    // or a synthetic (inputs-less) `.trace` is ever accepted as posture-fresh.
    let mut dirty_set: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut dirty_ordered: Vec<String> = Vec::new();
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        let upstream_dirty = node
            .direct_dag_deps
            .iter()
            .any(|imp| dirty_set.contains(imp));
        let trace_fresh = !trace_dirty_set.contains(mod_name)
            && trace_is_non_synthetic_with_inputs(&node.olean_path);
        let self_dirty = !node.olean_path.is_file()
            || manifest_mismatched.contains(mod_name)
            || (!manifest_and_store_fresh.contains(mod_name) && !trace_fresh);
        if upstream_dirty || self_dirty {
            dirty_set.insert(mod_name.clone());
            dirty_ordered.push(mod_name.clone());
        }
    }
    dirty_ordered
}

/// Normalize `observations` to the closed non-sysroot import graph and compute the canonical
/// workspace-level `transitive_csimp_posture_digest`.
fn finalize_workspace_csimp_posture_digest(
    root_mods: &[String],
    observations: &std::collections::BTreeMap<
        String,
        crate::kernel::CompiledModuleCsimpObservation,
    >,
) -> Result<Option<String>> {
    if observations.is_empty() {
        return Ok(None);
    }
    let known_mods: std::collections::HashSet<&str> =
        observations.keys().map(String::as_str).collect();
    let closed_obs: std::collections::BTreeMap<
        String,
        crate::kernel::CompiledModuleCsimpObservation,
    > = observations
        .iter()
        .map(|(m, obs)| {
            let imps = obs
                .imports
                .iter()
                .filter(|i| known_mods.contains(i.as_str()))
                .cloned()
                .collect();
            (
                m.clone(),
                crate::kernel::CompiledModuleCsimpObservation {
                    imports: imps,
                    entries: obs.entries.clone(),
                },
            )
        })
        .collect();
    let present_roots: Vec<String> = root_mods
        .iter()
        .filter(|r| closed_obs.contains_key(r.as_str()))
        .cloned()
        .collect();
    if present_roots.is_empty() {
        return Ok(None);
    }
    Ok(Some(
        crate::kernel::compute_workspace_transitive_csimp_posture_digest(
            &present_roots,
            &closed_obs,
        )?,
    ))
}

/// Compute the canonical workspace-level `transitive_csimp_posture_digest` directly from a
/// project's verified compiled `.olean` closure (covering root, dependency, and external
/// `.lake/packages/*` modules) on an immutable bound closure snapshot, without requiring any
/// caller env var.
///
/// Guarantees:
/// - In untrusted mode (`is_untrusted == true`), NEVER trusts on-disk worktree `.olean`/`.trace`
///   files: unconditionally builds/restores via `build_project_modules_native` inside `bwrap` with
///   full `KernelGate` `--audit-modules` and returns the verified build report's posture digest.
/// - In trusted mode (`is_untrusted == false`), refuses stale, partial, synthetic-`.trace`, or
///   git-tracked `.lake/build` `.olean`s: any unverified/stale/missing project module (and its
///   descendants) is freshly compiled into a private ephemeral overlay without mutating `.lake/build`.
/// - Always includes reachable external `.lake/packages/*` `.olean`s even when `proj/.lake/build`
///   is absent.
/// - Never writes unverified/overlay observations into `"trusted"` CAS (`csimp_obs:*` is written
///   to `"trusted"` ONLY when `!is_untrusted` and `ReplayLookupBatchCache` confirms the on-disk
///   `.olean` is kernel-audited/replayed in `TurboStore`).
pub(crate) fn compute_project_transitive_csimp_posture_digest(
    store: &mut TurboStore,
    canon_dir: &Path,
    is_untrusted: bool,
) -> Result<Option<String>> {
    if !canon_dir.join("lakefile.lean").is_file() && !canon_dir.join("lakefile.toml").is_file() {
        return Ok(None);
    }
    let cfg = crate::module_builder::resolve_project_config_with_trust(canon_dir, is_untrusted)?;
    if !cfg.lean_bin.is_file() {
        return Ok(None);
    }
    let dag = crate::module_builder::build_module_dag_with_trust(&cfg, &[], is_untrusted)?;
    let mut ext_oleans: std::collections::BTreeMap<String, PathBuf> =
        std::collections::BTreeMap::new();
    for node in dag.nodes.values() {
        for (ext_mod, ext_path) in &node.external_olean_deps {
            if ext_path.is_file() {
                ext_oleans
                    .entry(ext_mod.clone())
                    .or_insert_with(|| ext_path.clone());
            }
        }
    }
    if dag.nodes.is_empty() && ext_oleans.is_empty() {
        return Ok(None);
    }
    // Layer 1 (untrusted fail-closed): NEVER trust on-disk worktree `.olean`/`.trace` files in
    // `--mode untrusted` (matching `ci-verify`). Always resolve through `build_project_modules_native`
    // (`bwrap` + `KernelGate` `--audit-modules` + `"untrusted:ci"` CAS).
    if is_untrusted {
        let build_rep = crate::module_builder::build_project_modules_native(
            store,
            canon_dir,
            &[],
            "untrusted:ci",
            1,
            true,
            true,
            None,
        )
        .context("Untrusted transitive csimp posture build failed")?;
        return Ok(build_rep.transitive_csimp_posture_digest);
    }

    let mut all_roots: Vec<String> = dag
        .nodes
        .keys()
        .chain(ext_oleans.keys())
        .cloned()
        .collect();
    all_roots.sort();
    all_roots.dedup();

    let (lean_path_env, _) = crate::module_builder::try_build_lean_search_path(&cfg, false)?;
    let dirty_mods =
        find_stale_or_missing_posture_modules(&cfg, &dag, canon_dir, store, &lean_path_env);

    // When any project module is missing, stale, synthetic-traced, or in a repo with git-tracked
    // `.lake/build` artifacts, compile stale/missing modules into a private temporary overlay
    // (leaving `canon_dir/.lake` untouched) and dump the fresh closure without writing unaudited
    // overlay observations into `"trusted"` CAS.
    if !dirty_mods.is_empty() {
        let scratch_base = crate::check::verified_private_temp_scratch_base()?;
        let ov_guard =
            crate::check::PrivateScratchDir::create(&scratch_base, "turbo_csimp_posture_ov")?;
        let ov_lib = crate::module_builder::compile_posture_overlay(
            &cfg,
            &dag,
            &dirty_mods,
            &ov_guard.path,
        )?;
        let (base_lp, _) = crate::module_builder::try_build_lean_search_path(&cfg, true)?;
        let overlay_lp = format!("{}:{}", ov_lib.display(), base_lp);
        let snap = materialize_bound_audit_closure(&cfg, &all_roots, &overlay_lp)?;
        let (snap_lp, _) = ensure_bound_audit_closure(&snap, "csimp_posture_overlay_dump")?;
        let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
        let reply = dump_module_csimp_with_zygote(
            &store.root,
            &cfg,
            &all_roots,
            &snap_lp,
            &[],
            false,
            pinned_fd,
        )?;
        let _ = ensure_bound_audit_closure(&snap, "csimp_posture_overlay_dump_after")?;
        let parsed = parse_dump_module_csimp_reply(&reply)?;
        let observations: std::collections::BTreeMap<
            String,
            crate::kernel::CompiledModuleCsimpObservation,
        > = parsed
            .into_iter()
            .map(|(m, (obs, _))| (m, obs))
            .collect();
        return finalize_workspace_csimp_posture_digest(&all_roots, &observations);
    }

    // All DAG modules are fresh on disk (trusted mode). Verify which on-disk modules are
    // kernel-audited/replayed in `TurboStore` and pin their exact verified artifact digest so
    // `"trusted"` `csimp_obs:*` CAS writes are TOCTOU-free.
    let mut verified_in_store: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    {
        let mut replay_batch =
            crate::module_builder::ReplayLookupBatchCache::new(store, &cfg, &lean_path_env);
        let mut cached_obs: std::collections::BTreeMap<
            String,
            crate::kernel::CompiledModuleCsimpObservation,
        > = std::collections::BTreeMap::new();
        let mut all_cached_verified = !all_roots.is_empty();
        for (mod_name, node) in &dag.nodes {
            let is_ver = if node.is_root_pkg {
                replay_batch.is_audited_in_store(
                    store,
                    &cfg,
                    &lean_path_env,
                    mod_name,
                    &node.olean_path,
                )
            } else {
                replay_batch.is_replayed_in_store(store, &cfg, &lean_path_env, mod_name, &node.olean_path)
            };
            if is_ver {
                if let Ok(td) =
                    crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                        &node.olean_path,
                        true,
                    )
                {
                    let still_ver = if node.is_root_pkg {
                        replay_batch.is_audited_in_store(
                            store,
                            &cfg,
                            &lean_path_env,
                            mod_name,
                            &node.olean_path,
                        )
                    } else {
                        replay_batch.is_replayed_in_store(
                            store,
                            &cfg,
                            &lean_path_env,
                            mod_name,
                            &node.olean_path,
                        )
                    };
                    if still_ver {
                        verified_in_store.insert(mod_name.clone(), td.full.clone());
                        let ck = csimp_observation_cache_action_key(&td.full);
                        if let Ok(Some(outs)) = store.get_cached_action(&ck, "trusted") {
                            if let Ok(Some(obs)) = read_cached_csimp_posture_blob(store, &outs) {
                                cached_obs.insert(mod_name.clone(), obs);
                                continue;
                            }
                        }
                    }
                }
            }
            all_cached_verified = false;
        }
        for (ext_mod, ext_path) in &ext_oleans {
            let is_ver = replay_batch.is_replayed_in_store(store, &cfg, &lean_path_env, ext_mod, ext_path);
            if is_ver {
                if let Ok(td) =
                    crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                        ext_path, true,
                    )
                {
                    if replay_batch.is_replayed_in_store(store, &cfg, &lean_path_env, ext_mod, ext_path) {
                        verified_in_store.insert(ext_mod.clone(), td.full.clone());
                        let ck = csimp_observation_cache_action_key(&td.full);
                        if let Ok(Some(outs)) = store.get_cached_action(&ck, "trusted") {
                            if let Ok(Some(obs)) = read_cached_csimp_posture_blob(store, &outs) {
                                cached_obs.insert(ext_mod.clone(), obs);
                                continue;
                            }
                        }
                    }
                }
            }
            all_cached_verified = false;
        }
        if all_cached_verified {
            let closure_complete = cached_obs.values().all(|obs| {
                obs.imports.iter().all(|imp| {
                    cached_obs.contains_key(imp)
                        || crate::module_builder::is_builtin_toolchain_module(
                            &cfg.toolchain_lib_lean,
                            Some(&cfg.lean_githash),
                            imp,
                        )
                })
            });
            if closure_complete {
                if let Some(digest) =
                    finalize_workspace_csimp_posture_digest(&all_roots, &cached_obs)?
                {
                    return Ok(Some(digest));
                }
            }
        }
    }

    let snap = materialize_bound_audit_closure(&cfg, &all_roots, &lean_path_env)?;
    let (snap_lp, _) = ensure_bound_audit_closure(&snap, "csimp_posture_project_dump")?;
    let pinned_fd = snapshot_pinned_dir_raw_fd(&snap);
    let reply = dump_module_csimp_with_zygote(
        &store.root,
        &cfg,
        &all_roots,
        &snap_lp,
        &[],
        false,
        pinned_fd,
    )?;
    let _ = ensure_bound_audit_closure(&snap, "csimp_posture_project_dump_after")?;
    let parsed = parse_dump_module_csimp_reply(&reply)?;
    let observations: std::collections::BTreeMap<
        String,
        crate::kernel::CompiledModuleCsimpObservation,
    > = parsed
        .iter()
        .map(|(m, (obs, _))| (m.clone(), obs.clone()))
        .collect();
    if observations.is_empty() {
        return Ok(None);
    }
    // NEVER write unverified on-disk `.olean` dumps into `"trusted"` CAS!
    // Require exact digest match between `verified_in_store` and the bound closure snapshot.
    let trust_domain = "trusted";
    for (m, (obs, raw)) in &parsed {
        let Some(expected_dig) = verified_in_store.get(m) else {
            continue;
        };
        if let Some(dig) = snapshot_module_artifact_set_digest(&snap, m) {
            if dig == *expected_dig {
                let _ = store_compiled_module_csimp_observation(
                    store,
                    &cfg.toolchain,
                    &dig,
                    &obs.imports,
                    raw,
                    trust_domain,
                );
            }
        }
    }
    finalize_workspace_csimp_posture_digest(&all_roots, &observations)
}

/// The auditor's verdict on `mod_names`: its JSON reply when every module passed, else an error.
pub(crate) fn parse_audit_modules_reply(
    out: &std::process::Output,
    mod_names: &[String],
) -> Result<ZygoteAuditModulesReply> {
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let json_line = stdout_str
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}'))
        .unwrap_or("");
    let parsed: Option<ZygoteAuditModulesReply> = serde_json::from_str(json_line).ok();

    match parsed {
        Some(reply)
            if out.status.success()
                && reply.ok
                && reply.violations.is_empty()
                && reply.audited.as_deref() == Some(mod_names) =>
        {
            check_module_diagnostics(&stdout_str, &stderr_str, Some(json_line), mod_names)?;
            Ok(reply)
        }
        Some(reply) => {
            let details = if reply.violations.is_empty() {
                format!(
                    "exit={} stdout={} stderr={}",
                    out.status,
                    stdout_str.trim(),
                    stderr_str.trim()
                )
            } else {
                reply.violations.join("\n")
            };
            anyhow::bail!(
                "In-kernel `.olean` soundness audit rejected compiled artifact(s) ({:?}):\n{}",
                mod_names,
                details
            );
        }
        None => {
            anyhow::bail!(
                "In-kernel `.olean` soundness auditor failed closed (exit={}, modules={:?}):\nstdout: {}\nstderr: {}",
                out.status,
                mod_names,
                stdout_str.trim(),
                stderr_str.trim()
            );
        }
    }
}

/// Plain-`lean` fallback for a shard the zygote could not check (unavailable or import failure):
/// compile `source` to a scratch `.olean`, then accept it only on the kernel-level
/// `--audit-modules --shard` verdict over the compiled module (axioms incl. `sorryAx`,
/// extern/implemented_by, csimp, `unsafe`), never on output the shard itself controls. When
/// `allow_prefix_stubs` is true, only the source's `:= sorry` prefix stubs outside `audit` are
/// exempt, by name and kernel value; when false (whole-file audit), zero stubs are exempt. Every
/// `audit` theorem must be declared. A failed compile returns its non-success output; an audit
/// rejection is an error.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<std::process::Output> {
    run_audited_lean_shard_with_types(
        store,
        lean_bin,
        env_vars,
        cwd,
        source,
        audit,
        &[],
        lean_args,
        timeout_ms,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_with_types(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<std::process::Output> {
    run_audited_lean_shard_with_types_report(
        store,
        lean_bin,
        env_vars,
        cwd,
        source,
        audit,
        expected_types,
        lean_args,
        timeout_ms,
    )
    .map(|(out, _)| out)
}

#[derive(Debug, Clone, Default)]
pub(crate) struct AuditedShardReport {
    pub decl_types: std::collections::BTreeMap<String, String>,
    pub used_sorry: bool,
    pub sorry_decls: Vec<String>,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_with_types_report(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<(
    std::process::Output,
    std::collections::BTreeMap<String, String>,
)> {
    run_audited_lean_shard_at_with_types_report(
        &store.root,
        &store.fast_staging_dir(),
        lean_bin,
        env_vars,
        cwd,
        None,
        source,
        audit,
        true,
        expected_types,
        lean_args,
        timeout_ms,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_with_sorry_report(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
    allow_sorry: bool,
) -> Result<(std::process::Output, AuditedShardReport)> {
    run_audited_lean_shard_at_with_full_report(
        &store.root,
        &store.fast_staging_dir(),
        lean_bin,
        env_vars,
        cwd,
        None,
        source,
        audit,
        true,
        allow_sorry,
        expected_types,
        lean_args,
        timeout_ms,
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_at(
    store_root: &Path,
    staging_dir: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source_path: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    allow_prefix_stubs: bool,
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<std::process::Output> {
    run_audited_lean_shard_at_with_types_report(
        store_root,
        staging_dir,
        lean_bin,
        env_vars,
        cwd,
        source_path,
        source,
        audit,
        allow_prefix_stubs,
        &[],
        lean_args,
        timeout_ms,
    )
    .map(|(out, _)| out)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_at_with_types_report(
    store_root: &Path,
    staging_dir: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source_path: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    allow_prefix_stubs: bool,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<(
    std::process::Output,
    std::collections::BTreeMap<String, String>,
)> {
    run_audited_lean_shard_at_with_full_report(
        store_root,
        staging_dir,
        lean_bin,
        env_vars,
        cwd,
        source_path,
        source,
        audit,
        allow_prefix_stubs,
        false,
        expected_types,
        lean_args,
        timeout_ms,
    )
    .map(|(out, rep)| (out, rep.decl_types))
}

/// Names the file(s) a directory check synthesized a shard from, for fallback diagnostics:
/// one file is its path; several (a cross-file batch) list the first few and count the rest.
pub(crate) fn shard_origin_label(files: &[&Path]) -> String {
    const SHOWN: usize = 3;
    match files {
        [] => "an inline source".to_string(),
        [one] => format!("`{}`", one.display()),
        many => {
            let shown: Vec<String> = many
                .iter()
                .take(SHOWN)
                .map(|p| format!("`{}`", p.display()))
                .collect();
            let rest = many.len().saturating_sub(SHOWN);
            let more = if rest > 0 {
                format!(", +{rest} more")
            } else {
                String::new()
            };
            format!(
                "a cross-file batch of {} files ({}{more})",
                many.len(),
                shown.join(", ")
            )
        }
    }
}

/// [`run_audited_lean_shard`] for a shard a directory check synthesized from on-disk file(s)
/// (fast-import, coalesced or cross-file batch source). `source` is still compiled from private
/// scratch, never the live file; `origin` (see [`shard_origin_label`]) only names the file(s) in
/// a fallback failure, so a timed-out directory check says which file ran out of budget.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_from_files(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    origin: &str,
    source: &str,
    audit: &std::collections::HashSet<String>,
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<std::process::Output> {
    run_audited_lean_shard_impl(
        &store.root,
        &store.fast_staging_dir(),
        lean_bin,
        env_vars,
        cwd,
        None,
        Some(origin),
        source,
        audit,
        true,
        false,
        &[],
        lean_args,
        timeout_ms,
    )
    .map(|(out, _)| out)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_audited_lean_shard_at_with_full_report(
    store_root: &Path,
    staging_dir: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source_path: Option<&Path>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    allow_prefix_stubs: bool,
    allow_sorry: bool,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<(std::process::Output, AuditedShardReport)> {
    run_audited_lean_shard_impl(
        store_root,
        staging_dir,
        lean_bin,
        env_vars,
        cwd,
        source_path,
        None,
        source,
        audit,
        allow_prefix_stubs,
        allow_sorry,
        expected_types,
        lean_args,
        timeout_ms,
    )
}

/// `source_path` compiles that live file in place (after verifying it matches `source`);
/// `origin` names the file(s) an inline `source` was synthesized from, for diagnostics only.
#[allow(clippy::too_many_arguments)]
fn run_audited_lean_shard_impl(
    store_root: &Path,
    staging_dir: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    cwd: Option<&Path>,
    source_path: Option<&Path>,
    origin: Option<&str>,
    source: &str,
    audit: &std::collections::HashSet<String>,
    allow_prefix_stubs: bool,
    allow_sorry: bool,
    expected_types: &[(String, String)],
    lean_args: &[String],
    timeout_ms: Option<u64>,
) -> Result<(std::process::Output, AuditedShardReport)> {
    crate::module_builder::validate_lean_args(lean_args)?;
    let started = std::time::Instant::now();
    let nonce = format!("{}_{}", std::process::id(), next_tmp_id());
    let mod_name = format!("TurboAuditedShard_{}", nonce);
    let src_dir = crate::check::PrivateScratchDir::create_with_nonce(
        staging_dir,
        "turbo_audited_src",
        nonce.clone(),
    )?;
    let out_dir = crate::check::PrivateScratchDir::create_with_nonce(
        staging_dir,
        "turbo_audited_out",
        nonce.clone(),
    )?;
    let reader_dir = crate::check::PrivateScratchDir::create_with_nonce(
        staging_dir,
        "turbo_audited_rdr",
        nonce.clone(),
    )?;
    let expected_source_hash = blake3::hash(source.as_bytes());
    let read_verified_live_source = |orig: &Path| -> Result<(OleanFileStatSig, i128)> {
        use std::io::Read;
        let sym_meta = fs::symlink_metadata(orig).with_context(|| {
            format!(
                "[TurboLean.KernelGate] failed to stat live source `{}`",
                orig.display()
            )
        })?;
        if sym_meta.file_type().is_symlink() || !sym_meta.is_file() {
            anyhow::bail!(
                "[TurboLean.KernelGate] live source `{}` must be a regular non-symlink file",
                orig.display()
            );
        }
        let sym_sig = OleanFileStatSig::from_meta(&sym_meta);
        let mut f = fs::File::open(orig).with_context(|| {
            format!(
                "[TurboLean.KernelGate] failed to open live source `{}`",
                orig.display()
            )
        })?;
        let pre_sig = OleanFileStatSig::from_meta(&f.metadata()?);
        if pre_sig != sym_sig {
            anyhow::bail!(
                "[TurboLean.KernelGate] live source `{}` changed concurrently before verification",
                orig.display()
            );
        }
        let read_started_ns = wall_clock_ns();
        let mut disk_bytes = Vec::with_capacity(pre_sig.size as usize);
        f.read_to_end(&mut disk_bytes)?;
        let post_sig = OleanFileStatSig::from_meta(&f.metadata()?);
        if post_sig != pre_sig || blake3::hash(&disk_bytes) != expected_source_hash {
            anyhow::bail!(
                "[TurboLean.KernelGate] live source `{}` diverged from audited in-memory snapshot",
                orig.display()
            );
        }
        Ok((pre_sig, read_started_ns))
    };
    let (lean_file, root_dir, live_source_pre_sig) = if let Some(orig) = source_path {
        let (mut pre_sig, mut read_started_ns) = read_verified_live_source(orig)?;
        if !dev_records_subsecond_timestamps(&pre_sig)
            && read_started_ns > 0
            && pre_sig.ctime_ns() >= read_started_ns - STAT_TRUST_WINDOW_NS
        {
            std::thread::sleep(std::time::Duration::from_millis(2100));
            (pre_sig, read_started_ns) = read_verified_live_source(orig)?;
        }
        let _ = read_started_ns;
        let root = cwd
            .filter(|d| orig.starts_with(d))
            .or_else(|| orig.parent())
            .unwrap_or(&src_dir.path);
        (orig.to_path_buf(), root.to_path_buf(), Some(pre_sig))
    } else {
        let lf = src_dir.path.join(format!("{}.lean", mod_name));
        crate::check::create_readonly_private_file(&lf, source.as_bytes())?;
        crate::check::freeze_private_dir(&src_dir.path)?;
        (lf, src_dir.path.clone(), None)
    };
    let mentions_macro_cmd = source.contains("run_cmd")
        || source.contains("run_elab")
        || source.contains("run_meta");
    let mut poison_eval = false;
    if crate::splitter::allow_macro_cmd_enabled() && mentions_macro_cmd {
        let shard_hyg =
            crate::splitter::audit_hygiene(&crate::splitter::strip_lean_comments(source));
        anyhow::ensure!(
            !shard_hyg.has_unquoted_checking_weakening_cmd && !shard_hyg.has_delimiter_syntax_atom,
            "Soundness hygiene violation in audited shard: {}",
            shard_hyg.flagged_items.join(", ")
        );
        poison_eval = true;
    }
    let poison_plugin = resolve_stock_lean_poison_plugin(
        store_root,
        lean_bin,
        env_vars,
        poison_eval,
        poison_eval || crate::splitter::allow_macro_cmd_enabled(),
    )?;
    let out_olean = out_dir.path.join(format!("{}.olean", mod_name));
    let reader_olean = reader_dir.path.join(format!("{}.olean", mod_name));
    let nonce_env_val = format!("shard_{}", nonce);
    let def_cwd = crate::module_builder::default_lean_path_anchor_cwd()?;
    let base_cwd = env_vars
        .get("TURBO_LEAN_CALLER_CWD")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| cwd.map(Path::to_path_buf))
        .map(|p| if p.is_relative() { def_cwd.as_ref().map_or(p.clone(), |b| b.join(p)) } else { p })
        .or(def_cwd);
    let raw_lp_opt = match env_vars.get("LEAN_PATH") {
        Some(lp) => Some(lp.clone()),
        None => crate::module_builder::caller_lean_path_utf8()?,
    };
    let anchored_lp = match raw_lp_opt {
        Some(ref raw) => crate::module_builder::anchor_lean_path_str(raw, base_cwd.as_deref())?,
        None => String::new(),
    };
    // Pinned toolchain executables replace any PATH/LEAN/LAKE/LEANC overrides in `env_vars`.
    let mut cmd = crate::module_builder::verifier_command(lean_bin, env_vars)?;
    if anchored_lp.is_empty() {
        cmd.env_remove("LEAN_PATH");
    } else {
        cmd.env("LEAN_PATH", &anchored_lp);
    }
    let default_stack = env_vars
        .get("LEAN_STACK_SIZE_KB")
        .cloned()
        .or_else(|| std::env::var("LEAN_STACK_SIZE_KB").ok())
        .unwrap_or_else(|| "262144".to_string());
    cmd.env("LEAN_STACK_SIZE_KB", default_stack);
    cmd.args(crate::module_builder::filter_allowed_lean_args(lean_args));
    if let Some(ref plugin) = poison_plugin {
        cmd.arg(format!("--plugin={}", plugin.display()));
    }
    cmd.arg("-Dwarn.sorry=true")
        .arg("-Ddebug.skipKernelTC=false")
        .arg("-R")
        .arg(&root_dir)
        .arg(&lean_file)
        .arg("-o")
        .arg(&out_olean)
        .env("TURBO_LEAN_PROBE_NONCE", &nonce_env_val);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    run_digest_test_hook("audited_shard_before_lean");
    let out_res = run_lean_command(&mut cmd, timeout_ms);
    reap_processes_with_nonce(&nonce_env_val);
    let out = out_res.with_context(|| {
        format!(
            "Failed to execute `lean` on shard fallback for {} (budget {}, {} ms into this shard)",
            match (source_path, origin) {
                (Some(p), _) => format!("`{}`", p.display()),
                (None, Some(o)) => o.to_string(),
                (None, None) => "an inline source".to_string(),
            },
            timeout_ms.map_or_else(|| "default".to_string(), |ms| format!("{ms} ms")),
            started.elapsed().as_millis()
        )
    })?;
    run_digest_test_hook("audited_shard_after_lean");
    if let (Some(orig), Some(pre_sig)) = (source_path, live_source_pre_sig.as_ref()) {
        let (post_compile_sig, _) = read_verified_live_source(orig)?;
        if &post_compile_sig != pre_sig {
            anyhow::bail!(
                "[TurboLean.KernelGate] live source `{}` changed on disk during compilation",
                orig.display()
            );
        }
    }
    if !out.status.success() {
        return Ok((out, AuditedShardReport::default()));
    }
    crate::check::freeze_private_dir(&out_dir.path)?;
    crate::check::stage_isolated_module_artifacts(&out_dir.path, &reader_dir.path, &mod_name)
        .context("Lean verification produced no `.olean` artifact; refusing verification")?;
    crate::check::freeze_private_dir(&reader_dir.path)?;

    let artifact = fs::symlink_metadata(&reader_olean)
        .context("Lean verification produced no `.olean` artifact; refusing verification")?;
    anyhow::ensure!(
        artifact.is_file() && artifact.len() > 0,
        "Lean verification produced no regular, nonempty `.olean` artifact"
    );

    let lean_path = if anchored_lp.is_empty() {
        reader_dir.path.display().to_string()
    } else {
        format!("{}:{}", reader_dir.path.display(), anchored_lp)
    };
    // A request budget bounds the whole fallback: compile, auditor preparation and audit.
    let budget_left = |stage: &str| -> Result<Option<std::time::Duration>> {
        timeout_ms
            .map(|ms| {
                let left = std::time::Duration::from_millis(ms).saturating_sub(started.elapsed());
                anyhow::ensure!(!left.is_zero(), "Lean request timed out before {}", stage);
                Ok(left)
            })
            .transpose()
    };
    let zygote_bin = match budget_left("the shard auditor was ready")? {
        None => ensure_zygote_binary_at(store_root, lean_bin, env_vars)?,
        // A cold auditor build may outlive the request; it still warms the cache in the background.
        Some(left) => {
            let (tx, rx) = std::sync::mpsc::channel();
            let (root, lean, env) = (
                store_root.to_path_buf(),
                lean_bin.to_path_buf(),
                env_vars.clone(),
            );
            std::thread::spawn(move || {
                let _ = tx.send(ensure_zygote_binary_at(&root, &lean, &env));
            });
            rx.recv_timeout(left).map_err(|_| {
                anyhow::anyhow!("Lean request timed out before the shard auditor was ready")
            })??
        }
    };
    let mut auditor = Command::new(zygote_bin);
    auditor
        .envs(env_vars)
        .env("PATH", crate::module_builder::verifier_path(lean_bin))
        .env("LEAN", lean_bin)
        .env("LEAN_PATH", lean_path)
        .args(["--audit-modules", "--shard"]);
    if let Some(dir) = cwd {
        auditor.current_dir(dir);
    }
    // The auditor links `libleanshared` from the toolchain, which an elan-proxied `lean` does not
    // put on the loader path.
    let mut prefix_cmd = crate::module_builder::verifier_command(lean_bin, env_vars)?;
    prefix_cmd.arg("--print-prefix");
    if let Some(dir) = cwd {
        prefix_cmd.current_dir(dir);
    }
    let prefix_out = match budget_left("the toolchain prefix query")? {
        None => prefix_cmd.output().ok(),
        Some(left) => run_lean_command(&mut prefix_cmd, Some(left.as_millis().max(1) as u64)).ok(),
    };
    if let Some(p) = prefix_out.filter(|p| p.status.success()) {
        let prefix = PathBuf::from(String::from_utf8_lossy(&p.stdout).trim());
        let mut ld = format!(
            "{}:{}",
            prefix.join("lib/lean").display(),
            prefix.join("lib").display()
        );
        if let Some(prev) = env_vars
            .get("LD_LIBRARY_PATH")
            .cloned()
            .or_else(|| std::env::var("LD_LIBRARY_PATH").ok())
            .filter(|l| !l.is_empty())
        {
            ld = format!("{}:{}", ld, prev);
        }
        auditor.env("LD_LIBRARY_PATH", ld);
    }
    auditor.envs(request_policy(env_vars));
    let parsed_shards = crate::splitter::split_lean_source(source, &[]).shards;
    let fast_map = crate::splitter::FastVerifyMap::parse_and_validate(source, &parsed_shards)?;
    for entry in fast_map.entries() {
        auditor.arg(format!(
            "--fast-map={}:{}",
            hex_encode_bytes(entry.orig_rooted.as_bytes()),
            hex_encode_bytes(entry.gen_rooted.as_bytes())
        ));
    }
    if allow_sorry {
        auditor.arg("--allow-sorry");
    }
    if allow_prefix_stubs {
        for sh in &parsed_shards {
            if crate::splitter::strip_lean_comments(&sh.proof_text).trim() == "sorry"
                && !fast_map.shard_matches_targets(sh, audit)
                && !crate::splitter::matches_uncached_or_fast_verify_name(sh.decl_name(), audit)
            {
                auditor.arg(format!("--stub-ok={}", sh.rooted_name()));
            }
        }
    }
    auditor.arg(&mod_name);
    if let Some(dir) = cwd {
        auditor.current_dir(dir);
    }
    let mut audit_timeout = std::time::Duration::from_millis(audit_timeout_ms(false));
    if let Some(left) = budget_left("the shard audit")? {
        audit_timeout = audit_timeout.min(left);
    }
    let audit_out =
        crate::module_builder::run_command_with_timeout(&mut auditor, audit_timeout, false)
            .map_err(|e| {
                super::reader_timeout_context(
                    e,
                    "shard audit",
                    audit_timeout,
                    "raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`, or the explicit request budget bounding it",
                    "Failed to execute in-kernel shard auditor (`--audit-modules --shard`)",
                )
            })?;
    let parsed_reply = parse_audit_modules_reply(&audit_out, std::slice::from_ref(&mod_name))?;
    let decls = parsed_reply.decls.unwrap_or_default();
    let missing: Vec<&String> = audit
        .iter()
        .filter(|name| {
            !decls
                .iter()
                .any(|d| crate::splitter::decl_name_matches_target(d, name.as_str()))
        })
        .collect();
    if !missing.is_empty() {
        anyhow::bail!(
            "[TurboLean.KernelGate] audited theorem(s) {:?} missing from the compiled shard",
            missing
        );
    }
    if let (Some(orig), Some(pre_sig)) = (source_path, live_source_pre_sig.as_ref()) {
        let (post_audit_sig, _) = read_verified_live_source(orig)?;
        if &post_audit_sig != pre_sig {
            anyhow::bail!(
                "[TurboLean.KernelGate] live source `{}` changed on disk during kernel audit",
                orig.display()
            );
        }
    }
    let decl_types = parsed_reply.decl_types.unwrap_or_default();
    if !expected_types.is_empty() {
        verify_attested_decl_types(&decl_types, expected_types)?;
    }
    let sorry_decls = parsed_reply.sorry_decls;
    let used_sorry = parsed_reply.used_sorry || !sorry_decls.is_empty();
    Ok((
        out,
        AuditedShardReport {
            decl_types,
            used_sorry,
            sorry_decls,
        },
    ))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn audit_compiled_shard_module_with_zygote(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    mod_name: &str,
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    stub_ok: &[String],
    audit: &std::collections::HashSet<String>,
    expected_types: &[(String, String)],
    is_untrusted: bool,
) -> Result<()> {
    anyhow::ensure!(
        !mod_name.trim().is_empty(),
        "In-kernel `.olean` shard audit received an empty module name: fail-closed"
    );
    let mod_names = vec![mod_name.to_string()];
    let (mut cmd, timeout) = kernel_reader_command(
        &store.root,
        cfg,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
    )?;
    cmd.args(["--audit-modules", "--shard"]);
    for a in pinned_ffi_allow_args(cfg, &mod_names) {
        cmd.arg(a);
    }
    for stub in stub_ok {
        cmd.arg(format!("--stub-ok={stub}"));
    }
    cmd.arg(mod_name);
    let out = crate::module_builder::run_command_with_timeout(&mut cmd, timeout, is_untrusted)
        .context(
            "Failed to execute in-kernel `.olean` shard auditor (`--audit-modules --shard`)",
        )?;
    let parsed_reply = parse_audit_modules_reply(&out, &mod_names)?;
    let decls = parsed_reply.decls.unwrap_or_default();
    let missing: Vec<&String> = audit
        .iter()
        .filter(|name| {
            let one = std::collections::HashSet::from([(*name).clone()]);
            !decls
                .iter()
                .any(|d| crate::splitter::matches_uncached_or_fast_verify_name(d, &one))
        })
        .collect();
    if !missing.is_empty() {
        anyhow::bail!(
            "[TurboLean.KernelGate] audited theorem(s) {:?} missing from compiled module `{}`",
            missing,
            mod_name
        );
    }
    if !expected_types.is_empty() {
        verify_attested_decl_types(&parsed_reply.decl_types.unwrap_or_default(), expected_types)?;
    }
    Ok(())
}

#[cfg(test)]
mod module_kernel_audit_reply_tests {
    use super::*;
    #[cfg(unix)]
    use std::os::unix::process::ExitStatusExt;

    #[cfg(unix)]
    fn make_output(code: i32, stdout: &str) -> std::process::Output {
        std::process::Output {
            status: std::process::ExitStatus::from_raw(code << 8),
            stdout: stdout.as_bytes().to_vec(),
            stderr: Vec::new(),
        }
    }

    #[cfg(unix)]
    const PASS: &str = r#"{"ok":true,"audited":["TurboLean.Reflection"],"violations":[]}"#;
    #[cfg(unix)]
    const PANIC: &str = "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.panicUnloggedWrite Lean.Environment:1692:2: environment extension `Lean.classExtension` logs writes";

    #[cfg(unix)]
    #[test]
    fn batch_audit_rejects_panicked_success() {
        let modules = ["TurboLean.Reflection".to_string()];
        let mut out = make_output(0, PASS);
        out.stderr = PANIC.as_bytes().to_vec();
        let err = parse_audit_modules_reply(&out, &modules).unwrap_err();
        assert!(err.to_string().contains(PANIC));
        for stdout in [format!("{PANIC}\n{PASS}"), format!("{PASS}\n{PANIC}")] {
            assert!(parse_audit_modules_reply(&make_output(0, &stdout), &modules).is_err());
        }
    }

    #[cfg(unix)]
    #[test]
    fn kernel_audit_rejects_panicked_success() {
        let mut out = make_output(0, PASS);
        for diagnostic in [PANIC, "INTERNAL PANIC", "invalid environment extension"] {
            out.stderr = format!("warning: startup\n{diagnostic}\nbacktrace:").into_bytes();
            let err = parse_module_kernel_audit_reply(&out, "TurboLean.Reflection").unwrap_err();
            assert!(err.to_string().contains(diagnostic));
        }
    }

    #[cfg(unix)]
    #[test]
    fn rejected_audit_keeps_its_violation() {
        let modules = ["App.Main".to_string()];
        let mut out = make_output(
            1,
            r#"{"ok":false,"audited":["App.Main"],"violations":["custom axiom"]}"#,
        );
        out.stderr = PANIC.as_bytes().to_vec();
        let reply = parse_module_kernel_audit_reply(&out, &modules[0]).unwrap();
        assert!(!reply.ok);
        assert_eq!(reply.violations, ["custom axiom"]);
        let err = parse_audit_modules_reply(&out, &modules).unwrap_err();
        assert!(err.to_string().contains("custom axiom"));
    }

    #[cfg(unix)]
    #[test]
    fn replay_checks_both_diagnostic_streams() {
        let modules = ["App.Base".to_string(), "App.Main".to_string()];
        let mut out = make_output(0, "");
        check_replay_diagnostics(&out, &modules).unwrap();
        out.stderr = PANIC.as_bytes().to_vec();
        assert!(check_replay_diagnostics(&out, &modules).is_err());
        assert!(check_replay_diagnostics(&make_output(0, PANIC), &modules[..1]).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn audit_accepts_clean_and_benign_output() {
        let modules = ["TurboLean.Reflection".to_string()];
        let mut benign = make_output(
            0,
            r#"{"ok":true,"audited":["TurboLean.Reflection"],"violations":[],"decls":["PANIC at example","invalid environment extension"]}"#,
        );
        benign.stderr = b"info: PANIC button pressed".to_vec();
        for out in [make_output(0, PASS), benign] {
            assert!(parse_audit_modules_reply(&out, &modules).unwrap().ok);
            assert!(parse_module_kernel_audit_reply(&out, &modules[0]).unwrap().ok);
        }
    }

    #[cfg(unix)]
    #[test]
    fn parse_module_kernel_audit_reply_accepts_clean_pass_and_normal_rejection() {
        let ok_out = make_output(
            0,
            r#"{"ok":true,"audited":["App.Main"],"violations":[]}"#,
        );
        let reply = parse_module_kernel_audit_reply(&ok_out, "App.Main").unwrap();
        assert!(reply.ok);
        assert!(reply.violations.is_empty());
        assert_eq!(reply.audited.as_deref(), Some(&["App.Main".to_string()][..]));

        let rej_out = make_output(
            1,
            r#"{"ok":false,"audited":["App.Sneaky"],"violations":["[TurboLean.KernelGate] custom axiom `a`"]}"#,
        );
        let rej = parse_module_kernel_audit_reply(&rej_out, "App.Sneaky").unwrap();
        assert!(!rej.ok);
        assert_eq!(rej.violations.len(), 1);
    }

    #[cfg(unix)]
    #[test]
    fn parse_module_kernel_audit_reply_rejects_contradictory_sorry_mismatched_and_ambiguous_replies()
    {
        let bad_cases = [
            (
                "ok:true with non-empty violations (exit 0)",
                0,
                r#"{"ok":true,"audited":["App.Main"],"violations":["[TurboLean.KernelGate] custom axiom `a`"]}"#,
            ),
            (
                "ok:true with non-empty violations (exit 1)",
                1,
                r#"{"ok":true,"audited":["App.Main"],"violations":["[TurboLean.KernelGate] custom axiom `a`"]}"#,
            ),
            (
                "used_sorry:true with ok:true",
                0,
                r#"{"ok":true,"audited":["App.Main"],"violations":[],"used_sorry":true}"#,
            ),
            (
                "non-empty sorry_decls with ok:true and used_sorry:false",
                0,
                r#"{"ok":true,"audited":["App.Main"],"violations":[],"used_sorry":false,"sorry_decls":["App.Main.t"]}"#,
            ),
            (
                "mismatched audited module name",
                0,
                r#"{"ok":true,"audited":["App.Other"],"violations":[]}"#,
            ),
            (
                "multiple audited entries including target",
                0,
                r#"{"ok":true,"audited":["App.Main","App.Other"],"violations":[]}"#,
            ),
            (
                "duplicate audited entries",
                0,
                r#"{"ok":true,"audited":["App.Main","App.Main"],"violations":[]}"#,
            ),
            (
                "missing audited field",
                0,
                r#"{"ok":true,"violations":[]}"#,
            ),
            (
                "trailing non-JSON output",
                0,
                "{\"ok\":true,\"audited\":[\"App.Main\"],\"violations\":[]}\ntrailing noise\n",
            ),
            (
                "leading extra line before JSON",
                0,
                "{\"ok\":false,\"audited\":[\"App.Main\"],\"violations\":[\"bad\"]}\n{\"ok\":true,\"audited\":[\"App.Main\"],\"violations\":[]}\n",
            ),
            (
                "exit 0 with ok:false",
                0,
                r#"{"ok":false,"audited":["App.Main"],"violations":["[TurboLean.KernelGate] bad"]}"#,
            ),
            (
                "exit 1 with ok:true",
                1,
                r#"{"ok":true,"audited":["App.Main"],"violations":[]}"#,
            ),
        ];
        for (label, code, stdout) in bad_cases {
            let out = make_output(code, stdout);
            let res = parse_module_kernel_audit_reply(&out, "App.Main");
            assert!(
                res.is_err(),
                "expected fail-closed Err for `{label}`, got {res:?}"
            );
        }
    }
}

#[cfg(test)]
mod memory_admission_tests {
    use super::*;

    /// Whether `adm` admits `est_mb` now (waits at most one 500 ms admission tick otherwise).
    fn admits_now(adm: &MemoryAdmission, est_mb: u64) -> bool {
        let asked = std::sync::atomic::AtomicBool::new(false);
        adm.acquire(est_mb, &|| asked.swap(true, std::sync::atomic::Ordering::SeqCst)).is_some()
    }

    /// D05-01, EXP-C05 Stage 1 numbers: two children admitted on estimates (4,799 + 4,145 of the
    /// 17,359 MiB anon budget) are charged their observed RSS once it exceeds the estimate, so a
    /// child at 34,081 MiB keeps every newcomer out; the slot's peak survives a smaller sample.
    #[test]
    fn observed_rss_charges_the_slot_and_blocks_admission() {
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(34_719);
        let a = adm.acquire(4_799, &|| false).unwrap();
        let b = adm.acquire(4_145, &|| false).unwrap();
        a.set_pid(Some(177_111));
        b.set_pid(Some(176_524));
        assert!(admits_now(&adm, 1_000), "estimates alone leave room");
        let ids: Vec<u64> = adm.live_children().into_iter().map(|(id, _)| id).collect();
        adm.observe(ids[0], 34_081);
        adm.observe(ids[0], 20_000);
        assert_eq!(a.observed_mb(), 34_081, "the charge is the peak");
        assert!(!admits_now(&adm, 1_000), "a grown child holds the budget it uses");
        drop(b);
        assert!(!admits_now(&adm, 1_000), "still over the budget beside the grown child");
        drop(a);
        assert!(admits_now(&adm, 1_000));
        // Without a budget (count-only scheduling) nothing is charged or preempted.
        let free = MemoryAdmission::new(0).with_preemption_mb(34_719);
        assert!(!free.preempts());
    }

    /// D05-01: preemption only above the threshold, never of a child running alone, one request
    /// at a time, and never the anchor (largest charge). It only *requests* cancellation (no pid
    /// is signalled here), and it is off by default.
    #[test]
    fn preemption_keeps_the_largest_child_and_requests_one_younger_cancellation_at_a_time() {
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(34_719);
        let a = adm.acquire(4_799, &|| false).unwrap();
        let b = adm.acquire(4_145, &|| false).unwrap();
        a.set_pid(Some(1));
        b.set_pid(Some(2));
        let id = |pid: i32| adm.live_children().into_iter().find(|(_, p)| *p == pid).unwrap().0;
        adm.observe(id(1), 20_000);
        adm.observe(id(2), 11_000);
        assert_eq!(adm.preemption_victim(), None, "31,000 MiB is under the 34,719 MiB threshold");
        adm.observe(id(1), 34_081);
        adm.observe(id(2), 11_876);
        assert_eq!(adm.preemption_victim(), Some(id(2)), "the sibling, not the anchor");
        assert_eq!(adm.preemption_victim(), None, "one request at a time");
        assert!(b.cancel_token().requested() && !a.cancel_token().requested());
        drop(b);
        adm.observe(id(1), 45_000);
        assert_eq!(adm.preemption_victim(), None, "a child running alone is never preempted");
        drop(a);
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(34_719);
        let (old, young) = (adm.acquire(1_000, &|| false).unwrap(), adm.acquire(1_000, &|| false).unwrap());
        old.set_pid(Some(1));
        young.set_pid(Some(2));
        let id = |pid: i32| adm.live_children().into_iter().find(|(_, p)| *p == pid).unwrap().0;
        adm.observe(id(1), 20_000);
        adm.observe(id(2), 46_000);
        assert_eq!(adm.preemption_victim(), Some(id(1)), "the anchor may be the youngest");
        let off = MemoryAdmission::new(17_359).with_preemption_mb(0);
        let (x, y) = (off.acquire(1, &|| false).unwrap(), off.acquire(1, &|| false).unwrap());
        x.set_pid(Some(1));
        y.set_pid(Some(2));
        off.observe(0, 50_000);
        assert_eq!(off.preemption_victim(), None, "preemption disabled");
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("TURBO_LEAN_REPLAY_PREEMPT");
        std::env::remove_var("TURBO_LEAN_REPLAY_PREEMPT");
        assert!(!replay_preemption_enabled(), "off by default pending evidence");
        std::env::set_var("TURBO_LEAN_REPLAY_PREEMPT", "1");
        assert!(replay_preemption_enabled());
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_REPLAY_PREEMPT", v),
            None => std::env::remove_var("TURBO_LEAN_REPLAY_PREEMPT"),
        }
    }

    /// Reservations (admitted slots without a live child) count toward the total but are never
    /// the anchor or a victim. One live attempt beside a larger reservation is never preempted.
    /// With two live attempts, the anchor is chosen among them, even when a reservation is larger.
    #[test]
    fn preemption_ignores_reservations_without_a_live_child() {
        // A large admission budget so every slot is granted; preemption above 34,719 MiB.
        let adm = MemoryAdmission::new(100_000).with_preemption_mb(34_719);
        let a = adm.acquire(4_799, &|| false).unwrap();
        a.set_pid(Some(1));
        let a_id = adm.live_children()[0].0;
        adm.observe(a_id, 20_000);
        // A large reservation: admitted, no child yet (charged its 30,000 MiB estimate).
        let r = adm.acquire(30_000, &|| false).unwrap();
        assert_eq!(adm.preemption_victim(), None, "the only live attempt is never selected because of a reservation");
        assert!(!a.cancel_token().requested() && !r.cancel_token().requested());
        // A second live attempt: the anchor is the larger *live* one (a), the victim the younger
        // live one (b), never the reservation.
        let b = adm.acquire(1_000, &|| false).unwrap();
        b.set_pid(Some(2));
        let b_id = adm.live_children().into_iter().find(|(_, p)| *p == 2).unwrap().0;
        adm.observe(b_id, 5_000);
        assert_eq!(adm.preemption_victim(), Some(b_id));
        assert!(b.cancel_token().requested() && !a.cancel_token().requested() && !r.cancel_token().requested());
        drop(b);
        // The reservation's child starts and is younger and larger than a: now it is the anchor
        // and a, the older, smaller live attempt, is the victim.
        r.set_pid(Some(3));
        let r_id = adm.live_children().into_iter().find(|(_, p)| *p == 3).unwrap().0;
        adm.observe(r_id, 30_000);
        assert_eq!(adm.preemption_victim(), Some(a_id));
        // Between two children a slot is a reservation again (pid cleared): not a candidate.
        let adm = MemoryAdmission::new(100_000).with_preemption_mb(34_719);
        let x = adm.acquire(1_000, &|| false).unwrap();
        let y = adm.acquire(40_000, &|| false).unwrap();
        x.set_pid(Some(1));
        y.set_pid(Some(2));
        y.set_pid(None);
        assert_eq!(adm.preemption_victim(), None, "one live attempt plus a between-children reservation");
        drop((x, y));
    }

    /// Observation runs with preemption and the stall stop both off. A child that grows past the
    /// budget is charged its observed RSS, which keeps the next slice out until it ends, and its
    /// slot records the peak (calibration).
    #[test]
    fn observation_runs_without_preemption_or_stall_stop() {
        let adm = MemoryAdmission::new(17_359);
        assert!(!adm.preempts());
        let t = FakeTelemetry::new(None);
        let clock = std::sync::atomic::AtomicU64::new(0);
        let spans = std::sync::Mutex::new(vec![(0u64, 0u64); 3]);
        let peak_seen = std::sync::atomic::AtomicU64::new(0);
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            let pid = idx as i32 + 1;
            slot.set_pid(Some(pid));
            let start = clock.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let (rss, ms) = match idx {
                0 => (30_000, 150),
                _ => (500, 20),
            };
            t.rss.lock().unwrap().insert(pid, rss);
            std::thread::sleep(std::time::Duration::from_millis(ms));
            if idx == 0 {
                peak_seen.store(slot.observed_mb(), std::sync::atomic::Ordering::SeqCst);
            }
            t.rss.lock().unwrap().remove(&pid);
            slot.set_pid(None);
            spans.lock().unwrap()[idx] = (start, clock.fetch_add(1, std::sync::atomic::Ordering::SeqCst));
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        with_monitor(&t, None, |m| {
            drive_replay_slices(&[0, 1, 2], 2, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        recorded.sort_unstable();
        assert_eq!(recorded, vec![0, 1, 2]);
        assert!(peak_seen.load(std::sync::atomic::Ordering::SeqCst) >= 30_000, "calibration sees the peak");
        let s = spans.into_inner().unwrap();
        assert!(s[2].0 > s[0].1, "slice 2 waited for the grown child: {s:?}");
    }

    /// The serial retry pass is observed and stall-monitored like the parallel one. A slice
    /// cancelled in the parallel pass replays alone; its solo attempt is charged its RSS, and under
    /// sustained pressure without progress the stall stop ends the run (no third attempt, nothing
    /// recorded for it).
    #[test]
    fn serial_retry_is_observed_and_stall_monitored() {
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(34_719);
        let t = FakeTelemetry::new(Some((7, 60.0)));
        let attempts = std::sync::Mutex::new(vec![0u32; 2]);
        let observed_in_solo = std::sync::atomic::AtomicU64::new(0);
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            let n = {
                let mut a = attempts.lock().unwrap();
                a[idx] += 1;
                a[idx]
            };
            let pid = (idx as i32 + 1) * 10 + n as i32;
            slot.set_pid(Some(pid));
            match (idx, n) {
                (0, _) => fake_end(&slot, 0, false),
                (1, 1) => {
                    // Cancelled in the parallel pass (as if preempted), before any stall window.
                    slot.cancel_token().request();
                    slot.set_pid(None);
                    fake_end(&slot, libc::SIGKILL, true)
                }
                _ => {
                    t.rss.lock().unwrap().insert(pid, 25_000);
                    t.utime.lock().unwrap().insert(pid, 100);
                    for _ in 0..10_000 {
                        if slot.cancel_token().requested() {
                            observed_in_solo.store(slot.observed_mb(), std::sync::atomic::Ordering::SeqCst);
                            t.rss.lock().unwrap().remove(&pid);
                            slot.set_pid(None);
                            return fake_end(&slot, libc::SIGKILL, true);
                        }
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    }
                    anyhow::bail!("solo attempt never cancelled")
                }
            }
        };
        let mut recorded = Vec::new();
        let err = with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0, 1], 2, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap_err();
        assert!(format!("{err:#}").contains("kernel replay stalled") && format!("{err:#}").contains("1 child(ren)"), "{err:#}");
        assert_eq!(attempts.lock().unwrap()[1], 2, "replayed once alone, never a third time");
        assert!(observed_in_solo.load(std::sync::atomic::Ordering::SeqCst) >= 25_000, "the solo attempt was observed");
        assert_eq!(recorded, vec![0], "nothing recorded for the stalled slice");
        assert_eq!(adm.slot_count(), 0);
    }

    /// Director: unknown capacity is not measured zero headroom, in the executor. With nothing
    /// of ours running:
    /// - known headroom below the prediction waits (bounded, rechecked), then reports `Exhausted`
    ///   instead of admitting;
    /// - an unknown probe, a fitting headroom, or an unknown-cost estimate admits as before;
    /// - headroom released during the wait admits;
    /// - cancellation ends the wait.
    ///
    /// Beside a running child, the probe is not consulted.
    #[test]
    fn idle_start_into_known_exhausted_capacity_waits_then_reports() {
        use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
        let wait = std::time::Duration::from_millis(50);
        let probe_value = std::sync::Arc::new(AtomicU64::new(0));
        let pv = probe_value.clone();
        let adm = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(move || Some(pv.load(SeqCst))), wait);
        // high = current: measured 0 MiB headroom.
        let t0 = std::time::Instant::now();
        match adm.acquire_bounded(800, &|| false, &|| {}) {
            Acquired::Exhausted { headroom_mb, est_mb } => assert_eq!((headroom_mb, est_mb), (0, 800)),
            _ => panic!("admitted into measured zero headroom"),
        }
        assert!(t0.elapsed() >= wait, "waited first");
        assert_eq!(adm.slot_count(), 0);
        // Fits; unknown-cost estimate; released during the wait.
        probe_value.store(1_000, SeqCst);
        assert!(matches!(adm.acquire_bounded(800, &|| false, &|| {}), Acquired::Slot(_)));
        probe_value.store(0, SeqCst);
        assert!(matches!(adm.acquire_bounded(UNKNOWN_SLICE_ESTIMATE_MB, &|| false, &|| {}), Acquired::Slot(_)), "unknown estimate starts alone");
        let slow = MemoryAdmission::new(17_359).with_idle_headroom(Box::new({
            let start = std::time::Instant::now();
            move || Some(if start.elapsed() > std::time::Duration::from_millis(300) { 5_000 } else { 0 })
        }), std::time::Duration::from_secs(5));
        assert!(matches!(slow.acquire_bounded(800, &|| false, &|| {}), Acquired::Slot(_)), "released while waiting");
        // Unknown capacity starts alone.
        let unknown = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| None), wait);
        assert!(matches!(unknown.acquire_bounded(800, &|| false, &|| {}), Acquired::Slot(_)));
        // Cancellation ends the wait.
        let long = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), std::time::Duration::from_secs(30));
        let asked = std::sync::atomic::AtomicBool::new(false);
        assert!(matches!(long.acquire_bounded(800, &|| asked.swap(true, SeqCst), &|| {}), Acquired::Cancelled));
        // Beside a running child the probe is not consulted (the budget rules apply).
        let busy = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), wait);
        let _running = busy.acquire_bounded(1_000, &|| false, &|| {});
        let _ = _running;
    }

    /// The exhausted-headroom correction, made explicit (Director, on `8b9c349`): a start with
    /// nothing of ours running into known exhausted headroom
    /// - rechecks on the condition variable's 500 ms timeout, never in a busy loop (the probe is
    ///   read a handful of times over the bounded wait);
    /// - ends `Exhausted` and strands nothing: no slot, no charge, and the reserved and resident
    ///   amounts are exactly as before;
    /// - leaves no residue for the next start, which is admitted at once when it fits;
    /// - beside a resident process, retires it exactly once (the resident's memory is ours) and
    ///   still ends `Exhausted` when the headroom stays short;
    /// - is promptly cancellable, with nothing held.
    #[test]
    fn exhausted_headroom_wait_rechecks_without_spinning_and_strands_nothing() {
        use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
        use std::sync::Arc;
        let probes = Arc::new(AtomicUsize::new(0));
        let headroom = Arc::new(AtomicU64::new(0));
        let (p, h) = (probes.clone(), headroom.clone());
        let wait = std::time::Duration::from_millis(1_200);
        let adm = MemoryAdmission::new(17_359).with_idle_headroom(
            Box::new(move || {
                p.fetch_add(1, SeqCst);
                Some(h.load(SeqCst))
            }),
            wait,
        );
        adm.reserved_mb.store(150, SeqCst);
        let t0 = std::time::Instant::now();
        assert!(matches!(adm.acquire_bounded(800, &|| false, &|| {}), Acquired::Exhausted { headroom_mb: 0, est_mb: 800 }));
        assert!(t0.elapsed() >= wait);
        let reads = probes.load(SeqCst);
        assert!((2..=6).contains(&reads), "rechecked on the condvar timeout, not spinning: {reads} probe reads");
        // Nothing stranded.
        assert_eq!(adm.slot_count(), 0);
        assert_eq!(adm.state.lock().unwrap().in_use_mb, 0);
        assert_eq!((adm.reserved_mb.load(SeqCst), adm.resident_mb.load(SeqCst)), (150, 0));
        // No residue: a start that fits is admitted at once, and its release leaves nothing.
        headroom.store(1_000, SeqCst);
        let t1 = std::time::Instant::now();
        let slot = match adm.acquire_bounded(800, &|| false, &|| {}) {
            Acquired::Slot(s) => s,
            _ => panic!("a fitting start after an exhausted one must be admitted"),
        };
        assert!(t1.elapsed() < std::time::Duration::from_millis(200), "no leftover wait");
        assert_eq!(adm.slot_count(), 1);
        drop(slot);
        assert_eq!((adm.slot_count(), adm.state.lock().unwrap().in_use_mb), (0, 0));

        // Beside a resident process: retired exactly once, then still exhausted.
        let resident = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), std::time::Duration::from_millis(600));
        resident.set_resident(300);
        let retires = AtomicUsize::new(0);
        let retire = || {
            retires.fetch_add(1, SeqCst);
            resident.set_resident(0);
        };
        assert!(matches!(resident.acquire_bounded(800, &|| false, &retire), Acquired::Exhausted { .. }));
        assert_eq!(retires.load(SeqCst), 1, "the resident is retired once, not in a loop");
        assert_eq!((resident.slot_count(), resident.state.lock().unwrap().in_use_mb, resident.resident_mb.load(SeqCst)), (0, 0, 0));

        // Promptly cancellable mid-wait, nothing held.
        let long = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), std::time::Duration::from_secs(30));
        let start = std::time::Instant::now();
        let cancel = || start.elapsed() > std::time::Duration::from_millis(300);
        assert!(matches!(long.acquire_bounded(800, &cancel, &|| {}), Acquired::Cancelled));
        assert!(start.elapsed() < std::time::Duration::from_secs(2), "cancelled within one recheck");
        assert_eq!((long.slot_count(), long.state.lock().unwrap().in_use_mb), (0, 0));
    }

    #[cfg(unix)]
    #[test]
    fn director_isolation_rechecks_before_each_child() {
        use std::os::unix::process::ExitStatusExt;
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        use super::super::recovery::Ladder;
        let slice = vec!["A".to_string(),"B".to_string()];
        for allow in 0..=2 {
            let mut gates = Vec::new();
            let mut ran = Vec::new();
            let result = climb_slice_ladder(&slice, Ladder::new(slice.clone()), Vec::new(), false,
                &mut |u| {
                    gates.push(u.to_vec());
                    if gates.len() <= allow { UnitGate::Fits }
                    else { UnitGate::Exhausted { headroom_mb: 0, est_mb: 512 } }
                },
                &mut |u| {
                    ran.push(u.to_vec());
                    if u.len() == 2 { Ok(UnitEnd::Incompatible(("A".into(),"B".into(),"main".into()), std::process::ExitStatus::from_raw(3 << 8))) }
                    else { Ok(UnitEnd::Passed) }
                });
            assert_eq!(ran.len(), 1+allow, "capacity for {allow} isolated members; launched {ran:?}, gated {gates:?}");
            assert_eq!(matches!(result, Ok(LadderEnd::Committed)), allow==2);
            assert_eq!(gates.len(), (allow+1).min(2));
        }
    }

    #[test]
    fn director_operator_competes_with_readable_ancestor() {
        use std::time::Duration;
        for (cgroup, operator, expected) in [(4096,1000,1000),(600,1000,600),(0,1000,0)] {
            let a = MemoryAdmission::new(500).with_idle_headroom(Box::new(move || Some(cgroup)), Duration::ZERO)
                .with_operator_fallback(Some(operator));
            assert_eq!(a.idle_headroom_now(), Some(expected));
            assert_eq!(a.gate_solo_unit(expected+1,&|| false),UnitGate::Exhausted{headroom_mb:expected,est_mb:expected+1});
            assert!(matches!(a.acquire_bounded(expected+1,&|| false,&||{}),Acquired::Exhausted{..}));
        }
    }

    /// §7.8 production split, on the real ladder loop with fake children. A slice parked by the
    /// driver's capacity split runs its parts alone, each gated with its own estimate: known
    /// exhausted headroom splits a part further, down to single modules, which then pass in order
    /// and commit. The gate is consulted before every solo start, never before a parallel one.
    #[test]
    fn capacity_split_recurses_to_parts_that_fit_and_commits_in_order() {
        use super::super::recovery::Ladder;
        let slice: Vec<String> = ["A", "B", "C", "D"].map(str::to_string).to_vec();
        let mut ladder = Ladder::new(slice.clone());
        assert!(ladder.split_front_for_capacity(), "the driver's split hook");
        let mut gated = Vec::new();
        let mut ran = Vec::new();
        let mut gate = |u: &[String]| {
            gated.push(u.to_vec());
            if u.len() > 1 { UnitGate::Exhausted { headroom_mb: 600, est_mb: 900 } } else { UnitGate::Fits }
        };
        let mut run = |u: &[String]| {
            ran.push(u.to_vec());
            Ok(UnitEnd::Passed)
        };
        assert!(matches!(climb_slice_ladder(&slice, ladder, Vec::new(), false, &mut gate, &mut run).unwrap(), LadderEnd::Committed));
        assert_eq!(ran, [["A"], ["B"], ["C"], ["D"]].map(|u| u.map(str::to_string).to_vec()));
        assert_eq!(gated.len(), 6, "AB, A, B, CD, C, D: {gated:?}");
    }

    /// A single module whose estimate stays above the measured headroom is infeasible at this
    /// capacity: the run stops naming it, and no child is started.
    #[test]
    fn capacity_exhausted_single_module_stops_without_starting() {
        use super::super::recovery::Ladder;
        let slice: Vec<String> = ["A", "B"].map(str::to_string).to_vec();
        let mut ladder = Ladder::new(slice.clone());
        assert!(ladder.split_front_for_capacity());
        let mut gate = |_: &[String]| UnitGate::Exhausted { headroom_mb: 100, est_mb: 900 };
        let mut started = 0;
        let mut run = |_: &[String]| {
            started += 1;
            Ok(UnitEnd::Passed)
        };
        let err = format!("{:#}", climb_slice_ladder(&slice, ladder, Vec::new(), false, &mut gate, &mut run).err().unwrap());
        assert!(err.contains("infeasible at this capacity") && err.contains("`A`") && err.contains("900 MiB"), "{err}");
        assert_eq!(started, 0);
    }

    /// Exhausted capacity per retry (Director): after a resource failure of the parallel attempt,
    /// the solo retries are gated too, and a whole-slice retry that no longer fits is split
    /// instead of being started into exhausted headroom. With several workers the solo part is
    /// deferred to the solo pass instead. A terminal failure stops at once, a cancelled gate
    /// stops, and the ledger is forgiven only on commit.
    #[cfg(unix)]
    #[test]
    fn solo_retries_are_gated_split_deferred_and_terminal_as_the_ladder_says() {
        use super::super::recovery::{FailureClass, Ladder};
        use std::os::unix::process::ExitStatusExt;
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let slice: Vec<String> = ["A", "B", "C", "D"].map(str::to_string).to_vec();
        let kill = std::process::ExitStatus::from_raw(9);
        let resource = || UnitEnd::Failed { class: FailureClass::Resource, status: Some(kill), detail: "bad_alloc".into() };

        // Per-retry gate: parallel attempt fails for resources; the whole-slice retry does not fit.
        crate::shm_cache::reset_recorded_child_exit_status();
        crate::shm_cache::record_child_exit_status(kill);
        let mut gated = Vec::new();
        let mut ran: Vec<Vec<String>> = Vec::new();
        let mut gate = |u: &[String]| {
            gated.push(u.len());
            if u.len() > 2 { UnitGate::Exhausted { headroom_mb: 600, est_mb: 900 } } else { UnitGate::Fits }
        };
        let mut run = |u: &[String]| {
            ran.push(u.to_vec());
            Ok(if ran.len() == 1 { resource() } else { UnitEnd::Passed })
        };
        let end = climb_slice_ladder(&slice, Ladder::new(slice.clone()), Vec::new(), false, &mut gate, &mut run).unwrap();
        assert!(matches!(end, LadderEnd::Committed));
        assert_eq!(ran.iter().map(Vec::len).collect::<Vec<_>>(), [4, 2, 2], "parallel, then the split halves");
        assert_eq!(gated, [4, 2, 2], "the parallel attempt is not gated; every solo start is");
        assert_eq!(crate::shm_cache::take_recorded_child_exit_status(), None, "recovered: forgiven on commit");

        // Several workers: the solo retry is deferred, ladder and statuses kept.
        let mut run = |_: &[String]| Ok(resource());
        let mut no_gate = |_: &[String]| -> UnitGate { panic!("not gated before the solo pass") };
        match climb_slice_ladder(&slice, Ladder::new(slice.clone()), Vec::new(), true, &mut no_gate, &mut run).unwrap() {
            LadderEnd::Deferred(l, ends) => assert_eq!((l.runs, ends.len()), (1, 1)),
            LadderEnd::Committed => panic!("deferred"),
        }

        // Terminal: stops with the child's report, nothing more runs, the ledger is kept.
        crate::shm_cache::reset_recorded_child_exit_status();
        crate::shm_cache::record_child_exit_status(kill);
        let mut runs = 0;
        let mut run = |_: &[String]| {
            runs += 1;
            Ok(UnitEnd::Failed { class: FailureClass::Correctness, status: Some(kill), detail: "(kernel) declaration type mismatch".into() })
        };
        let mut fits = |_: &[String]| UnitGate::Fits;
        let err = format!("{:#}", climb_slice_ladder(&slice, Ladder::new(slice.clone()), Vec::new(), false, &mut fits, &mut run).err().unwrap());
        assert!(err.contains("declaration type mismatch") && runs == 1, "{err}");
        assert!(crate::shm_cache::take_recorded_child_exit_status().is_some(), "a stop keeps the ledger");

        // A cancelled gate stops before starting.
        let mut parked = Ladder::new(slice.clone());
        assert!(parked.split_front_for_capacity());
        let mut cancelled = |_: &[String]| UnitGate::Cancelled;
        let mut never = |_: &[String]| -> Result<UnitEnd> { panic!("started after cancellation") };
        assert!(climb_slice_ladder(&slice, parked, Vec::new(), false, &mut cancelled, &mut never).is_err());
    }

    /// The solo-unit gate and the operator fallback (parity with the model's operator-only
    /// capacity): no spinning, unknown capacity or estimate starts, outside memory (resident and
    /// reserved) is charged, and retiring the resident lets an idle start through.
    #[test]
    fn solo_unit_gate_and_operator_fallback() {
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        use std::sync::Arc;
        let wait = std::time::Duration::from_millis(1_100);
        let none = MemoryAdmission::new(17_359);
        assert_eq!(none.gate_solo_unit(900, &|| false), UnitGate::Fits, "no probe configured");
        let reads = Arc::new(AtomicUsize::new(0));
        let r = reads.clone();
        let probed = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(move || { r.fetch_add(1, SeqCst); Some(1_000) }), wait);
        assert_eq!(probed.gate_solo_unit(800, &|| false), UnitGate::Fits);
        reads.store(0, SeqCst);
        let t0 = std::time::Instant::now();
        assert_eq!(probed.gate_solo_unit(1_200, &|| false), UnitGate::Exhausted { headroom_mb: 1_000, est_mb: 1_200 });
        assert!(t0.elapsed() >= wait);
        assert!((2..=5).contains(&reads.load(SeqCst)), "rechecked on the condvar timeout, not spinning: {}", reads.load(SeqCst));
        assert_eq!(probed.gate_solo_unit(UNKNOWN_SLICE_ESTIMATE_MB, &|| false), UnitGate::Fits, "unknown estimate");
        assert_eq!(probed.gate_solo_unit(1_200, &|| true), UnitGate::Cancelled);
        // Unknown capacity without an operator budget stays unknown.
        let unknown = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| None), wait);
        assert_eq!(unknown.gate_solo_unit(5_000, &|| false), UnitGate::Fits);
        // Operator fallback: 1000 MiB less resident 300 and reserved 200.
        let op = MemoryAdmission::new(17_359)
            .with_idle_headroom(Box::new(|| None), std::time::Duration::from_millis(50))
            .with_operator_fallback(Some(1_000));
        op.set_resident(300);
        op.reserved_mb.store(200, SeqCst);
        assert_eq!(op.gate_solo_unit(500, &|| false), UnitGate::Fits);
        assert_eq!(op.gate_solo_unit(600, &|| false), UnitGate::Exhausted { headroom_mb: 500, est_mb: 600 });
        // An idle start under the fallback: exhausted beside the resident, admitted once the
        // resident is retired (resident 0, reserved 200: 800 fits).
        assert!(matches!(op.acquire_bounded(800, &|| false, &|| {}), Acquired::Exhausted { headroom_mb: 500, .. }));
        let retire = || op.set_resident(0);
        assert!(matches!(op.acquire_bounded(800, &|| false, &retire), Acquired::Slot(_)));
        assert_eq!((op.slot_count(), op.state.lock().unwrap().in_use_mb), (0, 0), "released");
    }

    /// Director (review of `63e7ddd`): reserved memory is ours but in no counter, so it is charged
    /// against the measured headroom too (cgroup or `MemAvailable`), for an idle start and every
    /// solo unit alike; the resident process is charged only against the operator budget (the
    /// measured counters include it).
    #[test]
    fn idle_headroom_charges_reserved_on_every_source() {
        use std::sync::atomic::Ordering::SeqCst;
        let wait = std::time::Duration::from_millis(30);
        let measured = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(1_000)), wait);
        measured.set_resident(300);
        assert_eq!(measured.idle_headroom_now(), Some(1_000), "resident: already in the counters");
        measured.reserved_mb.store(300, SeqCst);
        assert_eq!(measured.idle_headroom_now(), Some(700), "reserved: in no counter");
        assert_eq!(measured.gate_solo_unit(800, &|| false), UnitGate::Exhausted { headroom_mb: 700, est_mb: 800 });
        assert!(matches!(measured.acquire_bounded(800, &|| false, &|| {}), Acquired::Exhausted { headroom_mb: 700, .. }));
        let both = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(4_096)), wait).with_operator_fallback(Some(1_000));
        both.set_resident(300);
        both.reserved_mb.store(100, SeqCst);
        assert_eq!(both.idle_headroom_now(), Some(600), "operator less resident and reserved binds");
    }

    /// The driver's capacity split: a multi-module slice whose start alone meets known exhausted
    /// headroom is re-planned by `split` and replayed in the solo pass (admitted there without a
    /// charge, its parts gated inside the run) instead of stopping the run; a slice `split`
    /// refuses (a single module) still stops it.
    #[test]
    fn driver_defers_a_capacity_split_slice_to_the_solo_pass() {
        let adm = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(500)), std::time::Duration::from_millis(20));
        let t = FakeTelemetry::new(None);
        let parked = std::sync::Mutex::new(std::collections::HashSet::new());
        let est = |i: usize| if parked.lock().unwrap().contains(&i) { 0 } else { 800 };
        let split = |i: usize| parked.lock().unwrap().insert(i);
        let runs = std::sync::Mutex::new(Vec::new());
        let run = |i: usize, _s: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            runs.lock().unwrap().push(i);
            Ok(())
        };
        let mut recorded = Vec::new();
        with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0], 1, &adm, &est, &|| {}, &split, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        assert_eq!((runs.lock().unwrap().clone(), recorded), (vec![0], vec![0]), "replayed once, in the solo pass");
        assert_eq!(adm.slot_count(), 0);
    }

    /// Two workers waiting on known exhausted capacity both get `Exhausted` within the bound: no
    /// deadlock, no slot left.
    #[test]
    fn concurrent_idle_starts_into_exhausted_capacity_never_deadlock() {
        let adm = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), std::time::Duration::from_millis(100));
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            for _ in 0..2 {
                let (adm, tx) = (&adm, tx.clone());
                s.spawn(move || {
                    let r = matches!(adm.acquire_bounded(800, &|| false, &|| {}), Acquired::Exhausted { .. });
                    let _ = tx.send(r);
                });
            }
        });
        drop(tx);
        let results: Vec<bool> = rx.iter().collect();
        assert_eq!(results, vec![true, true]);
        assert_eq!(adm.slot_count(), 0);
    }

    /// The driver stops a run whose first start meets known exhausted capacity: no child is
    /// started, nothing is recorded, every slot is released, and the error says why.
    #[test]
    fn driver_stops_instead_of_starting_into_exhausted_capacity() {
        let adm = MemoryAdmission::new(17_359).with_idle_headroom(Box::new(|| Some(0)), std::time::Duration::from_millis(20));
        let t = FakeTelemetry::new(None);
        let started = std::sync::atomic::AtomicUsize::new(0);
        let run = |_i: usize, _s: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            started.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            Ok(())
        };
        let mut recorded = Vec::new();
        let err = with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0, 1], 2, &adm, &|_| 800, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap_err();
        assert!(format!("{err:#}").contains("infeasible at this capacity"), "{err:#}");
        assert_eq!(started.load(std::sync::atomic::Ordering::SeqCst), 0);
        assert!(recorded.is_empty());
        assert_eq!(adm.slot_count(), 0);
    }

    /// What the executor's `run_child` returns for a fake child ending with wait status `raw`
    /// (exit code `c` is `c << 8`, a signal `n` is `n`), the cancellation having been delivered
    /// or not. The real [`attempt_outcome`] decides; a failing status is a rejection.
    fn fake_end(slot: &AdmissionSlot<'_>, raw: i32, delivered: bool) -> Result<()> {
        use std::os::unix::process::ExitStatusExt;
        let tok = slot.cancel_token();
        if delivered {
            tok.mark_delivered_for_test();
        }
        let out = std::process::Output { status: std::process::ExitStatus::from_raw(raw), stdout: Vec::new(), stderr: Vec::new() };
        let out = attempt_outcome(Ok(out), Some(&tok))?;
        anyhow::ensure!(out.status.success(), "kernel replay rejected `S` (status {:?})", out.status);
        Ok(())
    }

    /// A monitor over fake telemetry: virtual time advances 5 s per stall sample, one sample per
    /// 1 ms tick.
    struct FakeTelemetry {
        rss: std::sync::Mutex<std::collections::HashMap<i32, u64>>,
        utime: std::sync::Mutex<std::collections::HashMap<i32, u64>>,
        clock: std::sync::atomic::AtomicU64,
        events: std::sync::atomic::AtomicU64,
        /// `(events rise per sample, PSI full avg10)`; `None`: no pressure telemetry.
        pressure: Option<(u64, f64)>,
        /// Children's user ticks per *virtual* second (derived from the virtual clock, so
        /// progress does not depend on thread scheduling); `None`: read `utime`.
        utime_per_virtual_s: Option<u64>,
    }

    impl FakeTelemetry {
        fn new(pressure: Option<(u64, f64)>) -> Self {
            Self {
                rss: Default::default(),
                utime: Default::default(),
                clock: Default::default(),
                events: Default::default(),
                pressure,
                utime_per_virtual_s: None,
            }
        }
    }

    fn with_monitor<R>(t: &FakeTelemetry, stall_window_s: Option<u64>, f: impl FnOnce(&ReplayMonitor<'_>) -> R) -> R {
        let sample_anon = |pid: i32| t.rss.lock().unwrap().get(&pid).copied();
        let sample_utime = |pid: i32| match t.utime_per_virtual_s {
            Some(rate) => Some(t.clock.load(std::sync::atomic::Ordering::SeqCst) * rate),
            None => t.utime.lock().unwrap().get(&pid).copied(),
        };
        let pressure = || match t.pressure {
            Some((rise, psi)) => super::super::stall::Pressure {
                high_events: Some(t.events.fetch_add(rise, std::sync::atomic::Ordering::SeqCst) + rise),
                psi_full_avg10: Some(psi),
                oom_kill_pressure: Some(0),
                scope: Some(1),
            },
            None => super::super::stall::Pressure::default(),
        };
        let now_s = || t.clock.fetch_add(5, std::sync::atomic::Ordering::SeqCst) + 5;
        f(&ReplayMonitor {
            sample_anon: &sample_anon,
            sample_utime: &sample_utime,
            pressure: &pressure,
            now_s: &now_s,
            tick: std::time::Duration::from_millis(1),
            sample_every: 1,
            stall_window_s,
        })
    }

    #[test]
    fn replay_pass_completion_wakes_sleeping_monitor() {
        use std::time::{Duration, Instant};
        let adm = MemoryAdmission::new(1_000);
        let (tx, rx) = std::sync::mpsc::channel();
        let rx = std::sync::Mutex::new(rx);
        // Release the worker only once the monitor has entered its first sampling cycle.
        let pressure = || {
            let _ = tx.send(Instant::now());
            super::super::stall::Pressure::default()
        };
        let monitor = ReplayMonitor {
            sample_anon: &|_| None,
            sample_utime: &|_| None,
            pressure: &pressure,
            now_s: &|| 0,
            tick: Duration::from_secs(3),
            sample_every: 1,
            stall_window_s: Some(120),
        };
        let sampled = std::sync::OnceLock::new();
        let run = |_: usize, _: Option<AdmissionSlot<'_>>, _: &dyn Fn() -> bool| -> Result<()> {
            let at = rx.lock().unwrap().recv_timeout(Duration::from_secs(5))?;
            sampled.set(at).unwrap();
            Ok(())
        };
        drive_replay_slices(&[0], 1, &adm, &|_| 10, &|| {}, &|_| false, &run, &monitor, &mut |_| Ok(())).unwrap();
        let elapsed = sampled.get().unwrap().elapsed();
        assert!(elapsed < Duration::from_secs(2), "waited for the monitor tick: {elapsed:?}");
    }

    /// Simulated replay of the EXP-C05 Stage 1 tail through the real driver: slice 0 grows to
    /// 34,081 MiB and slice 1 to 11,876 MiB (estimates 4,799 / 4,145), beside six small slices;
    /// 4 workers, anon budget 17,359 MiB, preemption above 34,719 MiB. A fake child that sees its
    /// cancellation requested ends as the owning wait loop would: delivered and killed.
    struct Sim {
        records: Vec<usize>,
        attempts: Vec<u32>,
        ok_spans: Vec<(u64, u64)>,
    }

    fn simulate_stage1_tail(preempt_mb: u64) -> Sim {
        let peaks: Vec<u64> = [34_081u64, 11_876].into_iter().chain(std::iter::repeat_n(900, 6)).collect();
        let ests: Vec<u64> = [4_799u64, 4_145].into_iter().chain(std::iter::repeat_n(600, 6)).collect();
        let n = peaks.len();
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(preempt_mb);
        let clock = std::sync::atomic::AtomicU64::new(0);
        let t = FakeTelemetry::new(None);
        let attempts = std::sync::Mutex::new(vec![0u32; n]);
        let ok_spans = std::sync::Mutex::new(vec![(0u64, 0u64); n]);
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _failed: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.expect("admitted");
            let attempt = {
                let mut a = attempts.lock().unwrap();
                a[idx] += 1;
                a[idx]
            };
            let pid = (idx as i32 + 1) * 10 + attempt as i32;
            slot.set_pid(Some(pid));
            let start = clock.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            const STEPS: u64 = 100;
            for k in 1..=STEPS {
                t.rss.lock().unwrap().insert(pid, peaks[idx] * k / STEPS);
                std::thread::sleep(std::time::Duration::from_millis(2));
                if slot.cancel_token().requested() {
                    t.rss.lock().unwrap().remove(&pid);
                    slot.set_pid(None);
                    return fake_end(&slot, libc::SIGKILL, true);
                }
            }
            t.rss.lock().unwrap().remove(&pid);
            slot.set_pid(None);
            fake_end(&slot, 0, false)?;
            ok_spans.lock().unwrap()[idx] = (start, clock.fetch_add(1, std::sync::atomic::Ordering::SeqCst));
            Ok(())
        };
        let mut records = Vec::new();
        let order: Vec<usize> = (0..n).collect();
        with_monitor(&t, None, |m| {
            drive_replay_slices(&order, 4, &adm, &|i| ests[i], &|| {}, &|_| false, &run, m, &mut |idx| {
                records.push(idx);
                Ok(())
            })
        })
        .unwrap();
        Sim { records, attempts: attempts.into_inner().unwrap(), ok_spans: ok_spans.into_inner().unwrap() }
    }

    fn overlap(a: (u64, u64), b: (u64, u64)) -> bool {
        a.0 < b.1 && b.0 < a.1
    }

    /// D05-01 on the Stage 1 tail, preemption enabled explicitly. Every slice is recorded exactly
    /// once, only from a successful attempt; the 34,081 MiB anchor is never cancelled; its
    /// 11,876 MiB sibling is, and replays after the parallel phase, so the two never complete side
    /// by side; no slice runs more than twice. Without preemption the two heavy slices run side
    /// by side to their peaks: the simulation has no memory ceiling, so there they complete. On the
    /// VM the same co-residence pinned the job scope at `memory.high` and stalled; that is what
    /// the stall stop below addresses.
    #[test]
    fn driver_replays_the_stage1_tail_without_coresident_peaks() {
        let with = simulate_stage1_tail(34_719);
        let mut recorded = with.records.clone();
        recorded.sort_unstable();
        assert_eq!(recorded, (0..8).collect::<Vec<_>>(), "every slice recorded exactly once");
        assert_eq!(with.attempts[0], 1, "the anchor is never cancelled");
        assert_eq!(with.attempts[1], 2, "the sibling is cancelled and replayed again");
        assert!(with.attempts.iter().all(|&a| (1..=2).contains(&a)), "{:?}", with.attempts);
        assert!(!overlap(with.ok_spans[0], with.ok_spans[1]), "the heavy slices never complete side by side");
        let pos = |i: usize| with.records.iter().position(|&r| r == i).unwrap();
        let (once, twice): (Vec<usize>, Vec<usize>) = (0..8).partition(|&i| with.attempts[i] == 1);
        assert!(once.iter().all(|&a| twice.iter().all(|&b| pos(a) < pos(b))), "{:?} {:?}", with.records, with.attempts);
        let without = simulate_stage1_tail(0);
        assert!(without.attempts.iter().all(|&a| a == 1));
        assert!(overlap(without.ok_spans[0], without.ok_spans[1]), "co-resident peaks (no ceiling in the simulation)");
    }

    /// A rejection that raced a requested (even delivered) cancellation is the slice's verdict:
    /// the run fails with it, the slice is not replayed, and nothing is recorded for it.
    #[test]
    fn driver_preserves_a_rejection_that_raced_a_cancellation() {
        let adm = MemoryAdmission::new(17_359).with_preemption_mb(34_719);
        let t = FakeTelemetry::new(None);
        let attempts = std::sync::Mutex::new(vec![0u32; 2]);
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            attempts.lock().unwrap()[idx] += 1;
            let pid = idx as i32 + 1;
            slot.set_pid(Some(pid));
            for k in 1..=2_000u64 {
                t.rss.lock().unwrap().insert(pid, if idx == 0 { 34_081 } else { 11_876 } * k.min(50) / 50);
                std::thread::sleep(std::time::Duration::from_millis(1));
                if idx == 1 && slot.cancel_token().requested() {
                    // The child exited with a real rejection before the signal landed.
                    return fake_end(&slot, 1 << 8, true);
                }
                if idx == 0 && k > 200 {
                    break;
                }
            }
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        let err = with_monitor(&t, None, |m| {
            drive_replay_slices(&[0, 1], 2, &adm, &|i| [4_799, 4_145][i], &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap_err();
        assert!(format!("{err:#}").contains("rejected"), "{err:#}");
        assert!(!err.is::<ReplayPreempted>());
        assert_eq!(attempts.lock().unwrap()[1], 1, "never replayed");
        assert!(!recorded.contains(&1));
        assert_eq!(adm.slot_count(), 0);
    }

    /// The stall stop (default on): sustained effective ancestor pressure without progress stops
    /// the run, a single child included. The stall error wins, the child is cancelled through its
    /// owning wait loop, nothing is retried or recorded, and every slot is released.
    #[test]
    fn stall_stop_cancels_a_single_stalled_child() {
        for workers in [1usize, 3] {
            let adm = MemoryAdmission::new(17_359);
            let t = FakeTelemetry::new(Some((7, 60.0)));
            let attempts = std::sync::atomic::AtomicU32::new(0);
            let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
                let slot = slot.unwrap();
                attempts.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let pid = idx as i32 + 1;
                slot.set_pid(Some(pid));
                t.utime.lock().unwrap().insert(pid, 100);
                for _ in 0..10_000 {
                    if slot.cancel_token().requested() {
                        slot.set_pid(None);
                        return fake_end(&slot, libc::SIGKILL, true);
                    }
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                anyhow::bail!("test child never cancelled")
            };
            let order: Vec<usize> = (0..workers).collect();
            let mut recorded = Vec::new();
            let err = with_monitor(&t, Some(120), |m| {
                drive_replay_slices(&order, workers, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                    recorded.push(i);
                    Ok(())
                })
            })
            .unwrap_err();
            assert!(format!("{err:#}").contains("kernel replay stalled"), "{err:#}");
            assert!(format!("{err:#}").contains(&format!("{workers} child(ren)")), "{err:#}");
            assert_eq!(attempts.load(std::sync::atomic::Ordering::SeqCst) as usize, workers, "nothing retried");
            assert!(recorded.is_empty());
            assert_eq!(adm.slot_count(), 0);
        }
    }

    /// Controls: slow but healthy work is never stopped. Each case runs a long child without a
    /// completion:
    /// - no pressure;
    /// - sustained pressure while user CPU advances;
    /// - no pressure telemetry at all (undiagnosable).
    #[test]
    fn stall_stop_leaves_slow_healthy_work_alone() {
        // (pressure, user ticks per virtual second): 50/s is half a CPU, above the 10% floor.
        for (pressure, user_rate) in [(Some((0, 0.0)), None), (Some((7, 60.0)), Some(50u64)), (None, None)] {
            let adm = MemoryAdmission::new(17_359);
            let mut t = FakeTelemetry::new(pressure);
            t.utime_per_virtual_s = user_rate;
            let t = t;
            let run = |_idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
                let slot = slot.unwrap();
                slot.set_pid(Some(1));
                for _ in 0..600u64 {
                    anyhow::ensure!(!slot.cancel_token().requested(), "cancelled healthy work");
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                slot.set_pid(None);
                fake_end(&slot, 0, false)
            };
            let mut recorded = Vec::new();
            with_monitor(&t, Some(120), |m| {
                drive_replay_slices(&[0], 1, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                    recorded.push(i);
                    Ok(())
                })
            })
            .unwrap_or_else(|e| panic!("{pressure:?}: {e:#}"));
            assert_eq!(recorded, vec![0]);
            assert!(t.clock.load(std::sync::atomic::Ordering::SeqCst) > 1_000, "well past the window in virtual time");
        }
    }

    /// The Director's probe (3) on the real driver: sustained effective pressure while the
    /// children's user CPU cannot be read is not a stall. Unknown progress is not zero progress,
    /// so the run is never stopped (it is undiagnosable, bounded by the replay timeout) and the
    /// slow child completes and is recorded.
    #[test]
    fn stall_stop_needs_cpu_evidence() {
        let adm = MemoryAdmission::new(17_359);
        let t = FakeTelemetry::new(Some((7, 60.0)));
        let run = |_idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            slot.set_pid(Some(1));
            // No `utime` entry: the sampler cannot read this child's CPU.
            for _ in 0..400 {
                anyhow::ensure!(!slot.cancel_token().requested(), "cancelled without CPU evidence");
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            slot.set_pid(None);
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0], 1, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        assert_eq!(recorded, vec![0]);
        assert!(t.clock.load(std::sync::atomic::Ordering::SeqCst) > 600, "several windows of sustained pressure passed");
    }

    /// Telemetry lost after good samples, on the real driver, paced by the virtual clock.
    /// - Phase 1: CPU readable and flat until 75 s, under sustained pressure.
    /// - Phase 2: the pid changes and nothing is readable until 150 s (a gap).
    /// - Phase 3: the new pid is readable and flat until 225 s; then the child completes.
    ///
    /// No complete stretch reaches the 120 s window, so the run is never stopped. The `f8df332`
    /// latch reused stale cumulative ticks across the gap and would have stopped it.
    #[test]
    fn stall_stop_survives_telemetry_loss_after_good_samples() {
        let adm = MemoryAdmission::new(17_359);
        let t = FakeTelemetry::new(Some((7, 60.0)));
        let now = || t.clock.load(std::sync::atomic::Ordering::SeqCst);
        let wait_until = |s: u64, slot: &AdmissionSlot<'_>| -> Result<()> {
            for _ in 0..20_000 {
                anyhow::ensure!(!slot.cancel_token().requested(), "stopped healthy work at {} s", now());
                if now() >= s {
                    return Ok(());
                }
                std::thread::sleep(std::time::Duration::from_micros(200));
            }
            anyhow::bail!("virtual clock did not reach {s}")
        };
        let run = |_idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            slot.set_pid(Some(1));
            t.utime.lock().unwrap().insert(1, 500);
            wait_until(75, &slot)?;
            t.utime.lock().unwrap().remove(&1);
            slot.set_pid(Some(2));
            wait_until(150, &slot)?;
            t.utime.lock().unwrap().insert(2, 40);
            wait_until(225, &slot)?;
            slot.set_pid(None);
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0], 1, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        assert_eq!(recorded, vec![0]);
    }

    /// The real driver with a long stretch of no live child: the slot is admitted but its child
    /// has not spawned (a reservation), under sustained pressure, for well past the window. Then
    /// the child runs briefly (shorter than a window) and completes. The idle stretch counts for
    /// nothing, so the run is never stopped.
    #[test]
    fn stall_stop_ignores_periods_without_live_children() {
        let adm = MemoryAdmission::new(17_359);
        let t = FakeTelemetry::new(Some((7, 60.0)));
        let now = || t.clock.load(std::sync::atomic::Ordering::SeqCst);
        let run = |_idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            for _ in 0..20_000 {
                anyhow::ensure!(!slot.cancel_token().requested(), "stopped at {} s", now());
                if now() >= 300 {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_micros(200));
            }
            slot.set_pid(Some(1));
            t.utime.lock().unwrap().insert(1, 0);
            for _ in 0..20_000 {
                anyhow::ensure!(!slot.cancel_token().requested(), "stopped a live child at {} s", now());
                if now() >= 380 {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_micros(200));
            }
            slot.set_pid(None);
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&[0], 1, &adm, &|_| 1_000, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        assert_eq!(recorded, vec![0]);
    }

    /// Correctness failure during cancellation (real driver, real threads, preemption on): no
    /// deadlock (10 s watchdog), the rejection is the error, every slot is released, only
    /// successful attempts are recorded, and no cancelled slice replays after the failure.
    #[test]
    fn driver_concurrent_cancellation_has_no_deadlock_and_no_stale_rows() {
        for round in 0..5 {
            let (tx, rx) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let adm = MemoryAdmission::new(10_000).with_preemption_mb(20_000);
                let t = FakeTelemetry::new(None);
                let succeeded: std::sync::Mutex<Vec<usize>> = Default::default();
                let cancelled: std::sync::Mutex<Vec<usize>> = Default::default();
                let attempts = std::sync::atomic::AtomicI32::new(0);
                let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
                    let slot = slot.expect("admitted");
                    let pid = 100 + attempts.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    slot.set_pid(Some(pid));
                    let peak: u64 = if idx < 2 { 12_000 } else { 500 };
                    for k in 1..=40u64 {
                        t.rss.lock().unwrap().insert(pid, peak * k / 40);
                        std::thread::sleep(std::time::Duration::from_millis(1));
                        if idx == 2 && k == 10 + round {
                            t.rss.lock().unwrap().remove(&pid);
                            return fake_end(&slot, 1 << 8, false);
                        }
                        if slot.cancel_token().requested() {
                            t.rss.lock().unwrap().remove(&pid);
                            slot.set_pid(None);
                            cancelled.lock().unwrap().push(idx);
                            return fake_end(&slot, libc::SIGKILL, true);
                        }
                    }
                    t.rss.lock().unwrap().remove(&pid);
                    slot.set_pid(None);
                    fake_end(&slot, 0, false)?;
                    succeeded.lock().unwrap().push(idx);
                    Ok(())
                };
                let order: Vec<usize> = (0..6).collect();
                let mut recorded = Vec::new();
                let res = with_monitor(&t, Some(120), |m| {
                    drive_replay_slices(&order, 4, &adm, &|i| if i < 2 { 4_000 } else { 400 }, &|| {}, &|_| false, &run, m, &mut |i| {
                        recorded.push(i);
                        Ok(())
                    })
                });
                let _ = tx.send((
                    res.map_err(|e| format!("{e:#}")),
                    recorded,
                    succeeded.into_inner().unwrap(),
                    cancelled.into_inner().unwrap(),
                    adm.slot_count(),
                ));
            });
            let (res, recorded, succeeded, cancelled, slots) =
                rx.recv_timeout(std::time::Duration::from_secs(10)).expect("driver deadlocked");
            assert!(res.unwrap_err().contains("rejected `S`"), "round {round}");
            assert_eq!(slots, 0, "every slot released");
            assert!(!recorded.contains(&2), "the rejected slice has no authority");
            assert!(recorded.iter().all(|i| succeeded.contains(i)), "only successful attempts: {recorded:?} {succeeded:?}");
            for c in &cancelled {
                assert!(!succeeded.contains(c), "a cancelled slice never re-ran after the failure");
                assert!(!recorded.contains(c), "no stale row for a cancelled attempt");
            }
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn rejection_before_owned_sigkill_is_terminal() {
        use std::os::unix::process::ExitStatusExt;
        // The child's SIGKILL lands in the process-global failed-child ledger: serialize with
        // the tests that read it.
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let marker = std::env::temp_dir().join(format!("replay-rejection-{}-{}", std::process::id(), next_tmp_id()));
        let mut cmd = Command::new("sh");
        cmd.args(["-c", r#"echo 'kernel exception: declaration type mismatch' >&2; : > "$1"; exec sleep 15"#, "child"]).arg(&marker);
        let token = crate::module_builder::ChildCancel::default();
        let out = crate::module_builder::run_command_with_timeout_pinned_fd_observed(
            &mut cmd, std::time::Duration::from_secs(8), false, None,
            &|_| {
                for _ in 0..500 {
                    if marker.exists() { break; }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                token.request();
            }, Some(&token),
        ).unwrap();
        std::fs::remove_file(marker).unwrap();
        assert!(token.delivered());
        assert_eq!(out.status.signal(), Some(libc::SIGKILL));
        assert!(String::from_utf8_lossy(&out.stderr).contains("kernel exception"));
        if let Err(e) = attempt_outcome(Ok(out), Some(&token)) {
            assert!(!e.is::<ReplayPreempted>(), "kernel rejection was forgiven as preemption");
        }
    }

    /// Controls for `rejection_before_owned_sigkill_is_terminal` (Director review of `5c45d6c`),
    /// on real children through the owning wait loop: a child reports a kernel rejection on
    /// stderr, then our owned cancellation kills it.
    /// - classifier: the end is `Correctness` (the rejection stands before the owned kill);
    /// - ledger: the attempt is the child's own failure, not a cancellation, and its `SIGKILL`
    ///   stays recorded (never forgiven);
    /// - terminal: the replay ladder stops on it after that one run, with no retry;
    /// - non-vacuous: the same child without the rejection, under the same owned kill, is a
    ///   cancellation (`ReplayPreempted`) whose status is forgiven.
    #[cfg(target_os = "linux")]
    #[test]
    fn rejection_before_owned_sigkill_controls() {
        use std::os::unix::process::ExitStatusExt;
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let run = |line: &str| {
            let marker = std::env::temp_dir().join(format!("replay-rejection-ctl-{}-{}", std::process::id(), next_tmp_id()));
            let mut cmd = Command::new("sh");
            cmd.args(["-c", r#"echo "$2" >&2; : > "$1"; exec sleep 15"#, "child"]).arg(&marker).arg(line);
            let token = crate::module_builder::ChildCancel::default();
            let out = crate::module_builder::run_command_with_timeout_pinned_fd_observed(
                &mut cmd,
                std::time::Duration::from_secs(8),
                false,
                None,
                &|_| {
                    for _ in 0..500 {
                        if marker.exists() {
                            break;
                        }
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    token.request();
                },
                Some(&token),
            )
            .unwrap();
            let _ = std::fs::remove_file(&marker);
            assert!(token.delivered());
            assert_eq!(out.status.signal(), Some(libc::SIGKILL));
            (out, token)
        };
        use super::super::recovery::{classify, ChildEnd, FailureClass, Ladder, OomEvidence, Step};

        // The rejection, then our owned kill.
        crate::shm_cache::reset_recorded_child_exit_status();
        let (out, token) = run("kernel exception: declaration type mismatch");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let class = classify(ChildEnd::of(&out.status), token.delivered(), OomEvidence::for_attempt(None), true, &stderr);
        assert_eq!(class, Some(FailureClass::Correctness), "classifier: the rejection stands");
        let kept = attempt_outcome(Ok(out), Some(&token)).expect("the child's own failure, not a cancellation");
        assert_eq!(kept.status.signal(), Some(libc::SIGKILL));
        assert_eq!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.signal()),
            Some(libc::SIGKILL),
            "ledger: the rejected child's SIGKILL is never forgiven"
        );
        let mut ladder = Ladder::new(vec!["A".into(), "B".into()]);
        ladder.started();
        ladder.on_failure(class.unwrap(), "rejection");
        assert!(matches!(ladder.next(), Step::Fail(_)), "terminal: no retry");
        assert_eq!(ladder.runs, 1);

        // Control: no rejection, the same owned kill: a cancellation, forgiven.
        crate::shm_cache::reset_recorded_child_exit_status();
        let (out, token) = run("still replaying");
        let err = attempt_outcome(Ok(out), Some(&token)).expect_err("an owned kill of a clean child is a cancellation");
        assert!(err.is::<ReplayPreempted>());
        assert_eq!(crate::shm_cache::take_recorded_child_exit_status(), None, "the cancelled child's status is forgiven");
    }

    /// The owning wait loop, on real processes:
    /// - a requested cancellation is delivered to the unreaped child, the child dies of `SIGKILL`,
    ///   and the attempt is cancelled. The child is reaped before the runner returns, and the slot
    ///   is released only afterwards;
    /// - a failed delivery leaves the child's actual (successful) result;
    /// - an I/O error stays an error;
    /// - a `SIGKILL` we did not deliver, or a rejection after a delivered request, stays a failure;
    /// - racing a request against a fast exit never turns a real exit into a cancellation.
    #[cfg(target_os = "linux")]
    #[test]
    fn owning_wait_loop_cancels_only_what_it_killed() {
        use std::os::unix::process::ExitStatusExt;
        let run = |script: &str, cancel: &crate::module_builder::ChildCancel, request_on_spawn: bool, slot: Option<&AdmissionSlot<'_>>| {
            let mut cmd = Command::new("sh");
            cmd.args(["-c", script]);
            crate::module_builder::run_command_with_timeout_pinned_fd_observed(
                &mut cmd,
                std::time::Duration::from_secs(20),
                false,
                None,
                &|pid| {
                    if let Some(s) = slot {
                        s.set_pid(i32::try_from(pid).ok());
                    }
                    if request_on_spawn {
                        cancel.request();
                    }
                },
                Some(cancel),
            )
        };
        // Delivered and observed: cancelled; reaped before return; slot released after.
        let adm = MemoryAdmission::new(1_000);
        let slot = adm.acquire(10, &|| false).unwrap();
        let tok = slot.cancel_token();
        let out = run("sleep 30; true", &tok, true, Some(&slot));
        let pid = adm.live_children()[0].1;
        let status = out.as_ref().unwrap().status;
        assert_eq!(status.signal(), Some(libc::SIGKILL));
        assert!(tok.delivered());
        assert!(attempt_outcome(out, Some(&tok)).unwrap_err().is::<ReplayPreempted>());
        // SAFETY: non-blocking wait on our own (already reaped) child.
        let rc = unsafe { libc::waitpid(pid, std::ptr::null_mut(), libc::WNOHANG) };
        assert_eq!((rc, std::io::Error::last_os_error().raw_os_error()), (-1, Some(libc::ECHILD)), "reaped before return");
        assert_eq!(adm.slot_count(), 1, "the slot is still held after the reap");
        drop(slot);
        assert_eq!(adm.slot_count(), 0, "released only afterwards");

        // Failed delivery: the child's own result stands.
        let tok = crate::module_builder::ChildCancel::default();
        tok.fail_delivery_for_test();
        let out = run("sleep 0.2; exit 0", &tok, true, None);
        assert!(!tok.delivered());
        assert!(attempt_outcome(out, Some(&tok)).unwrap().status.success());

        // An I/O error (spawn failure) stays an error.
        let tok = crate::module_builder::ChildCancel::default();
        tok.request();
        let mut cmd = Command::new("/nonexistent/turbo-lean-replay-child");
        let out = crate::module_builder::run_command_with_timeout_pinned_fd_observed(&mut cmd, std::time::Duration::from_secs(5), false, None, &|_| {}, Some(&tok));
        let err = attempt_outcome(out, Some(&tok)).unwrap_err();
        assert!(!err.is::<ReplayPreempted>(), "{err:#}");

        // A SIGKILL we did not deliver (an OOM kill) and a rejection after a delivered request
        // both stay failures.
        let synthetic = |raw: i32| Ok(std::process::Output { status: std::process::ExitStatus::from_raw(raw), stdout: Vec::new(), stderr: Vec::new() });
        let tok = crate::module_builder::ChildCancel::default();
        tok.request();
        assert_eq!(attempt_outcome(synthetic(libc::SIGKILL), Some(&tok)).unwrap().status.signal(), Some(libc::SIGKILL));
        tok.mark_delivered_for_test();
        assert_eq!(attempt_outcome(synthetic(3 << 8), Some(&tok)).unwrap().status.code(), Some(3));

        // Race a request against a fast real rejection: either the rejection stands, or the
        // child really died of our delivered SIGKILL; never a real exit turned into a cancel.
        let (mut stood, mut killed) = (0, 0);
        for i in 0..30u64 {
            let tok = std::sync::Arc::new(crate::module_builder::ChildCancel::default());
            let t2 = tok.clone();
            let h = std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_micros(i * 150));
                t2.request();
            });
            let out = run("echo rejected >&2; exit 3", &tok, false, None).unwrap();
            h.join().unwrap();
            let status = out.status;
            match attempt_outcome(Ok(out), Some(&tok)) {
                Err(e) => {
                    assert!(e.is::<ReplayPreempted>());
                    assert!(tok.delivered() && status.signal() == Some(libc::SIGKILL));
                    killed += 1;
                }
                Ok(o) => {
                    assert_eq!(o.status.code(), Some(3), "the real rejection stands");
                    stood += 1;
                }
            }
        }
        assert_eq!(stood + killed, 30);
    }

    #[test]
    #[cfg(unix)]
    fn director_invalid_reply_with_allocation() {
        use std::os::unix::process::ExitStatusExt;
        let mods = ["A".to_string(), "B".to_string()];
        let mut bad = Vec::new();
        for line in ["garbage", r#"{"ok":false,"violations":["reject"]"#, r#"{"ok":"bad","violations":["reject"]}"#] {
            let out = std::process::Output {
                status: std::process::ExitStatus::from_raw(1 << 8),
                stdout: line.as_bytes().to_vec(),
                stderr: b"std::bad_alloc".to_vec(),
            };
            if !matches!(classify_audit_attempt(Ok(out), &mods, None), AuditAttempt::Terminal(_)) {
                bad.push(line);
            }
        }
        assert!(bad.is_empty(), "invalid replies retried: {bad:?}");
    }

    #[test]
    #[cfg(unix)]
    fn director_strict_incompatible() {
        use std::os::unix::process::ExitStatusExt;
        let mods = ["A".to_string(), "B".to_string()];
        let mut bad = Vec::new();
        for field in [r#""constant":"x","extra":0"#, r#""constant":"x","constant":"y""#, r#""constant":"X""#] {
            let mut stdout = format!(r#"{{"slice_incompatible":{{"first":"A","second":"B",{field}}}}}"#).into_bytes();
            for byte in &mut stdout { if *byte == b'X' { *byte = 255; } }
            let out = std::process::Output { status: std::process::ExitStatus::from_raw(3 << 8), stdout, stderr: vec![] };
            if replay_slice_incompatibility(&out, &mods).is_some() { bad.push(field); }
        }
        assert!(bad.is_empty(), "invalid isolation reasons accepted: {bad:?}");
    }

    /// The typed batch-only incompatibility is accepted only in its exact form.
    #[cfg(unix)]
    #[test]
    fn replay_slice_incompatibility_is_typed_and_narrow() {
        use std::os::unix::process::ExitStatusExt;
        let out = |code: i32, stdout: &str, stderr: &str| std::process::Output {
            status: std::process::ExitStatus::from_raw(code << 8),
            stdout: stdout.as_bytes().to_vec(),
            stderr: stderr.as_bytes().to_vec(),
        };
        let slice = ["App.MainA".to_string(), "App.MainB".to_string()];
        let line = r#"{"slice_incompatible":{"first":"App.MainA","second":"App.MainB","constant":"main"}}"#;
        assert_eq!(
            replay_slice_incompatibility(&out(3, line, ""), &slice),
            Some(("App.MainA".into(), "App.MainB".into(), "main".into()))
        );
        for (code, stdout, stderr, why) in [
            (1, line, "", "wrong exit code"),
            (3, line, "(kernel) declaration type mismatch", "a rejection marker"),
            (3, &format!("{line}\nmore"), "", "extra output"),
            (3, r#"{"slice_incompatible":{"first":"App.MainA","second":"App.Other","constant":"main"}}"#, "", "a module outside the slice"),
            (3, r#"{"slice_incompatible":{"first":"App.MainA","second":"App.MainA","constant":"main"}}"#, "", "the same module twice"),
            (3, r#"{"slice_incompatible":{"first":"App.MainA","second":"App.MainB","constant":"main"},"ok":true}"#, "", "extra keys"),
            (3, "App.MainB redeclares closure constant main", "", "untyped text"),
        ] {
            assert_eq!(replay_slice_incompatibility(&out(code, stdout, stderr), &slice), None, "{why}");
        }
    }

    /// Director review of `d5c68c3`: serde accepts positional arrays for derived structs, so the
    /// reply must be a JSON object at both levels (`c05-d5c6-object.patch`).
    #[cfg(unix)]
    #[test]
    fn director_incompatible_requires_objects() {
        use std::os::unix::process::ExitStatusExt;
        let mut accepted = Vec::new();
        for reply in [
            r#"[{"first":"A","second":"B","constant":"c"}]"#,
            r#"{"slice_incompatible":["A","B","c"]}"#,
            r#"[["A","B","c"]]"#,
        ] {
            let out = std::process::Output { status: std::process::ExitStatus::from_raw(3 << 8), stdout: reply.as_bytes().to_vec(), stderr: Vec::new() };
            if replay_slice_incompatibility(&out, &["A".into(),"B".into()]).is_some() { accepted.push(reply); }
        }
        assert!(accepted.is_empty(), "unexpected accepted arrays: {accepted:?}");
    }


    /// Director pre-review: the typed `slice_incompatible` reply is exact on the raw stdout bytes.
    /// Unknown fields at either level (scalar or nested), duplicate fields at either level,
    /// invalid UTF-8 (in a key, a value, outside strings, on another line), trailing data, a
    /// second line, a missing field and a wrong type are all rejected; the exact form, with blank
    /// or CRLF lines around it, is accepted.
    #[cfg(unix)]
    #[test]
    fn slice_incompatible_reply_is_exact_on_raw_bytes() {
        use std::os::unix::process::ExitStatusExt;
        let slice = ["A".to_string(), "B".to_string()];
        let out = |stdout: Vec<u8>| std::process::Output { status: std::process::ExitStatus::from_raw(3 << 8), stdout, stderr: Vec::new() };
        let inner = r#""first":"A","second":"B","constant":"c""#;
        let exact = format!(r#"{{"slice_incompatible":{{{inner}}}}}"#);
        assert!(replay_slice_incompatibility(&out(exact.clone().into_bytes()), &slice).is_some());
        assert!(replay_slice_incompatibility(&out(format!("\n  \r\n{exact}\r\n\n").into_bytes()), &slice).is_some());
        let bad_utf8 = |s: &str, at: &str| {
            let mut b = s.as_bytes().to_vec();
            let i = s.find(at).unwrap();
            b[i] = 0xff;
            b
        };
        let cases: Vec<(&str, Vec<u8>)> = vec![
            ("outer unknown scalar", format!(r#"{{"slice_incompatible":{{{inner}}},"x":1}}"#).into_bytes()),
            ("outer unknown nested", format!(r#"{{"slice_incompatible":{{{inner}}},"x":{{"y":[1]}}}}"#).into_bytes()),
            ("inner unknown scalar", format!(r#"{{"slice_incompatible":{{{inner},"x":0}}}}"#).into_bytes()),
            ("inner unknown nested", format!(r#"{{"slice_incompatible":{{{inner},"x":{{"y":{{"z":1}}}}}}}}"#).into_bytes()),
            ("inner duplicate", format!(r#"{{"slice_incompatible":{{{inner},"constant":"d"}}}}"#).into_bytes()),
            ("outer duplicate", format!(r#"{{"slice_incompatible":{{{inner}}},"slice_incompatible":{{{inner}}}}}"#).into_bytes()),
            ("invalid UTF-8 in a value", bad_utf8(&exact, "c\"}")),
            ("invalid UTF-8 in a key", bad_utf8(&exact, "constant")),
            ("invalid byte outside strings", bad_utf8(&exact, ":{")),
            ("invalid UTF-8 on another line", [exact.as_bytes(), b"\n\xff"].concat()),
            ("trailing data", format!("{exact} x").into_bytes()),
            ("second line", format!("{exact}\n{exact}").into_bytes()),
            ("missing field", r#"{"slice_incompatible":{"first":"A","second":"B"}}"#.as_bytes().to_vec()),
            ("wrong type", r#"{"slice_incompatible":{"first":"A","second":"B","constant":1}}"#.as_bytes().to_vec()),
        ];
        for (why, stdout) in cases {
            assert_eq!(replay_slice_incompatibility(&out(stdout), &slice), None, "{why}");
        }
    }

    /// Director pre-review: an audit child's resource fallback needs empty or whitespace-only
    /// stdout. Garbage, truncated JSON, a schema-invalid or unknown-shaped reply, a preamble line
    /// or invalid UTF-8 on stdout, with `std::bad_alloc` on stderr and exit 1, is terminal (never
    /// retried). Controls: blank or whitespace stdout with the same allocation failure is
    /// `Resource`; a rejection beside the allocation marker is terminal; a valid reply passes.
    #[cfg(unix)]
    #[test]
    fn audit_resource_fallback_requires_blank_stdout() {
        use std::os::unix::process::ExitStatusExt;
        let mods = ["A".to_string(), "B".to_string()];
        let alloc = b"terminate called after throwing an instance of 'std::bad_alloc'".to_vec();
        let out = |code: i32, stdout: &[u8], stderr: &[u8]| std::process::Output {
            status: std::process::ExitStatus::from_raw(code << 8),
            stdout: stdout.to_vec(),
            stderr: stderr.to_vec(),
        };
        for (why, stdout) in [
            ("garbage", &b"garbage"[..]),
            ("truncated JSON", br#"{"ok":false,"violations":["reject"]"#),
            ("schema-invalid", br#"{"ok":"bad","violations":["reject"]}"#),
            ("unknown shape", br#"{"x":1}"#),
            ("preamble line", b"starting audit\n\n"),
            ("invalid UTF-8", b"\xff\xfe"),
        ] {
            assert!(
                matches!(classify_audit_attempt(Ok(out(1, stdout, &alloc)), &mods, None), AuditAttempt::Terminal(_)),
                "{why} + bad_alloc must not be retried"
            );
        }
        for blank in [&b""[..], b"  \n\t\r\n"] {
            assert!(matches!(classify_audit_attempt(Ok(out(1, blank, &alloc)), &mods, None), AuditAttempt::Resource(_)));
        }
        let rejected = [b"(kernel) declaration type mismatch\n".to_vec(), alloc.clone()].concat();
        assert!(matches!(classify_audit_attempt(Ok(out(1, b"", &rejected)), &mods, None), AuditAttempt::Terminal(_)));
        let ok = br#"{"ok":true,"audited":["A","B"],"violations":[]}"#;
        assert!(matches!(classify_audit_attempt(Ok(out(0, ok, b"")), &mods, None), AuditAttempt::Pass));
    }

    /// The actual wait path (Director, on `6132bc7`).
    /// - A real child prints an explicit rejection, then our owning wait loop delivers its
    ///   cancellation (`SIGKILL`). `attempt_outcome` keeps the failure (not a cancellation),
    ///   the `SIGKILL` stays in the failed-child ledger (not forgiven), and the class is
    ///   `Correctness`: never retried.
    /// - A foreign `SIGKILL` (not ours) with no attempt-private OOM evidence (production has none)
    ///   is `Unexplained`, with the ledger kept: never retried.
    #[cfg(target_os = "linux")]
    #[test]
    fn wait_path_keeps_rejections_and_unexplained_kills_in_the_ledger_and_never_retries() {
        use super::super::recovery::{classify, ChildEnd, FailureClass, OomEvidence};
        use std::os::unix::process::ExitStatusExt;
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let run = |script: &str, cancel: &crate::module_builder::ChildCancel, kill_after: Option<std::time::Duration>| {
            let mut cmd = Command::new("sh");
            cmd.args(["-c", script, "--kernel-replay-closure", "M"]);
            let pid = std::sync::Mutex::new(None::<i32>);
            std::thread::scope(|s| {
                s.spawn(|| {
                    std::thread::sleep(std::time::Duration::from_millis(400));
                    match kill_after {
                        // Ours: through the owning wait loop.
                        None => cancel.request(),
                        // Foreign: someone else's SIGKILL to the child.
                        Some(_) => {
                            if let Some(p) = *pid.lock().unwrap() {
                                // SAFETY: a test signal to our own child process.
                                unsafe {
                                    libc::kill(p, libc::SIGKILL);
                                }
                            }
                        }
                    }
                });
                crate::module_builder::run_command_with_timeout_pinned_fd_observed(
                    &mut cmd,
                    std::time::Duration::from_secs(20),
                    false,
                    None,
                    &|p| *pid.lock().unwrap() = i32::try_from(p).ok(),
                    Some(cancel),
                )
            })
        };
        // 1. Rejection printed, then our delivered kill.
        crate::shm_cache::reset_recorded_child_exit_status();
        let tok = crate::module_builder::ChildCancel::default();
        let out = run("echo 'kernel exception: declaration type mismatch' >&2; sleep 30", &tok, None);
        assert!(tok.delivered());
        let out = attempt_outcome(out, Some(&tok)).expect("a rejection is not a cancellation");
        assert_eq!(out.status.signal(), Some(libc::SIGKILL));
        assert_eq!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.signal()),
            Some(libc::SIGKILL),
            "the failed child stays in the ledger"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            classify(ChildEnd::of(&out.status), tok.delivered(), OomEvidence::for_attempt(None), true, &stderr),
            Some(FailureClass::Correctness),
            "explicit rejection wins over the delivered SIGKILL: never retried"
        );
        // 2. A foreign SIGKILL, no attempt-private OOM evidence.
        crate::shm_cache::reset_recorded_child_exit_status();
        let tok = crate::module_builder::ChildCancel::default();
        let out = run("sleep 30", &tok, Some(std::time::Duration::ZERO));
        assert!(!tok.delivered());
        let out = attempt_outcome(out, Some(&tok)).expect("not ours: not a cancellation");
        assert_eq!(out.status.signal(), Some(libc::SIGKILL));
        assert_eq!(crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.signal()), Some(libc::SIGKILL));
        assert_eq!(
            classify(ChildEnd::of(&out.status), false, OomEvidence::for_attempt(None), true, ""),
            Some(FailureClass::Unexplained),
            "an unattributable kill is never a resource failure"
        );
        crate::shm_cache::reset_recorded_child_exit_status();
    }

    /// A delivered cancellation does not hide a rejection the child had already reported: with a
    /// rejection marker on stderr, the SIGKILLed attempt is a failure (classified Correctness, never
    /// retried), not a cancellation to replay.
    #[cfg(unix)]
    #[test]
    fn attempt_outcome_preserves_a_rejection_before_a_delivered_kill() {
        use std::os::unix::process::ExitStatusExt;
        let tok = crate::module_builder::ChildCancel::default();
        tok.request();
        tok.mark_delivered_for_test();
        let killed = |stderr: &str| {
            Ok(std::process::Output {
                status: std::process::ExitStatus::from_raw(libc::SIGKILL),
                stdout: Vec::new(),
                stderr: stderr.as_bytes().to_vec(),
            })
        };
        let out = attempt_outcome(killed("kernel exception: declaration type mismatch\n(kernel) bad"), Some(&tok))
            .expect("not a cancellation");
        assert_eq!(out.status.signal(), Some(libc::SIGKILL));
        assert_eq!(
            super::super::recovery::classify(
                super::super::recovery::ChildEnd::of(&out.status),
                true,
                super::super::recovery::OomEvidence::Unknown,
                true,
                &String::from_utf8_lossy(&out.stderr)
            ),
            Some(super::super::recovery::FailureClass::Correctness)
        );
        // Without a rejection, the same delivered kill is a cancellation.
        assert!(attempt_outcome(killed(""), Some(&tok)).unwrap_err().is::<ReplayPreempted>());
    }

    /// D05-01: a replay error other than cancellation still cancels the run (fail closed), and a
    /// cancelled attempt is never handed to the recorder.
    #[test]
    fn driver_fails_closed_on_errors_and_never_records_a_cancelled_attempt() {
        let adm = MemoryAdmission::new(1_000).with_preemption_mb(2_000);
        let t = FakeTelemetry::new(None);
        let order: Vec<usize> = (0..4).collect();
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            if idx == 2 {
                return fake_end(&slot, 1 << 8, false);
            }
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        let err = with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&order, 1, &adm, &|_| 10, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap_err();
        assert!(format!("{err:#}").contains("rejected"), "{err:#}");
        assert!(!recorded.contains(&2) && !recorded.contains(&3), "{recorded:?}");

        // A slice cancelled in the parallel phase is recorded once, after its solo replay.
        let tries = std::sync::Mutex::new(std::collections::HashMap::<usize, u32>::new());
        let run = |idx: usize, slot: Option<AdmissionSlot<'_>>, _f: &dyn Fn() -> bool| -> Result<()> {
            let slot = slot.unwrap();
            let n = {
                let mut t = tries.lock().unwrap();
                *t.entry(idx).and_modify(|v| *v += 1).or_insert(1)
            };
            if idx == 1 && n == 1 {
                slot.cancel_token().request();
                return fake_end(&slot, libc::SIGKILL, true);
            }
            fake_end(&slot, 0, false)
        };
        let mut recorded = Vec::new();
        with_monitor(&t, Some(120), |m| {
            drive_replay_slices(&order, 2, &adm, &|_| 10, &|| {}, &|_| false, &run, m, &mut |i| {
                recorded.push(i);
                Ok(())
            })
        })
        .unwrap();
        assert_eq!(recorded.iter().filter(|&&i| i == 1).count(), 1);
        assert_eq!(*recorded.last().unwrap(), 1);
        assert_eq!(tries.lock().unwrap()[&1], 2);
    }

    #[test]
    fn failed_spine_server_releases_resident_budget_for_oversized_classic_fallback() {
        // Serial: the spine (7_000 of 10_000) died inside a failed exchange, so stopping it again
        // finds nothing (`stop` returns false); the 9_000 classic fallback must still be admitted.
        let adm = MemoryAdmission::new(10_000);
        adm.set_resident(7_000);
        let rel = ResidentBudgetRelease::new(0);
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let retire = || rel.release(&adm, || {
            calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            false
        });
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let got = adm.acquire_with(9_000, &|| false, &retire).is_some();
                let _ = tx.send(got);
            });
            assert_eq!(rx.recv_timeout(std::time::Duration::from_secs(5)), Ok(true), "no deadlock");
        });
        assert_eq!(adm.resident_mb.load(std::sync::atomic::Ordering::SeqCst), 0);
        // Parallel: another slot is held while the fallback waits; once it drops, the fallback
        // (still oversized beside the stale resident share) retires it and is admitted.
        let adm = MemoryAdmission::new(10_000);
        adm.set_resident(7_000);
        let rel = ResidentBudgetRelease::new(0);
        let retire = || rel.release(&adm, || false);
        let held = adm.acquire(1_000, &|| false).unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let got = adm.acquire_with(9_000, &|| false, &retire).is_some();
                let _ = tx.send(got);
            });
            std::thread::sleep(std::time::Duration::from_millis(100));
            drop(held);
            assert_eq!(rx.recv_timeout(std::time::Duration::from_secs(5)), Ok(true), "no deadlock");
        });
        // The release happens once even when several waiters retire.
        rel.release(&adm, || false);
        assert_eq!(adm.resident_mb.load(std::sync::atomic::Ordering::SeqCst), 0);
    }

    #[test]
    fn admission_fits_estimates_in_budget_and_runs_oversized_alone() {
        let adm = MemoryAdmission::new(10_000);
        let never = || false;
        let a = adm.acquire(6_000, &never).unwrap();
        // A second 6 GB child must wait until the first finishes.
        let started = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                let _b = adm.acquire(6_000, &never).unwrap();
                started.store(true, std::sync::atomic::Ordering::SeqCst);
            });
            std::thread::sleep(std::time::Duration::from_millis(300));
            assert!(!started.load(std::sync::atomic::Ordering::SeqCst), "over budget: must wait");
            drop(a);
        });
        assert!(started.load(std::sync::atomic::Ordering::SeqCst));
        // A slice estimated above the whole budget still runs, alone.
        let big = adm.acquire(50_000, &never).unwrap();
        assert!(adm.acquire(1, &|| true).is_none(), "cancelled while waiting behind it");
        drop(big);
        // Zero budget: count-only scheduling, never waits.
        let free = MemoryAdmission::new(0);
        let _x = free.acquire(u64::MAX / 2, &never).unwrap();
        let _y = free.acquire(u64::MAX / 2, &never).unwrap();
    }

    /// The budget-shaping reservation (the classic share once the spine is gone) counts against
    /// the budget but never keeps a slice from running alone; lowering it wakes waiting slices.
    #[test]
    fn reservation_counts_against_the_budget_but_never_blocks_a_lone_slice() {
        let adm = MemoryAdmission::new(10_000);
        let never = || false;
        adm.set_reserved(7_000);
        // 9 GB next to a 7 GB reservation exceeds 10 GB, but nothing else runs.
        let alone = adm.acquire(9_000, &never).unwrap();
        let started = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                let _b = adm.acquire(1_000, &never).unwrap();
                started.store(true, std::sync::atomic::Ordering::SeqCst);
            });
            std::thread::sleep(std::time::Duration::from_millis(300));
            assert!(!started.load(std::sync::atomic::Ordering::SeqCst));
            adm.set_reserved(0);
        });
        assert!(started.load(std::sync::atomic::Ordering::SeqCst));
        drop(alone);
    }

    /// C04-10: a resident spine counts against the budget for every slice, also one running alone:
    /// a slice that fits beside it is admitted with the spine resident, one that does not waits for
    /// the running slices and then retires the spine first; in-use + resident never exceeds the
    /// budget.
    #[test]
    fn resident_spine_bounds_a_lone_slice_which_retires_it_first() {
        use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
        let adm = MemoryAdmission::new(10_000);
        let never = || false;
        let retired = AtomicUsize::new(0);
        let retire = || {
            retired.fetch_add(1, SeqCst);
            adm.set_resident(0);
        };
        let resident_at_grant = AtomicU64::new(u64::MAX);
        adm.set_resident(7_000);
        // A 3 GB fallback fits beside the 7 GB spine exactly.
        let small = adm.acquire_with(3_000, &never, &retire).unwrap();
        assert_eq!(retired.load(SeqCst), 0);
        std::thread::scope(|s| {
            let h = s.spawn(|| {
                // 9 GB cannot run beside the spine: it waits for `small`, then retires the spine.
                let big = adm.acquire_with(9_000, &never, &retire).unwrap();
                resident_at_grant.store(adm.resident_mb.load(SeqCst), SeqCst);
                big
            });
            std::thread::sleep(std::time::Duration::from_millis(300));
            assert_eq!(retired.load(SeqCst), 0, "not retired while another slice runs");
            assert_eq!(resident_at_grant.load(SeqCst), u64::MAX, "over budget beside the spine: must wait");
            drop(small);
            drop(h.join().unwrap());
        });
        assert_eq!(retired.load(SeqCst), 1);
        assert_eq!(resident_at_grant.load(SeqCst), 0, "admitted only once the spine was gone");
        // Without a resident spine an oversized slice still runs alone, retiring nothing.
        let alone = adm.acquire_with(50_000, &never, &retire).unwrap();
        assert_eq!(retired.load(SeqCst), 1);
        drop(alone);
        // A lone slice that fits beside the resident spine does not retire it.
        adm.set_resident(4_000);
        let fits = adm.acquire_with(6_000, &never, &retire).unwrap();
        assert_eq!((retired.load(SeqCst), adm.resident_mb.load(SeqCst)), (1, 4_000));
        drop(fits);
    }

    #[test]
    fn rss_estimate_scales_with_closure_bytes() {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        std::env::remove_var("TURBO_LEAN_REPLAY_CLOSURE_RSS_PCT");
        assert_eq!(replay_slice_rss_estimate_mb(0), 512);
        assert_eq!(replay_slice_rss_estimate_mb(10 * 1024 * 1024 * 1024), 512 + 15_360);
        assert!(replay_slice_rss_estimate_mb(u64::MAX) >= 512, "saturating");
    }

    #[test]
    fn cancellation_is_checked_before_every_grant() {
        // Already cancelled with zero usage: no grant.
        let adm = MemoryAdmission::new(10);
        assert!(adm.acquire(1, &|| true).is_none());
        // Cancelled while waiting, then the blocking slot is released: the waiter is not admitted.
        let cancelled = std::sync::atomic::AtomicBool::new(false);
        let held = adm.acquire(8, &|| false).unwrap();
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|s| {
            let h = s.spawn(|| {
                barrier.wait();
                adm.acquire(8, &|| cancelled.load(std::sync::atomic::Ordering::SeqCst)).is_some()
            });
            barrier.wait();
            std::thread::sleep(std::time::Duration::from_millis(50));
            cancelled.store(true, std::sync::atomic::Ordering::SeqCst);
            drop(held);
            assert!(!h.join().unwrap(), "a cancelled waiter must not be admitted after release");
        });
    }

    fn graph_cost(
        g: &'static [(&'static str, &'static [&'static str], u64)],
        unknown: &'static [&'static str],
    ) -> impl Fn(&str) -> ModuleCost {
        move |m: &str| {
            if unknown.contains(&m) {
                return ModuleCost::Unknown;
            }
            match g.iter().find(|(n, _, _)| *n == m) {
                Some((_, imps, mb)) => ModuleCost::Known(
                    imps.iter().map(|s| s.to_string()).collect(),
                    mb * 1024 * 1024,
                ),
                None => ModuleCost::Toolchain,
            }
        }
    }

    #[test]
    fn heavy_slice_splits_into_contiguous_4_4_3_and_counts_shared_deps_once() {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        std::env::remove_var("TURBO_LEAN_REPLAY_CLOSURE_RSS_PCT");
        static G: &[(&str, &[&str], u64)] = &[
            ("Base", &["Init"], 4000),
            ("T0", &["Base"], 1), ("T1", &["Base"], 1), ("T2", &["Base"], 1), ("T3", &["Base"], 1),
            ("T4", &["Base"], 1), ("T5", &["Base"], 1), ("T6", &["Base"], 1), ("T7", &["Base"], 1),
            ("T8", &["Base"], 1), ("T9", &["Base"], 1), ("T10", &["Base"], 1),
        ];
        let targets: Vec<String> = (0..11).map(|i| format!("T{i}")).collect();
        let (batches, est) = plan_replay_slices_with(vec![targets.clone()], 8_000, graph_cost(G, &[]));
        assert_eq!(batches.iter().map(Vec::len).collect::<Vec<_>>(), vec![4, 4, 3]);
        assert_eq!(batches.concat(), targets, "exact target set, original order, no duplicates");
        // Shared `Base` (4000 MiB) counted once per slice: 512 + 1.5 * (4000 + 4) MiB.
        assert_eq!(est[0], 512 + (4004 * 150) / 100);
        // A light slice is not split.
        let (b2, _) = plan_replay_slices_with(vec![targets.clone()], 1_000_000, graph_cost(G, &[]));
        assert_eq!(b2.len(), 1);
    }

    #[test]
    fn unknown_closure_costs_are_admitted_alone() {
        static G: &[(&str, &[&str], u64)] = &[("A", &["Hdr"], 1), ("B", &["Gone"], 1), ("Hdr", &[], 1)];
        let (_, est) = plan_replay_slices_with(
            vec![vec!["A".into()], vec!["B".into()]],
            10_000,
            graph_cost(G, &["Hdr", "Gone"]),
        );
        assert_eq!(est, vec![UNKNOWN_SLICE_ESTIMATE_MB, UNKNOWN_SLICE_ESTIMATE_MB]);
        // Two unknown-cost slices never run together under a known budget.
        let adm = MemoryAdmission::new(10_000);
        let first = adm.acquire(est[0], &|| false).unwrap();
        let second_started = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|s| {
            s.spawn(|| {
                let _b = adm.acquire(est[1], &|| false).unwrap();
                second_started.store(true, std::sync::atomic::Ordering::SeqCst);
            });
            std::thread::sleep(std::time::Duration::from_millis(200));
            assert!(!second_started.load(std::sync::atomic::Ordering::SeqCst));
            drop(first);
        });
        assert!(second_started.load(std::sync::atomic::Ordering::SeqCst));
    }

    #[test]
    fn operator_budget_never_exceeds_the_cgroup_budget() {
        assert_eq!(combine_replay_budgets(Some(64_000), Some(20_000)), Some(20_000));
        assert_eq!(combine_replay_budgets(Some(8_000), Some(20_000)), Some(8_000));
        assert_eq!(combine_replay_budgets(None, Some(20_000)), Some(20_000));
        assert_eq!(combine_replay_budgets(Some(8_000), None), Some(8_000));
        assert_eq!(combine_replay_budgets(None, None), None);
    }
}
