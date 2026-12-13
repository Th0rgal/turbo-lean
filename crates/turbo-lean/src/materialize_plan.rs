//! Lean proves the plan predicate, not Rust fact extraction, digest checks or filesystem effects.

use anyhow::{ensure, Result};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum MaterializeMode { Hardlink = 0, Copy = 1, SkipExistingVerified = 2 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArtifactReq {
    pub dest: String,
    pub expected_digest: String,
    pub required: bool,
    pub expected_size: u64,
    pub require_detached: bool,
    pub same_fs_hardlink_ok: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExistingArtifact {
    pub dest: String,
    pub size_bytes: u64,
    pub verified_digest: Option<String>,
    pub policy_compatible: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializeOp { pub dest: String, pub source_digest: String, pub mode: MaterializeMode }

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MaterializeStats {
    pub skipped_files: usize,
    pub hardlinked_files: usize,
    pub copied_files: usize,
    pub bytes_copied: u64,
    pub bytes_avoided_copy: u64,
}

pub trait MaterializeStrategy {
    fn propose_plan(&self, reqs: &[ArtifactReq], existing: &[ExistingArtifact]) -> Vec<MaterializeOp>;
}

/// Safe relative path check matching `TurboLean.Contracts.isSafeRelPath` 1-to-1.
pub fn is_safe_rel_path(p: &str) -> bool {
    !p.is_empty() && !p.starts_with('/') && !p.chars().any(|c| c == '\\' || c == '\0')
        && p.split('/').all(|s| !s.is_empty() && s != "." && s != "..")
}

fn verified(r: &ArtifactReq, e: &ExistingArtifact) -> bool {
    e.policy_compatible && e.size_bytes == r.expected_size
        && e.verified_digest.as_deref() == Some(r.expected_digest.as_str())
}

pub fn validate_materialize_plan(reqs: &[ArtifactReq], plan: &[MaterializeOp], existing: &[ExistingArtifact]) -> bool {
    let pairs = plan.iter().map(|op| (&op.dest, &op.source_digest)).collect::<HashMap<_, _>>();
    let observed: HashMap<_, _> = existing.iter().map(|e| (&e.dest, e)).collect();
    let mut declared = HashMap::new();
    for r in reqs {
        if let Some(prev) = declared.insert((&r.dest, &r.expected_digest), r) {
            if prev != r { return false; }
        }
    }
    let modes_ok = plan.iter().all(|op| {
        declared.get(&(&op.dest, &op.source_digest)).is_some_and(|r| unsafe {
            crate::c_abi::turbo_spec_materialize_mode_allowed(
                op.mode as u8, r.require_detached as u8, r.same_fs_hardlink_ok as u8,
                observed.get(&op.dest).is_some_and(|e| verified(r, e)) as u8,
            ) != 0
        })
    });
    unsafe { crate::c_abi::turbo_spec_validate_materialize_plan(
        plan.iter().all(|op| is_safe_rel_path(&op.dest)) as u8,
        (pairs.len() == plan.len()) as u8,
        reqs.iter().all(|req| !req.required || pairs.get(&req.dest) == Some(&&req.expected_digest)) as u8,
        modes_ok as u8,
    ) != 0 }
}

pub fn propose_verified_plan<S: MaterializeStrategy>(
    strategy: &S, reqs: &[ArtifactReq], existing: &[ExistingArtifact],
) -> Result<Vec<MaterializeOp>> {
    let plan = strategy.propose_plan(reqs, existing);
    ensure!(validate_materialize_plan(reqs, &plan, existing), "MaterializePlan validator rejected plan");
    Ok(plan)
}

pub fn summarize_plan(reqs: &[ArtifactReq], plan: &[MaterializeOp]) -> MaterializeStats {
    let sizes: HashMap<&str, u64> = reqs.iter().map(|r| (r.dest.as_str(), r.expected_size)).collect();
    let mut s = MaterializeStats::default();
    for op in plan {
        let sz = sizes.get(op.dest.as_str()).copied().unwrap_or(0);
        match op.mode {
            MaterializeMode::SkipExistingVerified => { s.skipped_files += 1; s.bytes_avoided_copy += sz; }
            MaterializeMode::Hardlink => { s.hardlinked_files += 1; s.bytes_avoided_copy += sz; }
            MaterializeMode::Copy => { s.copied_files += 1; s.bytes_copied += sz; }
        }
    }
    s
}

/// Candidate 1: always byte-copies every requested artifact.
pub struct FullCopyBaseline;
impl MaterializeStrategy for FullCopyBaseline {
    fn propose_plan(&self, reqs: &[ArtifactReq], _: &[ExistingArtifact]) -> Vec<MaterializeOp> {
        reqs.iter().map(|r| MaterializeOp { dest: r.dest.clone(), source_digest: r.expected_digest.clone(), mode: MaterializeMode::Copy }).collect()
    }
}

/// Candidate 2: skips verified existing artifacts and prefers same-FS zero-copy hardlinks
/// (falling back to atomic copy on EXDEV or detached mutable targets).
pub struct HardlinkAndSkipVerifiedPlanner;
impl MaterializeStrategy for HardlinkAndSkipVerifiedPlanner {
    fn propose_plan(&self, reqs: &[ArtifactReq], existing: &[ExistingArtifact]) -> Vec<MaterializeOp> {
        let ex_map: HashMap<&str, &ExistingArtifact> = existing.iter().map(|e| (e.dest.as_str(), e)).collect();
        let mut seen = HashSet::new();
        reqs.iter().filter(|r| seen.insert((&r.dest, &r.expected_digest))).map(|r| {
            let skip = ex_map.get(r.dest.as_str()).is_some_and(|e| verified(r, e));
            let mode = if skip { MaterializeMode::SkipExistingVerified }
                else if !r.require_detached && r.same_fs_hardlink_ok { MaterializeMode::Hardlink }
                else { MaterializeMode::Copy };
            MaterializeOp { dest: r.dest.clone(), source_digest: r.expected_digest.clone(), mode }
        }).collect()
    }
}

/// Candidate 3 (adversarial test-only): emits `../escape.olean` traversal or mismatched digest.
#[cfg(test)]
pub struct DefectiveTraversalCandidate { pub wrong_digest: bool }
#[cfg(test)]
impl MaterializeStrategy for DefectiveTraversalCandidate {
    fn propose_plan(&self, reqs: &[ArtifactReq], _: &[ExistingArtifact]) -> Vec<MaterializeOp> {
        if self.wrong_digest {
            reqs.iter().map(|r| MaterializeOp { dest: r.dest.clone(), source_digest: "0000_wrong_digest".into(), mode: MaterializeMode::Copy }).collect()
        } else {
            vec![MaterializeOp { dest: "../escape.olean".into(), source_digest: reqs.first().map(|r| r.expected_digest.clone()).unwrap_or_default(), mode: MaterializeMode::Copy }]
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::{BlobEntry, TurboStore};
    use std::fs;
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;

    fn req(dest: &str, dig: &str, sz: u64, detached: bool, same_fs: bool) -> ArtifactReq {
        ArtifactReq { dest: dest.into(), expected_digest: dig.into(), required: true,
            expected_size: sz, require_detached: detached, same_fs_hardlink_ok: same_fs }
    }

    #[test]
    fn test_materialize_plan_rejects_defective_traversal_and_mutants() {
        let reqs = vec![
            req(".lake/build/lib/lean/A.olean", "dig_a", 1024, true, true),
            req(".lake/build/lib/lean/A.ilean", "dig_b", 256, true, true),
        ];
        for cand in [DefectiveTraversalCandidate { wrong_digest: false }, DefectiveTraversalCandidate { wrong_digest: true }] {
            assert!(!validate_materialize_plan(&reqs, &cand.propose_plan(&reqs, &[]), &[]));
            assert!(propose_verified_plan(&cand, &reqs, &[]).is_err());
        }
        assert!(propose_verified_plan(&FullCopyBaseline, &[req("../escape.olean", "d", 64, false, true)], &[]).is_err());
        assert!(propose_verified_plan(&FullCopyBaseline, &[req("/etc/passwd", "d", 64, false, true)], &[]).is_err());
        let dup = vec![
            MaterializeOp { dest: reqs[0].dest.clone(), source_digest: "dig_a".into(), mode: MaterializeMode::Copy },
            MaterializeOp { dest: reqs[0].dest.clone(), source_digest: "dig_a".into(), mode: MaterializeMode::Copy },
            MaterializeOp { dest: reqs[1].dest.clone(), source_digest: "dig_b".into(), mode: MaterializeMode::Copy },
        ];
        assert!(!validate_materialize_plan(&reqs, &dup, &[]) && !validate_materialize_plan(&reqs, &dup[..1], &[]));
        for mode in [MaterializeMode::Hardlink, MaterializeMode::SkipExistingVerified] {
            let mut invalid = FullCopyBaseline.propose_plan(&reqs, &[]);
            invalid[0].mode = mode;
            assert!(!validate_materialize_plan(&reqs, &invalid, &[]));
        }
        let mut extra = FullCopyBaseline.propose_plan(&reqs, &[]);
        extra.push(MaterializeOp { dest: ".lake/build/lib/lean/X.olean".into(), source_digest: "x".into(), mode: MaterializeMode::Copy });
        assert!(!validate_materialize_plan(&reqs, &extra, &[]));
    }

    #[test]
    fn test_materialize_plan_hardlink_skip_semantics_and_copy_reduction() -> Result<()> {
        let reqs = vec![
            req(".lake/build/lib/lean/Warm.olean", "dig_warm", 4_000_000, true, true),
            req(".lake/packages/dep/.lake/build/lib/lean/Dep.olean", "dig_dep", 8_000_000, false, true),
            req(".lake/packages/dep/.lake/build/lib/lean/Exdev.olean", "dig_exdev", 500_000, false, false),
            req(".lake/build/lib/lean/Stale.olean", "dig_fresh", 250_000, true, true),
        ];
        let existing = vec![
            ExistingArtifact { dest: reqs[0].dest.clone(), size_bytes: 4_000_000, verified_digest: Some("dig_warm".into()), policy_compatible: true },
            ExistingArtifact { dest: reqs[3].dest.clone(), size_bytes: 250_000, verified_digest: Some("dig_stale".into()), policy_compatible: true },
        ];
        let base = summarize_plan(&reqs, &propose_verified_plan(&FullCopyBaseline, &reqs, &existing)?);
        let fast_plan = propose_verified_plan(&HardlinkAndSkipVerifiedPlanner, &reqs, &existing)?;
        let fast = summarize_plan(&reqs, &fast_plan);
        assert_eq!(fast_plan.iter().map(|o| o.mode).collect::<Vec<_>>(), vec![
            MaterializeMode::SkipExistingVerified, MaterializeMode::Hardlink,
            MaterializeMode::Copy, MaterializeMode::Copy,
        ]);
        assert_eq!((base.bytes_copied, fast.bytes_copied, fast.bytes_avoided_copy), (12_750_000, 750_000, 12_000_000));
        Ok(())
    }

    #[test]
    fn test_materialize_plan_worktree_warm_restore_and_security_gates() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("turbo_lean_mat_plan_{}_{}", std::process::id(), crate::pack::next_tmp_id()));
        let _ = fs::remove_dir_all(&dir);
        let (cache_dir, wt_dir, outside) = (dir.join("cache"), dir.join("wt"), dir.join("outside"));
        fs::create_dir_all(&wt_dir)?;
        fs::create_dir_all(&outside)?;
        let mut store = TurboStore::open(Some(&cache_dir))?;
        let (pkg_b, root_b) = (vec![0x42u8; 64 * 1024], vec![0x24u8; 32 * 1024]);
        let pkg_h = store.store_immutable_blob(&pkg_b, "olean", "trusted", 0)?;
        let root_h = store.store_immutable_blob(&root_b, "olean", "trusted", 0)?;
        let evil = [BlobEntry { blob_hash: pkg_h.clone(), kind: "olean".into(), size_bytes: pkg_b.len() as u64, rel_path: "../escape.olean".into() }];
        assert!(store.materialize_into_worktree(&wt_dir, "proj", &evil).is_err() && !dir.join("escape.olean").exists());
        let pkg_e = BlobEntry { blob_hash: pkg_h.clone(), kind: "olean".into(), size_bytes: pkg_b.len() as u64, rel_path: ".lake/packages/dep/.lake/build/lib/lean/Dep.olean".into() };
        let root_e = BlobEntry { blob_hash: root_h.clone(), kind: "olean".into(), size_bytes: root_b.len() as u64, rel_path: ".lake/build/lib/lean/Root.olean".into() };
        assert_eq!(store.materialize_into_worktree(&wt_dir, "proj", &[pkg_e.clone(), root_e.clone()])?, 2);
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            use std::os::unix::fs::PermissionsExt;
            let app = BlobEntry { kind: "exe".into(), rel_path: ".lake/build/bin/app".into(), ..root_e.clone() };
            let bin = wt_dir.join(&app.rel_path);
            fs::create_dir_all(bin.parent().unwrap())?;
            fs::write(&bin, &root_b)?;
            fs::set_permissions(&bin, fs::Permissions::from_mode(0o641))?;
            assert_eq!(bin.metadata()?.nlink(), 1);
            assert_eq!(store.materialize_into_worktree(&wt_dir, "proj", &[app])?, 1);
            assert_eq!(bin.metadata()?.mode() & 0o700, 0o700);
            assert_eq!(fs::read(&bin)?, root_b);

            let (pkg_dst, root_dst) = (wt_dir.join(&pkg_e.rel_path), wt_dir.join(&root_e.rel_path));
            let (pkg_cas, root_cas) = (store.blob_path(&pkg_h), store.blob_path(&root_h));
            assert_eq!(fs::metadata(&pkg_dst)?.ino(), fs::metadata(&pkg_cas)?.ino());
            let root_ino = fs::metadata(&root_dst)?.ino();
            assert_eq!(store.materialize_into_worktree(&wt_dir, "proj", &[pkg_e.clone(), root_e.clone()])?, 2);
            assert_eq!((fs::metadata(&root_dst)?.ino(), fs::metadata(&pkg_dst)?.ino()), (root_ino, fs::metadata(&pkg_cas)?.ino()));

            // Finding 2: SkipExistingVerified TOCTOU (tamper or symlink dst after planning -> heals via fresh install).
            let (mut tamp, decoy) = (root_b.clone(), dir.join("decoy.olean"));
            tamp[0] ^= 0xFF;
            fs::write(&decoy, &tamp)?;
            let (d1, t1) = (root_dst.clone(), tamp.clone());
            crate::db::set_before_materialize_exec_hook(Some(std::sync::Arc::new(move |_| { let _ = fs::write(&d1, &t1); })));
            let r1 = store.materialize_into_worktree(&wt_dir, "proj", std::slice::from_ref(&root_e));
            crate::db::set_before_materialize_exec_hook(None);
            assert_eq!(r1?, 1);
            assert_eq!(fs::read(&root_dst)?, root_b);
            let (d2, dec2) = (root_dst.clone(), decoy.clone());
            crate::db::set_before_materialize_exec_hook(Some(std::sync::Arc::new(move |_| {
                let _ = fs::remove_file(&d2);
                let _ = std::os::unix::fs::symlink(&dec2, &d2);
            })));
            let r2 = store.materialize_into_worktree(&wt_dir, "proj", std::slice::from_ref(&root_e));
            crate::db::set_before_materialize_exec_hook(None);
            assert_eq!(r2?, 1);
            assert!(fs::symlink_metadata(&root_dst)?.file_type().is_file() && fs::read(&root_dst)? == root_b && fs::read(&decoy)? == tamp);

            // Finding 4: Symlinked parent directory escape rejected on install, TOCTOU skip, and reuse_worktree_outputs.
            let esc_wt = dir.join("esc_wt");
            fs::create_dir_all(esc_wt.join(".lake"))?;
            std::os::unix::fs::symlink(&outside, esc_wt.join(".lake/build"))?;
            assert!(store.materialize_into_worktree(&esc_wt, "proj", std::slice::from_ref(&root_e)).is_err() && !outside.join("lib/lean/Root.olean").exists());
            fs::create_dir_all(outside.join("lib/lean"))?;
            fs::write(outside.join("lib/lean/Root.olean"), &root_b)?;
            assert!(crate::db::reuse_worktree_outputs(&esc_wt, std::slice::from_ref(&root_e)).is_err());

            // Finding 3: Torn CAS blob before SkipExistingVerified is detected & evicted (symlink rejected without unlinking).
            fs::set_permissions(&root_cas, fs::Permissions::from_mode(0o644))?;
            fs::write(&root_cas, &root_b[..16])?;
            assert!(store.materialize_into_worktree(&wt_dir, "proj", std::slice::from_ref(&root_e)).is_err() && !root_cas.exists());
            std::os::unix::fs::symlink(&decoy, &root_cas)?;
            assert!(store.materialize_into_worktree(&wt_dir, "proj", std::slice::from_ref(&root_e)).is_err() && fs::symlink_metadata(&root_cas)?.file_type().is_symlink());

            // Finding 1: Sealed CAS inode same-size tamper with restored mtime fails both direct install & materialize + evicts blob.
            let om = fs::metadata(&pkg_cas)?;
            let mut pt = pkg_b.clone();
            pt[0] ^= 0xAA;
            fs::set_permissions(&pkg_cas, fs::Permissions::from_mode(0o644))?;
            fs::write(&pkg_cas, &pt)?;
            fs::set_permissions(&pkg_cas, fs::Permissions::from_mode(0o444))?;
            let cp = std::ffi::CString::new(pkg_cas.as_os_str().as_bytes())?;
            let ts = [libc::timespec { tv_sec: om.atime(), tv_nsec: om.atime_nsec() }, libc::timespec { tv_sec: om.mtime(), tv_nsec: om.mtime_nsec() }];
            assert_eq!(unsafe { libc::utimensat(libc::AT_FDCWD, cp.as_ptr(), ts.as_ptr(), libc::AT_SYMLINK_NOFOLLOW) }, 0);
            assert!(crate::db::is_exclusively_created_immutable_cas_inode(&fs::metadata(&pkg_cas)?, &pkg_h));
            let direct_dst = dir.join("direct.olean");
            assert!(crate::db::install_verified_blob_to_path(&pkg_cas, &direct_dst, &pkg_h, pkg_b.len() as u64).is_err() && !direct_dst.exists());
            let fresh_wt = dir.join("fresh_wt");
            assert!(store.materialize_into_worktree(&fresh_wt, "proj", std::slice::from_ref(&pkg_e)).is_err() && !fresh_wt.join(&pkg_e.rel_path).exists() && !pkg_cas.exists());
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
