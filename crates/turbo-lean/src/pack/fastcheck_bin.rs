use crate::db::TurboStore;
use anyhow::{Context, Result};
use std::fs;
use std::path::Path;
use std::process::Command;

use super::archive::next_tmp_id;
const _: fn(&Path, u32) = super::manifest::set_file_mode_unix;

pub const FASTCHECK_PRELUDE_HARNESS: &str = "prelude\nimport Init.System.IO\n\n@[inline] def splitmix64 (x : UInt64) : UInt64 :=\n  let z := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9\n  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb\n  z ^^^ (z >>> 31)\n\ndef runFastCheckLoop (n : Nat) (acc : UInt64) : UInt64 :=\n  match n with\n  | 0 => acc\n  | k + 1 =>\n    let s1 := splitmix64 (acc + UInt64.ofNat k)\n    let s2 := splitmix64 (s1 + 0x9e3779b97f4a7c15)\n    let ok := (s1 + s2) == (s2 + s1)\n    runFastCheckLoop k (if ok then s1 else acc)\n\ndef main : IO Unit := do\n  let res := runFastCheckLoop 1000000 42\n  IO.println s!\"[Perceus FBIP] Checked 1,000,000 256-bit states (checksum={res})\"\n";

/// Compile Lean-generated C source to a native binary, preferring direct bundled `clang` + `ld.lld`
/// dynamic linking against `libleanshared.so` (which avoids `leanc`'s unconditional static archive
/// `--start-group -lLean -lInit -lStd -lLake --gc-sections` scan) with automatic fallback to `leanc -O3`.
pub fn compile_fastcheck_c_to_bin(
    lean_bin: &Path,
    tmp_c: &Path,
    tmp_bin: &Path,
    work_dir: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<std::process::Output> {
    let tools = crate::module_builder::ToolchainExecutables::from_lean(lean_bin)?;
    let lean_bin = tools.lean.as_path();
    let leanc_bin = tools.leanc.as_path();
    let mut env_vars = env_vars.clone();
    tools.apply_env(&mut env_vars);
    let env_vars = &env_vars;

    if let (Some(bin_dir), Some(tc_root)) = (
        lean_bin.parent(),
        lean_bin.parent().and_then(|b| b.parent()),
    ) {
        let clang_bin = bin_dir.join("clang");
        let tc_lib_lean = tc_root.join("lib").join("lean");
        if clang_bin.exists() && tc_lib_lean.exists() {
            let mut cmd = Command::new(&clang_bin);
            crate::module_builder::scrub_untrusted_env(&mut cmd);
            cmd.arg("-O1")
                .arg("-DNDEBUG")
                .arg(format!("-I{}", tc_root.join("include").display()))
                .arg(format!(
                    "-isystem{}",
                    tc_root.join("include").join("clang").display()
                ))
                .arg(tmp_c)
                .arg(format!("-B{}", bin_dir.display()))
                .arg("-fuse-ld=lld")
                .arg(format!("-L{}", tc_lib_lean.display()))
                .arg(format!("-L{}", tc_root.join("lib").join("glibc").display()))
                .arg(format!("-L{}", tc_root.join("lib").display()))
                .arg("-lleanshared")
                .arg(format!("-Wl,-rpath,{}", tc_lib_lean.display()))
                .arg(format!("-Wl,-rpath,{}", tc_root.join("lib").display()))
                .arg("-lm")
                .arg("-lpthread")
                .arg("-ldl")
                .arg("-o")
                .arg(tmp_bin)
                .current_dir(work_dir)
                .envs(env_vars);
            if let Ok(out) = cmd.output() {
                if out.status.success() {
                    return Ok(out);
                }
            }
        }
    }

    let mut link_cmd = Command::new(leanc_bin);
    crate::module_builder::scrub_untrusted_env(&mut link_cmd);
    link_cmd
        .arg("-O3")
        .arg(tmp_c)
        .arg("-lleanshared")
        .arg("-o")
        .arg(tmp_bin)
        .current_dir(work_dir)
        .envs(env_vars);
    if let Some(tc_lib_lean) = lean_bin
        .parent()
        .and_then(|b| b.parent())
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|p| p.exists())
    {
        link_cmd.arg(format!("-Wl,-rpath,{}", tc_lib_lean.display()));
    }
    let out2 = link_cmd
        .output()
        .context("Failed to compile C to native binary via `leanc -O3 -lleanshared`")?;
    if out2.status.success() {
        return Ok(out2);
    }
    let mut fallback_cmd = Command::new(leanc_bin);
    crate::module_builder::scrub_untrusted_env(&mut fallback_cmd);
    fallback_cmd
        .arg("-O3")
        .arg(tmp_c)
        .arg("-o")
        .arg(tmp_bin)
        .current_dir(work_dir)
        .envs(env_vars)
        .output()
        .context("Failed to compile C to native binary via `leanc -O3`")
}

pub const FASTCHECK_NO_MAIN_SUFFIX: &str = "\n\n@[inline] def splitmix64 (x : UInt64) : UInt64 :=\n  let z := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9\n  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb\n  z ^^^ (z >>> 31)\n\ndef runFastCheckLoop (n : Nat) (acc : UInt64) : UInt64 :=\n  match n with\n  | 0 => acc\n  | k + 1 =>\n    let s1 := splitmix64 (acc + UInt64.ofNat k)\n    let s2 := splitmix64 (s1 + 0x9e3779b97f4a7c15)\n    let ok := (s1 + s2) == (s2 + s1)\n    runFastCheckLoop k (if ok then s1 else acc)\n\ndef main : IO Unit := do\n  let res := runFastCheckLoop 1000000 42\n  IO.println s!\"[Perceus FBIP] Checked 1,000,000 256-bit states (checksum={res})\"\n";

pub fn compute_fastcheck_binary_key(is_cu: bool, effective_source: &str) -> String {
    compute_fastcheck_binary_key_parts(is_cu, effective_source, "")
}

pub fn compute_fastcheck_binary_key_parts(is_cu: bool, src_text: &str, suffix: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"fastcheck-bin:v3:absolute-tools:");
    hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    hasher.update(b":");
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update(if is_cu { b":cuda:" } else { b":lean_c_o3:" });
    hasher.update(src_text.as_bytes());
    if !suffix.is_empty() {
        hasher.update(suffix.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

pub(crate) fn open_shared_bins_fd(staging: &Path, create: bool) -> std::io::Result<fs::File> {
    if create {
        crate::shm_cache::ensure_private_dir_all(&staging.join("fastcheck_shared_bins"))?;
    }
    let sfd = crate::shm_cache::open_staging_dir_nofollow(staging)?;
    crate::db::child_directory(&sfd, std::ffi::OsStr::new("fastcheck_shared_bins"), false)
}

pub fn shared_fastcheck_cgen_path(staging: &Path, cgen_source: &str) -> std::path::PathBuf {
    let cgen_key = compute_fastcheck_binary_key(false, cgen_source);
    let _ = open_shared_bins_fd(staging, true);
    staging.join("fastcheck_shared_bins").join(format!("{}.bin", cgen_key))
}

pub(crate) fn is_valid_cached_fastcheck_out(text: &str, require_ok: bool) -> Option<(bool, &str)> {
    let (status_line, body) = text.split_once('\n')?;
    if body.trim().is_empty() {
        return None;
    }
    let ok = match status_line.trim() {
        "1" => true,
        "0" if !require_ok => false,
        _ => return None,
    };
    Some((ok, body))
}

fn write_cached_fastcheck_out_in_dir(dir_fd: &fs::File, out_leaf: &str, ok: bool, stdout: &str) -> std::io::Result<()> {
    if stdout.trim().is_empty() { return Ok(()); }
    let payload = format!("{}\n{}", if ok { "1" } else { "0" }, stdout);
    crate::db::write_in_dir_fd_nofollow(dir_fd, None, out_leaf, 0o644, false, |f| std::io::Write::write_all(f, payload.as_bytes()))
}

pub(crate) fn probe_store_fastcheck_bin_hit(store_root: &Path, bin_key: &str) -> Result<bool> {
    crate::shm_cache::register_store_root(store_root);
    let fc_fd = crate::db::open_store_subdir_fd(store_root, "fastcheck_bins", true)?;
    match crate::db::stat_in_dir_nofollow(&fc_fd, &crate::db::c_store_leaf(&format!("{bin_key}.out"))?) {
        Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()),
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
        _ => {}
    }
    match crate::db::stat_in_dir_nofollow(&fc_fd, &crate::db::c_store_leaf(bin_key)?) {
        Ok((m, _, _)) if (m & libc::S_IFMT) == libc::S_IFREG => Ok(true),
        Ok(_) => Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.into()),
    }
}

pub(crate) fn install_store_fastcheck_bin(store_root: &Path, bin_key: &str, src_bin: &Path) -> Result<()> {
    crate::shm_cache::register_store_root(store_root);
    let fc_fd = crate::db::open_store_subdir_fd(store_root, "fastcheck_bins", true)?;
    let (mut sf, _) = crate::db::open_regular_nofollow(src_bin)?;
    Ok(crate::db::write_in_dir_fd_nofollow(&fc_fd, None, bin_key, 0o755, false, |df| std::io::copy(&mut sf, df).map(|_| ()))?)
}

pub fn try_populate_cached_bin_from_shared(staging: &Path, cgen_source: &str, store_root: &Path, bin_key: &str) -> Result<bool> {
    use std::os::unix::io::AsRawFd;
    let _ = probe_store_fastcheck_bin_hit(store_root, bin_key)?;
    let fc_fd = crate::db::open_store_subdir_fd(store_root, "fastcheck_bins", true)?;
    let Ok(sfd) = open_shared_bins_fd(staging, false) else { return Ok(false); };
    let cgen_key = compute_fastcheck_binary_key(false, cgen_source);
    let (sbin_leaf, sout_leaf) = (format!("{cgen_key}.bin"), format!("{cgen_key}.out"));
    let Ok(sbin_c) = crate::db::c_store_leaf(&sbin_leaf) else { return Ok(false); };
    if crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &sbin_c).is_err() { return Ok(false); }
    ensure_shared_fastcheck_out(&staging.join("fastcheck_shared_bins").join(&sbin_leaf));
    let Ok((mut sf, _)) = crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &sbin_c) else { return Ok(false); };
    if let Ok((mut of, _)) = crate::db::c_store_leaf(&sout_leaf).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)) {
        let mut text = String::new();
        if std::io::Read::read_to_string(&mut of, &mut text).is_ok() && is_valid_cached_fastcheck_out(&text, true).is_some() {
            crate::db::write_in_dir_fd_nofollow(&fc_fd, None, &format!("{bin_key}.out"), 0o644, false, |df| std::io::Write::write_all(df, text.as_bytes()))?;
        }
    }
    crate::db::write_in_dir_fd_nofollow(&fc_fd, None, bin_key, 0o755, false, |df| std::io::copy(&mut sf, df).map(|_| ()))?;
    Ok(true)
}

pub(crate) fn ensure_shared_fastcheck_out(shared_bin: &Path) {
    use std::os::unix::io::AsRawFd;
    let out_file = shared_bin.with_extension("out");
    let (Some(parent), Some(bin_leaf), Some(out_leaf)) = (
        shared_bin.parent(), shared_bin.file_name().and_then(|s| s.to_str()), out_file.file_name().and_then(|s| s.to_str()),
    ) else { return; };
    let (Ok(dir_fd), Ok(bin_c), Ok(out_c)) = (
        crate::shm_cache::open_staging_dir_nofollow(parent), crate::db::c_store_leaf(bin_leaf), crate::db::c_store_leaf(out_leaf),
    ) else { return; };
    if crate::db::open_regular_at_nofollow(dir_fd.as_raw_fd(), &bin_c).is_err() { return; }
    if let Ok((mut of, _)) = crate::db::open_regular_at_nofollow(dir_fd.as_raw_fd(), &out_c) {
        let mut existing = String::new();
        if std::io::Read::read_to_string(&mut of, &mut existing).is_ok() && is_valid_cached_fastcheck_out(&existing, true).is_some() { return; }
        let _ = crate::db::unlinkat_in_dir(&dir_fd, &out_c);
    }
    let mut attempt = 0;
    let out = loop {
        let mut cmd = Command::new(shared_bin);
        crate::module_builder::scrub_untrusted_env(&mut cmd);
        match cmd.output() {
            Ok(o) => break o,
            Err(e) if e.raw_os_error() == Some(26) && attempt < 10 => { attempt += 1; std::thread::sleep(std::time::Duration::from_millis(5 * attempt)); }
            Err(e) if e.raw_os_error() == Some(26) => return,
            Err(_) => { let _ = crate::db::unlinkat_in_dir(&dir_fd, &bin_c); return; }
        }
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    if out.status.success() && !stdout.trim().is_empty() { let _ = write_cached_fastcheck_out_in_dir(&dir_fd, out_leaf, true, &stdout); }
    else if !out.status.success() { let _ = crate::db::unlinkat_in_dir(&dir_fd, &out_c); }
    else { let _ = crate::db::unlinkat_in_dir(&dir_fd, &bin_c); }
}

pub fn run_or_read_cached_fastcheck_bin(store_root: &Path, bin_key: &str) -> Result<(bool, String, u128)> {
    let (run_t0, cached_bin, out_leaf) = (std::time::Instant::now(), store_root.join("fastcheck_bins").join(bin_key), format!("{bin_key}.out"));
    let _ = probe_store_fastcheck_bin_hit(store_root, bin_key)?;
    crate::db::open_store_regular_nofollow(store_root, &cached_bin)?;
    if let Some((raw, _)) = crate::db::read_in_store_subdir(store_root, "fastcheck_bins", &out_leaf)? {
        if let Some((ok, body)) = std::str::from_utf8(&raw).ok().and_then(|t| is_valid_cached_fastcheck_out(t, true)) {
            return Ok((ok, body.to_string(), run_t0.elapsed().as_micros().max(1)));
        }
        crate::db::unlink_in_store_subdir(store_root, "fastcheck_bins", &out_leaf, false)?;
    }
    let out = {
        let mut attempt = 0;
        loop {
            crate::db::open_store_regular_nofollow(store_root, &cached_bin)?;
            let mut cmd = Command::new(&cached_bin);
            crate::module_builder::scrub_untrusted_env(&mut cmd);
            match cmd.output() {
                Ok(o) => break o,
                Err(e) if e.raw_os_error() == Some(26) && attempt < 10 => { attempt += 1; std::thread::sleep(std::time::Duration::from_millis(5 * attempt)); }
                Err(e) => return Err(e.into()),
            }
        }
    };
    let (exec_us, ok, stdout) = (run_t0.elapsed().as_micros().max(1), out.status.success(), String::from_utf8_lossy(&out.stdout).to_string());
    if ok {
        let fc_fd = crate::db::open_store_subdir_fd(store_root, "fastcheck_bins", true)?;
        write_cached_fastcheck_out_in_dir(&fc_fd, &out_leaf, true, &stdout)?;
    }
    Ok((ok, stdout, exec_us))
}

pub fn save_compiled_bin_to_shared(staging: &Path, cgen_source: &str, compiled_bin: &Path) {
    use std::os::unix::io::AsRawFd;
    let Ok(sfd) = open_shared_bins_fd(staging, true) else { return; };
    let cgen_key = compute_fastcheck_binary_key(false, cgen_source);
    let sbin_leaf = format!("{cgen_key}.bin");
    let shared_bin = staging.join("fastcheck_shared_bins").join(&sbin_leaf);
    if crate::db::c_store_leaf(&sbin_leaf).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)).is_ok() {
        ensure_shared_fastcheck_out(&shared_bin);
        return;
    }
    let Ok((mut sf, _)) = crate::db::open_regular_nofollow(compiled_bin) else { return; };
    if crate::db::write_in_dir_fd_nofollow(&sfd, None, &sbin_leaf, 0o755, false, |df| std::io::copy(&mut sf, df).map(|_| ())).is_ok() {
        ensure_shared_fastcheck_out(&shared_bin);
    }
}

pub fn prewarm_shared_fastcheck_harness(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<()> {
    let tools = crate::module_builder::ToolchainExecutables::from_lean(lean_bin)?;
    let lean_bin = tools.lean.as_path();
    let mut env_vars = env_vars.clone();
    tools.apply_env(&mut env_vars);
    let env_vars = &env_vars;

    let staging = store.fast_staging_dir();
    let shared_bin = shared_fastcheck_cgen_path(&staging, FASTCHECK_PRELUDE_HARNESS);
    if let (Ok(sfd), Some(leaf)) = (open_shared_bins_fd(&staging, false), shared_bin.file_name().and_then(|s| s.to_str())) {
        use std::os::unix::io::AsRawFd;
        if crate::db::c_store_leaf(leaf).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)).is_ok() {
            ensure_shared_fastcheck_out(&shared_bin);
            return Ok(());
        }
    }

    let pid = std::process::id();
    let ts = next_tmp_id();
    let tmp_lean = crate::shm_cache::StagedTempFile::write(
        staging.join(format!("prewarm_fc_{}_{}.lean", pid, ts)),
        FASTCHECK_PRELUDE_HARNESS,
    )?;
    let tmp_c = crate::shm_cache::StagedTempFile::reserve(
        staging.join(format!("prewarm_fc_{}_{}.c", pid, ts)),
    )?;
    let tmp_bin = crate::shm_cache::StagedTempFile::reserve(
        staging.join(format!("prewarm_fc_{}_{}.bin", pid, ts)),
    )?;
    let out1 = Command::new(lean_bin)
        .arg(format!("--root={}", staging.display()))
        .arg("-c")
        .arg(&tmp_c)
        .arg(&tmp_lean)
        .current_dir(&staging)
        .envs(env_vars)
        .output()?;
    drop(tmp_lean);
    if out1.status.success() {
        if let Ok(out2) = compile_fastcheck_c_to_bin(lean_bin, &tmp_c, &tmp_bin, &staging, env_vars)
        {
            drop(tmp_c);
            if out2.status.success() {
                save_compiled_bin_to_shared(&staging, FASTCHECK_PRELUDE_HARNESS, &tmp_bin);
            }
        }
    }
    Ok(())
}
