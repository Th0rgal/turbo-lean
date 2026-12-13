use super::{UntrustedSandboxSpec, REQUEST_POLICY_KEYS, STRICT_STANDARD_AXIOMS_ENV};
use anyhow::{ensure, Context, Result};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(target_os = "linux")]
pub(super) fn sanitize_fds() -> std::io::Result<()> {
    // CLOEXEC preserves Rust's exec-error reporting pipe until successful exec.
    if unsafe {
        libc::syscall(
            libc::SYS_close_range,
            3u32,
            u32::MAX,
            libc::CLOSE_RANGE_CLOEXEC,
        )
    } == 0
    {
        return Ok(());
    }
    visit_open_fds(mark_cloexec)
}

#[cfg(target_os = "linux")]
fn mark_cloexec(fd: i32) -> std::io::Result<()> {
    if unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(())
}

// pre_exec: no allocation or libc directory locks after fork. Enumerating procfs
// includes inherited descriptors even above a subsequently lowered hard limit.
// Only this thread exists in the child, so even EBADF for a listed fd is fatal.
#[cfg(target_os = "linux")]
fn visit_open_fds(mut mark: impl FnMut(i32) -> std::io::Result<()>) -> std::io::Result<()> {
    use std::io::Error;
    use std::os::fd::{FromRawFd, OwnedFd};
    let dir = unsafe {
        libc::open(
            c"/proc/self/fd".as_ptr(),
            libc::O_DIRECTORY | libc::O_RDONLY | libc::O_CLOEXEC,
        )
    };
    if dir < 0 {
        return Err(Error::last_os_error());
    }
    let _guard = unsafe { OwnedFd::from_raw_fd(dir) };
    let mut buf = [0u8; 4096];
    loop {
        let n = unsafe { libc::syscall(libc::SYS_getdents64, dir, buf.as_mut_ptr(), buf.len()) };
        if n < 0 {
            return Err(Error::last_os_error());
        }
        if n == 0 {
            return Ok(());
        }
        let mut rest = &buf[..n as usize];
        let invalid = || Error::from_raw_os_error(libc::EIO);
        while !rest.is_empty() {
            // Linux getdents64 ABI: d_reclen at byte 16, d_name at byte 19.
            if rest.len() < 20 {
                return Err(invalid());
            }
            let len = u16::from_ne_bytes([rest[16], rest[17]]) as usize;
            let name = std::ffi::CStr::from_bytes_until_nul(rest.get(19..len).ok_or_else(invalid)?)
                .map_err(|_| invalid())?
                .to_bytes();
            if name != b"." && name != b".." {
                let fd = std::str::from_utf8(name)
                    .ok()
                    .and_then(|s| s.parse::<i32>().ok())
                    .filter(|fd| *fd >= 0)
                    .ok_or_else(invalid)?;
                if fd >= 3 {
                    mark(fd)?;
                }
            }
            rest = &rest[len..];
        }
    }
}

fn validate_mount(path: &Path, home: &Path) -> Result<()> {
    ensure!(
        path.is_absolute()
            && !home.starts_with(path)
            && !["/", "/tmp", "/proc", "/dev", "/etc", "/var", "/run", "/home"]
                .iter()
                .any(|p| Path::new(p).starts_with(path)),
        "unsafe sandbox mount {}",
        path.display()
    );
    Ok(())
}

fn search_path(raw: &str, snapshot: &Path, tc: &Path) -> Result<String> {
    let entries = std::env::split_paths(raw)
        .map(|p| {
            let path = fs::canonicalize(p)?;
            ensure!(
                path.is_dir() && (path == snapshot || path.starts_with(tc)),
                "unbound sandbox search path {}",
                path.display()
            );
            Ok(path)
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        entries.first().map(PathBuf::as_path) == Some(snapshot),
        "missing leading import snapshot"
    );
    std::env::join_paths(entries)?
        .into_string()
        .map_err(|_| anyhow::anyhow!("non-UTF8 sandbox path"))
}

const SANDBOX_STAGING_DIR: &str = "/tmp/turbo-lean-staging";

/// Only the verified closure, toolchain, worker and runtime libraries cross
/// the boundary. Never fall back to a live project tree on snapshot failure.
#[allow(clippy::too_many_arguments)]
pub(super) fn sandboxed_zygote_command(
    spec: &UntrustedSandboxSpec,
    toolchain: &str,
    zygote_bin: &Path,
    lean_bin: &Path,
    lean_path: &str,
    closure: Option<&super::MaterializedClosure>,
    worker_env: &std::collections::HashMap<String, String>,
    stack_kb: &str,
    rss_limit_mb: u64,
) -> Result<Command> {
    let project = &spec.project_dir;
    let bwrap = crate::module_builder::probe_bwrap_sandbox(project).ok_or_else(|| {
        anyhow::anyhow!(
            "Untrusted cut replay requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
        )
    })?;
    let cfg = crate::pr_verify::resolve_static_or_bare_project_config(
        project,
        &crate::lake_build::detect_toolchain(project),
    )?;
    ensure!(cfg!(target_os = "linux"), "sandbox requires Linux");
    let home = fs::canonicalize(std::env::var_os("HOME").context("missing HOME")?)?;
    for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        validate_mount(&fs::canonicalize(&pkg.pkg_root)?, &home)?;
    }
    let tc_prefix = fs::canonicalize(
        cfg.toolchain_lib
            .parent()
            .context("missing toolchain prefix")?,
    )?;
    let lean_bin = fs::canonicalize(lean_bin)?;
    let bin_dir = lean_bin.parent().context("invalid lean binary")?;
    ensure!(
        lean_bin.is_file() && bin_dir.parent() == Some(tc_prefix.as_path()),
        "lean outside selected toolchain"
    );
    ensure!(
        !bin_dir.as_os_str().as_encoded_bytes().contains(&b':'),
        "invalid PATH separator in toolchain"
    );
    let closure = closure.context("sandbox requires verified import snapshot")?;
    let snapshot = fs::canonicalize(&closure.dir)?;
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::metadata(&snapshot)?;
        ensure!(
            (meta.dev(), meta.ino()) == closure.dir_dev_ino,
            "sandbox snapshot directory changed"
        );
    }
    let zygote = fs::canonicalize(zygote_bin)?;
    ensure!(zygote.is_file(), "invalid zygote binary");
    let lean_path = search_path(lean_path, &snapshot, &tc_prefix)?;
    let mut vars = vec![
        ("HOME", "/tmp".to_string()),
        ("LEAN_NUM_THREADS", "4".to_string()),
        ("LEAN_STACK_SIZE_KB", stack_kb.to_string()),
        (
            "PATH",
            bin_dir
                .to_str()
                .context("invalid bin directory")?
                .to_owned(),
        ),
        ("LEAN", lean_bin.display().to_string()),
        ("LEAN_PATH", lean_path),
        ("LEAN_SYSROOT", tc_prefix.display().to_string()),
        ("TURBO_LEAN_WORKER_RSS_LIMIT_MB", rss_limit_mb.to_string()),
        ("TURBO_LEAN_STAGING_DIR", SANDBOX_STAGING_DIR.to_string()),
    ];
    if !toolchain.is_empty() && toolchain != "unknown" {
        vars.push(("ELAN_TOOLCHAIN", toolchain.trim().to_string()));
    }
    // The axiom policy the worker audits under has to cross the boundary.
    for key in REQUEST_POLICY_KEYS
        .into_iter()
        .chain([STRICT_STANDARD_AXIOMS_ENV])
    {
        if let Some(value) = worker_env.get(key) {
            vars.push((key, value.clone()));
        }
    }
    let mut cmd = Command::new(bwrap);
    cmd.env_clear().args([
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
        "--clearenv",
    ]);
    for (key, value) in &vars {
        cmd.arg("--setenv").arg(key).arg(value);
    }
    cmd.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
    cmd.args(["--dir", SANDBOX_STAGING_DIR]);
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let mut binds = vec![tc_prefix, snapshot, zygote.clone()];
    for dir in [
        "/usr/lib",
        "/usr/lib64",
        "/lib",
        "/lib64",
        "/etc/ld.so.cache",
        "/nix/store",
    ] {
        validate_mount(Path::new(dir), &home)?;
        cmd.args(["--ro-bind-try", dir, dir]);
    }
    binds.sort_by_key(|p| p.components().count());
    let mut mounted: Vec<PathBuf> = Vec::new();
    for path in binds {
        validate_mount(&path, &home)?;
        if !mounted.iter().any(|done| path.starts_with(done)) {
            cmd.arg("--ro-bind").arg(&path).arg(&path);
            mounted.push(path);
        }
    }
    cmd.args(["--chdir", "/tmp", "--"]).arg(zygote);
    Ok(cmd)
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::zygote::{eval_with_zygote_pool_for_target_axiom_audit, ZYGOTE_POOL};
    use std::os::unix::{
        fs::{symlink, PermissionsExt},
        process::CommandExt,
    };

    #[test]
    fn fd_fallback_propagates_errors_and_visits_high_descriptors() {
        let mut cmd = Command::new("/bin/true");
        unsafe {
            cmd.pre_exec(|| visit_open_fds(|_| Err(std::io::Error::from_raw_os_error(libc::EIO))));
        }
        assert_eq!(cmd.spawn().unwrap_err().raw_os_error(), Some(libc::EIO));
        let mut cmd = Command::new("/bin/true");
        unsafe {
            cmd.pre_exec(|| {
                let mut limit = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                limit.rlim_cur = limit.rlim_max.min(65538);
                if libc::setrlimit(libc::RLIMIT_NOFILE, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                let fd = libc::fcntl(
                    1,
                    libc::F_DUPFD,
                    if limit.rlim_cur > 65536 { 65536 } else { 3 },
                );
                if fd < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                visit_open_fds(mark_cloexec)?;
                if libc::fcntl(fd, libc::F_GETFD) != libc::FD_CLOEXEC {
                    return Err(std::io::Error::from_raw_os_error(libc::EIO));
                }
                Ok(())
            });
        }
        assert!(cmd.status().unwrap().success());
    }

    #[test]
    fn rejects_broad_mounts_and_canonicalizes_search_entries() -> Result<()> {
        let home = Path::new("/srv/users/ada");
        for bad in [
            "/",
            "/tmp",
            "/proc",
            "/dev",
            "/etc",
            "/var",
            "/run",
            "/home",
            "/srv",
            "/srv/users/ada",
        ] {
            assert!(validate_mount(Path::new(bad), home).is_err());
        }
        let dir = std::env::temp_dir().join(format!("cut_paths_{}", crate::pack::next_tmp_id()));
        fs::create_dir(&dir)?;
        let dir = dir.canonicalize()?;
        let snap = dir.join("snapshot");
        let tc = dir.join("tc");
        fs::create_dir(&snap)?;
        fs::create_dir(&tc)?;
        symlink(&snap, dir.join("link"))?;
        symlink("/tmp", dir.join("escape"))?;
        let path = |entry: &str| search_path(dir.join(entry).to_str().unwrap(), &snap, &tc);
        assert_eq!(path("link")?, snap.to_str().unwrap());
        assert!(path("escape").is_err());
        assert!(path("missing").is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    // Exercise the real dispatcher and Drop even on hosts that disable user namespaces.
    // The stand-in reads one request, starts a sleeper and either replies or stalls.
    #[test]
    fn ephemeral_worker_reaps_sleeper_on_reply_and_timeout() -> Result<()> {
        let _env = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _lock = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("cut_worker_{}", crate::pack::next_tmp_id()));
        let project = dir.join("proj");
        fs::create_dir_all(&project)?;
        fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        let env = crate::check::UntrustedCutEnv::resolve(&project, &project.join("Probe.lean"))?;
        let spec = UntrustedSandboxSpec {
            project_dir: project,
        };
        let store = crate::db::TurboStore::open(Some(&dir.join("store")))?;
        let worker = crate::zygote::ensure_zygote_binary(&store, &env.lean_bin, &env.env_vars)?;
        let wrapper = dir.join("bwrap");
        fs::write(
            &wrapper,
            r#"#!/bin/sh
set -eu
read -r request
/bin/sleep 120 &
echo "$$ $!" >> "${0%/*}/pids"
if [ ! -e "${0%/*}/timeout" ]; then
    echo "[TurboLean.ZygoteWorker] reply" >&2
    echo '{"ok":true,"import_ok":true,"env_cache_hit":false,"import_us":1,"elab_us":1,"errors":[]}'
fi
wait
"#,
        )?;
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700))?;
        let _override =
            crate::module_builder::ScopedTestBwrapOverride::set(wrapper.to_str().unwrap());
        let ctx = crate::zygote::resolve_zygote_context(
            &env.toolchain,
            &env.lean_path,
            &env.env_vars,
            &env.lean_bin,
            "",
        );
        let closure = ctx
            .closure
            .materialized
            .as_ref()
            .context("missing test snapshot")?;
        symlink(&env.lean_bin, dir.join("lean"))?;
        symlink(&worker, dir.join("worker"))?;
        let command = sandboxed_zygote_command(
            &spec,
            &env.toolchain,
            &dir.join("worker"),
            &dir.join("lean"),
            &closure.search_path,
            Some(closure),
            &env.env_vars,
            "262144",
            2048,
        )?;
        let args: Vec<_> = command.get_args().map(|s| s.to_str().unwrap()).collect();
        assert_eq!(
            &args[args.len() - 2..],
            &["--", worker.canonicalize()?.to_str().unwrap()]
        );
        assert!(args.windows(3).any(|w| w
            == [
                "--setenv",
                "LEAN",
                env.lean_bin.canonicalize().unwrap().to_str().unwrap()
            ]));
        assert!(args
            .windows(3)
            .any(|w| w == ["--ro-bind-try", "/nix/store", "/nix/store"]));
        assert!(!args.contains(&spec.project_dir.to_str().unwrap()));
        for i in 1..=3 {
            if i == 3 {
                fs::write(dir.join("timeout"), "")?;
            }
            let rep = eval_with_zygote_pool_for_target_axiom_audit(
                &store,
                &env.toolchain,
                &env.lean_path,
                &env.env_vars,
                &env.lean_bin,
                "theorem unique_cut : True := trivial",
                &["unique_cut".to_owned()],
                Some(if i == 3 { 2000 } else { 30000 }),
                &[],
                Some(&spec),
            )?;
            assert_eq!(rep.ok, i != 3, "{rep:?}");
            assert_eq!(rep.timed_out, i == 3, "{rep:?}");
            let pids = fs::read_to_string(dir.join("pids"))?;
            assert_eq!(pids.lines().count(), i);
            let pool = ZYGOTE_POOL.get().unwrap().lock().unwrap();
            assert!(pool.values().flatten().all(|w| !w.sandboxed));
            drop(pool);
            for pid in pids.split_whitespace() {
                let running = || {
                    fs::read_to_string(format!("/proc/{pid}/stat"))
                        .is_ok_and(|s| !s.contains(") Z "))
                };
                for _ in 0..100 {
                    if !running() {
                        break;
                    }
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
                assert!(!running(), "process {pid} survived sandbox teardown");
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
