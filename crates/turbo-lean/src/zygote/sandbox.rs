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

/// Environment toggle for unprivileged Linux Landlock filesystem/TCP defense-in-depth
/// (`"0"|"false"|"off"` disables; `"1"|"true"|"auto"` or unset enables when supported).
pub const SANDBOX_LANDLOCK_ENV: &str = "TURBO_LEAN_SANDBOX_LANDLOCK";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LandlockOutcome {
    Enforced { abi: u32 },
    Unsupported,
    Disabled,
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")
))]
mod landlock_raw {
    pub const SYS_LANDLOCK_CREATE_RULESET: libc::c_long = 444;
    pub const SYS_LANDLOCK_ADD_RULE: libc::c_long = 445;
    pub const SYS_LANDLOCK_RESTRICT_SELF: libc::c_long = 446;

    pub const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
    pub const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

    pub const ACCESS_FS_EXECUTE: u64 = 1 << 0;
    pub const ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
    pub const ACCESS_FS_READ_FILE: u64 = 1 << 2;
    pub const ACCESS_FS_READ_DIR: u64 = 1 << 3;
    pub const ACCESS_FS_TRUNCATE: u64 = 1 << 14;

    pub const ACCESS_NET_BIND_TCP: u64 = 1 << 0;
    pub const ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;

    #[repr(C)]
    pub struct LandlockRulesetAttr {
        pub handled_access_fs: u64,
        pub handled_access_net: u64,
    }

    #[repr(C, packed)]
    pub struct LandlockPathBeneathAttr {
        pub allowed_access: u64,
        pub parent_fd: i32,
    }

    pub fn handled_fs_for_abi(abi: u32) -> u64 {
        match abi {
            0 => 0,
            1 => (1u64 << 13) - 1,
            2 => (1u64 << 14) - 1,
            _ => (1u64 << 15) - 1, // ABI v3 & v4
        }
    }
}

/// Probe the highest Linux Landlock ABI supported by the running kernel, clamped to ABI v1..=v4.
pub fn probe_landlock_abi() -> Option<u32> {
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")
    ))]
    {
        let rc = unsafe {
            libc::syscall(
                landlock_raw::SYS_LANDLOCK_CREATE_RULESET,
                std::ptr::null::<libc::c_void>(),
                0usize,
                landlock_raw::LANDLOCK_CREATE_RULESET_VERSION,
            )
        };
        if rc >= 1 {
            Some((rc as u32).min(4))
        } else {
            None
        }
    }
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")
    )))]
    {
        None
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn parse_landlock_mode_from(raw: Option<&str>) -> Option<bool> {
    match raw.map(str::trim) {
        None | Some("") => None,
        Some(v) if v.eq_ignore_ascii_case("0") || v.eq_ignore_ascii_case("false") || v.eq_ignore_ascii_case("off") => Some(false),
        Some(_) => Some(true),
    }
}

/// Pre-allocated Landlock policy safe to apply inside `CommandExt::pre_exec` with zero post-fork
/// heap allocations.
#[derive(Debug, Clone)]
pub struct PreparedLandlockPolicy {
    entries: Vec<(std::ffi::CString, bool)>,
    restrict_tcp: bool,
}

impl PreparedLandlockPolicy {
    pub fn build(ro_paths: &[&Path], rw_paths: &[&Path], restrict_tcp: bool) -> Result<Self> {
        let mut entries = Vec::with_capacity(ro_paths.len() + rw_paths.len());
        let mut push_path = |p: &Path, writable: bool| -> Result<()> {
            #[cfg(unix)]
            {
                use std::os::unix::ffi::OsStrExt;
                let c = std::ffi::CString::new(p.as_os_str().as_bytes())
                    .with_context(|| format!("NUL byte in Landlock path `{}`", p.display()))?;
                entries.push((c, writable));
            }
            #[cfg(not(unix))]
            {
                let _ = (p, writable);
            }
            Ok(())
        };
        for p in ro_paths {
            push_path(p, false)?;
        }
        for p in rw_paths {
            push_path(p, true)?;
        }
        Ok(Self {
            entries,
            restrict_tcp,
        })
    }

    /// Apply this Landlock ruleset in the current process / post-`fork` child (`pre_exec`-safe:
    /// performs zero heap allocation). Gracefully returns `Ok(LandlockOutcome::Unsupported)` on
    /// kernels without Landlock enabled.
    pub fn apply_in_child(&self) -> std::io::Result<LandlockOutcome> {
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")
        ))]
        {
            use landlock_raw::*;
            let Some(abi) = probe_landlock_abi() else {
                return Ok(LandlockOutcome::Unsupported);
            };
            let handled_fs = handled_fs_for_abi(abi);
            let use_net = abi >= 4 && self.restrict_tcp;
            let attr = LandlockRulesetAttr {
                handled_access_fs: handled_fs,
                handled_access_net: if use_net {
                    ACCESS_NET_BIND_TCP | ACCESS_NET_CONNECT_TCP
                } else {
                    0
                },
            };
            let attr_size = if use_net { 16usize } else { 8usize };
            let ruleset_fd = unsafe {
                libc::syscall(
                    SYS_LANDLOCK_CREATE_RULESET,
                    &attr as *const LandlockRulesetAttr,
                    attr_size,
                    0u32,
                )
            };
            if ruleset_fd < 0 {
                let err = std::io::Error::last_os_error();
                if matches!(err.raw_os_error(), Some(libc::ENOSYS | libc::EOPNOTSUPP)) {
                    return Ok(LandlockOutcome::Unsupported);
                }
                return Err(err);
            }
            let rfd = ruleset_fd as libc::c_int;
            for (c_path, writable) in &self.entries {
                let pfd = unsafe { libc::open(c_path.as_ptr(), libc::O_PATH | libc::O_CLOEXEC) };
                if pfd < 0 {
                    let err = std::io::Error::last_os_error();
                    if err.raw_os_error() == Some(libc::ENOENT) {
                        continue;
                    }
                    unsafe { libc::close(rfd) };
                    return Err(err);
                }
                let mut st: libc::stat = unsafe { std::mem::zeroed() };
                let fstat_rc = unsafe { libc::fstat(pfd, &mut st) };
                if fstat_rc != 0 {
                    let err = std::io::Error::last_os_error();
                    unsafe {
                        libc::close(pfd);
                        libc::close(rfd);
                    }
                    return Err(err);
                }
                let is_dir = (st.st_mode & libc::S_IFMT) == libc::S_IFDIR;
                let allowed_access = match (*writable, is_dir) {
                    (false, true) => ACCESS_FS_EXECUTE | ACCESS_FS_READ_FILE | ACCESS_FS_READ_DIR,
                    (false, false) => ACCESS_FS_EXECUTE | ACCESS_FS_READ_FILE,
                    (true, true) => handled_fs,
                    (true, false) => {
                        (ACCESS_FS_EXECUTE
                            | ACCESS_FS_READ_FILE
                            | ACCESS_FS_WRITE_FILE
                            | ACCESS_FS_TRUNCATE)
                            & handled_fs
                    }
                };
                let rule = LandlockPathBeneathAttr {
                    allowed_access,
                    parent_fd: pfd,
                };
                let add_rc = unsafe {
                    libc::syscall(
                        SYS_LANDLOCK_ADD_RULE,
                        rfd,
                        LANDLOCK_RULE_PATH_BENEATH,
                        &rule as *const LandlockPathBeneathAttr,
                        0u32,
                    )
                };
                let add_err = if add_rc < 0 {
                    Some(std::io::Error::last_os_error())
                } else {
                    None
                };
                unsafe { libc::close(pfd) };
                if let Some(err) = add_err {
                    unsafe { libc::close(rfd) };
                    return Err(err);
                }
            }
            if unsafe { libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) } != 0 {
                let err = std::io::Error::last_os_error();
                unsafe { libc::close(rfd) };
                return Err(err);
            }
            let restrict_rc =
                unsafe { libc::syscall(SYS_LANDLOCK_RESTRICT_SELF, rfd, 0u32) };
            let restrict_err = if restrict_rc < 0 {
                Some(std::io::Error::last_os_error())
            } else {
                None
            };
            unsafe { libc::close(rfd) };
            if let Some(err) = restrict_err {
                if matches!(err.raw_os_error(), Some(libc::ENOSYS | libc::EOPNOTSUPP)) {
                    return Ok(LandlockOutcome::Unsupported);
                }
                return Err(err);
            }
            Ok(LandlockOutcome::Enforced { abi })
        }
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")
        )))]
        {
            Ok(LandlockOutcome::Unsupported)
        }
    }
}

// A filesystem-restricted process cannot perform bubblewrap's mount operations.
// Let bubblewrap finish first, then resolve the policy paths in its new namespace.
// Keep the launcher separate from the workload's library search path.
#[cfg(target_os = "linux")]
pub(crate) fn use_landlock() -> bool {
    parse_landlock_mode_from(std::env::var(SANDBOX_LANDLOCK_ENV).ok().as_deref())
        .unwrap_or_else(|| !crate::module_builder::is_test_bwrap_override_active())
        && probe_landlock_abi().is_some()
}

#[cfg(target_os = "linux")]
const LAUNCHER: &str = "/.turbo-lean-landlock";
#[cfg(target_os = "linux")]
pub(crate) const LANDLOCK_EXEC: &str = "__landlock-exec";

/// Caller appends `-- PROGRAM ARGS...`. Only mount the executable, never its parent.
#[cfg(target_os = "linux")]
pub(crate) fn append_landlock_launcher(
    cmd: &mut Command,
    ro: &[&Path],
    scratch: Option<&Path>,
    library_path: &str,
) -> Result<()> {
    let exe = std::env::current_exe()?;
    // Cargo's unit test harness cannot dispatch private CLI commands.
    #[cfg(test)]
    let exe = exe.ancestors().skip(1)
        .map(|dir| dir.join("turbo-lean"))
        .find(|path| path.is_file())
        .context("build the launcher first with cargo build -p turbo-lean")?;
    ensure!(exe.is_file(), "missing sandbox launcher {}", exe.display());
    cmd.arg("--ro-bind").arg(exe).arg(LAUNCHER)
        .args(["--", LAUNCHER, LANDLOCK_EXEC, library_path])
        .arg(scratch.unwrap_or(Path::new("")))
        .args(ro);
    Ok(())
}

#[cfg(target_os = "linux")]
pub(crate) fn landlock_exec(mut args: impl Iterator<Item = std::ffi::OsString>) -> Result<()> {
    use std::os::unix::process::CommandExt;
    let library_path = args.next().context("missing library path")?;
    let scratch = args.next().context("missing scratch path")?;
    let roots: Vec<_> = args.by_ref().take_while(|a| a != "--").collect();
    let program = args.next().context("missing Landlock workload")?;
    ensure!(Path::new(&program).is_absolute(), "expected absolute workload path");
    let mut ro = vec![Path::new("/usr"), Path::new("/bin"), Path::new("/lib"),
        Path::new("/lib64"), Path::new("/etc")];
    ro.extend(roots.iter().map(Path::new));
    let mut rw = vec![Path::new("/tmp"), Path::new("/proc"), Path::new("/dev")];
    if !scratch.is_empty() {
        rw.push(Path::new(&scratch));
    }
    let policy = PreparedLandlockPolicy::build(&ro, &rw, true)?;
    ensure!(
        matches!(policy.apply_in_child()?, LandlockOutcome::Enforced { .. }),
        "Landlock unavailable inside sandbox after successful host probe"
    );
    let mut child = Command::new(program);
    if !library_path.is_empty() {
        child.env("LD_LIBRARY_PATH", library_path);
    }
    Err(child.args(args).exec()).context("launch Landlock workload")
}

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
    let mut cmd = Command::new(&bwrap);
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
    cmd.args(["--chdir", "/tmp"]);
    #[cfg(target_os = "linux")]
    if use_landlock() {
        let mut ro = vec![Path::new("/nix/store")];
        ro.extend(mounted.iter().map(PathBuf::as_path));
        append_landlock_launcher(&mut cmd, &ro, None, "")?;
    }
    cmd.arg("--").arg(zygote);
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

    #[test]
    fn landlock_launcher_runs_after_bubblewrap_mounts() -> Result<()> {
        let _lock = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if probe_landlock_abi().is_none() {
            eprintln!("kernel does not support Landlock");
            return Ok(());
        }
        let project = std::env::current_dir()?;
        let bwrap = crate::module_builder::probe_bwrap_sandbox(&project);
        let mut cmd = Command::new(bwrap.as_deref().unwrap_or(Path::new("bwrap")));
        cmd.env_clear().args([
            "--unshare-all", "--new-session", "--die-with-parent", "--clearenv",
            "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
        ]);
        for dir in ["/usr", "/bin", "/lib", "/lib64", "/nix/store", "/etc/ld.so.cache"] {
            cmd.args(["--ro-bind-try", dir, dir]);
        }
        // Identical writable tmpfs mounts. Only /scratch is in the Landlock policy.
        cmd.args(["--tmpfs", "/scratch", "--tmpfs", "/unlisted", "--chdir", "/tmp"]);
        append_landlock_launcher(
            &mut cmd,
            &[Path::new("/nix/store")],
            Some(Path::new("/scratch")),
            "/usr/lib",
        )?;
        cmd.args([
            "--", "/bin/sh", "-ec",
            r#"test "$LD_LIBRARY_PATH" = /usr/lib
               test "$1" = "two words"
               echo ok > /tmp/ok
               echo ok > /scratch/ok
               test -d /unlisted
               if (echo unexpected > /unlisted/probe) 2>/dev/null; then
                   echo "unlisted tmpfs was writable" >&2
                   exit 1
               fi
               echo ready"#,
            "sh", "two words",
        ]);
        let args: Vec<_> = cmd.get_args().collect();
        let sep = args.iter().position(|a| *a == "--").unwrap();
        assert_eq!(args[sep + 1], LAUNCHER);
        assert_eq!(args[sep + 2], LANDLOCK_EXEC);
        assert!(args[..sep].contains(&std::ffi::OsStr::new("--tmpfs")));
        if bwrap.is_none() {
            ensure!(std::env::var_os("GITHUB_ACTIONS").is_none(), "CI requires real bubblewrap");
            eprintln!("bubblewrap unavailable for combined startup test");
            return Ok(());
        }
        let output = cmd.output()?;
        ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.stdout, b"ready\n");
        Ok(())
    }

    #[test]
    fn landlock_restricts_unlisted_paths_and_allows_granted_rw_hierarchy() -> Result<()> {
        let Some(abi) = probe_landlock_abi() else {
            return Ok(());
        };
        assert!((1..=4).contains(&abi), "clamped Landlock ABI must be in 1..=4, got {abi}");
        let dir = std::env::temp_dir().join(format!("landlock_test_{}", crate::pack::next_tmp_id()));
        let allowed = dir.join("allowed");
        let forbidden = dir.join("forbidden");
        fs::create_dir_all(&allowed)?;
        fs::create_dir_all(&forbidden)?;
        let secret = forbidden.join("secret.txt");
        fs::write(&secret, "top-secret\n")?;
        let out_ok = allowed.join("ok.txt");

        let policy = PreparedLandlockPolicy::build(
            &[
                Path::new("/bin"),
                Path::new("/usr"),
                Path::new("/lib"),
                Path::new("/lib64"),
                Path::new("/etc"),
                Path::new("/nix"),
            ],
            &[allowed.as_path(), Path::new("/dev")],
            true,
        )?;
        let script = format!(
            "echo allowed > {:?} && ! cat {:?} >/dev/null 2>&1 && ! touch {:?}/evil 2>/dev/null",
            out_ok, secret, forbidden
        );
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c").arg(&script);
        unsafe {
            cmd.pre_exec(move || {
                match policy.apply_in_child()? {
                    LandlockOutcome::Enforced { .. } => Ok(()),
                    other => Err(std::io::Error::other(format!("unexpected {other:?}"))),
                }
            });
        }
        let status = cmd.status()?;
        let ok_contents = fs::read_to_string(&out_ok).unwrap_or_default();
        let evil_exists = forbidden.join("evil").exists();
        let _ = fs::remove_dir_all(&dir);
        assert!(status.success(), "Landlock child check failed: {status}");
        assert_eq!(ok_contents.trim(), "allowed");
        assert!(!evil_exists, "Landlock failed to block write to forbidden directory");
        Ok(())
    }
}
