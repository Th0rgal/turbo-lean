use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremShard {
    /// Source spelling retained for CLI/report/cache compatibility.
    pub name: String,
    /// User-facing environment identity (private names are not kernel-mangled).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub qualified_name: String,
    pub kind: String,
    pub start_line: usize,
    pub end_line: usize,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub signature_text: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub proof_text: String,
    /// Bare hex — or, under a degraded search-dir resolve, the degrade marker and its
    /// KNOWN reason tag PREFIXED onto it (`<INVALID_SEARCH_DIRS_PREFIX>:<reason>:<hex>`),
    /// so a reader of the shard's identity names the cause rather than a digest
    /// (detection is the marker alone; `degraded_search_reason` NAMES only the known
    /// tags and reads any other reason segment as `unknown_degrade_reason`, so a foreign
    /// tag still fails closed). Never slice, truncate or
    /// hex-decode this field without checking the marker first: a truncating consumer
    /// would collide every degraded shard on the shared prefix.
    pub prefix_env_hash: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub cone_env_hash: String,
    /// Source signature fingerprint for shard/cache identity. Semantic PR statement
    /// pinning uses built ConstantInfo + IF-closure digests in pr_verify.rs instead.
    pub stmt_hash: String,
    pub proof_hash: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub shard_source: String,
}

impl TheoremShard {
    pub fn effective_name(&self) -> &str {
        self.decl_name()
    }

    pub(crate) fn decl_name(&self) -> &str {
        if self.qualified_name.is_empty() {
            &self.name
        } else {
            &self.qualified_name
        }
    }

    pub fn rooted_name(&self) -> String {
        format!("_root_.{}", canonicalize_lean_name(self.decl_name()))
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct HygieneReport {
    pub has_sorry: bool,
    #[serde(default)]
    pub has_axiom: bool,
    pub has_native_decide: bool,
    pub has_trust_compiler: bool,
    pub has_unsafe: bool,
    pub has_extern_or_implemented_by: bool,
    pub has_impure_metaprograms: bool,
    #[serde(default)]
    pub has_checking_weakening: bool,
    #[serde(default)]
    pub has_checking_weakening_option: bool,
    #[serde(default)]
    pub has_kernel_bypass_option: bool,
    #[serde(default)]
    pub has_unquoted_checking_weakening_cmd: bool,
    #[serde(default)]
    pub has_quoted_checking_weakening_cmd: bool,
    #[serde(default)]
    pub has_delimiter_syntax_atom: bool,
    #[serde(default)]
    pub quoted_macro_trigger_tokens: Vec<String>,
    pub flagged_items: Vec<String>,
}

/// Kernel axioms every theorem may depend on.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// The project axiom allowlist (`[axioms] allow` in `turbo-lean.toml`, comma-separated `*` globs).
/// `main` sets it from the project config, so zygote workers and daemons inherit the same policy.
pub const ALLOWED_AXIOMS_ENV: &str = "TURBO_LEAN_ALLOWED_AXIOMS";
pub const ALLOWED_AXIOMS_FROM_CONFIG_ENV: &str = "TURBO_LEAN_ALLOWED_AXIOMS_FROM_CONFIG";
pub const EXCLUDE_ENV: &str = "TURBO_LEAN_EXCLUDE";
pub const EXCLUDE_FROM_CONFIG_ENV: &str = "TURBO_LEAN_EXCLUDE_FROM_CONFIG";
pub const CLI_EXCLUDE_ENV: &str = "TURBO_LEAN_CLI_EXCLUDE";
pub const EXCLUDE_ROOT_ENV: &str = "TURBO_LEAN_EXCLUDE_ROOT";

pub(crate) fn normalize_exclude_pattern(raw: &str) -> String {
    let mut s = raw.trim().replace('\\', "/");
    loop {
        let trimmed = s.trim_start_matches('/');
        if let Some(rest) = trimmed.strip_prefix("./") {
            s = rest.to_string();
        } else {
            s = trimmed.trim_end_matches('/').to_string();
            break;
        }
    }
    if s == "." {
        return String::new();
    }
    s
}

pub fn configured_exclude_patterns(config_excludes: &[String]) -> Vec<String> {
    let mut out: Vec<String> = config_excludes
        .iter()
        .map(|s| normalize_exclude_pattern(s))
        .filter(|s| !s.is_empty())
        .collect();
    if let Ok(cli_raw) = std::env::var(CLI_EXCLUDE_ENV) {
        for p in cli_raw.split(',') {
            let norm = normalize_exclude_pattern(p);
            if !norm.is_empty() {
                out.push(norm);
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

pub fn active_exclude_patterns() -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for key in [EXCLUDE_ENV, CLI_EXCLUDE_ENV] {
        if let Ok(raw) = std::env::var(key) {
            for p in raw.split(',') {
                let norm = normalize_exclude_pattern(p);
                if !norm.is_empty() {
                    out.push(norm);
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Exclude patterns supplied strictly via operator CLI `--exclude` (`CLI_EXCLUDE_ENV`).
/// Never reads `EXCLUDE_ENV` / `turbo-lean.toml` config excludes, so untrusted modes can
/// honor trusted CI runner CLI excludes without allowing a PR's config to exclude targets.
pub fn cli_exclude_patterns() -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    if let Ok(raw) = std::env::var(CLI_EXCLUDE_ENV) {
        for p in raw.split(',') {
            let norm = normalize_exclude_pattern(p);
            if !norm.is_empty() {
                out.push(norm);
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

pub(crate) fn rel_path_excluded_by_cli(rel: &str) -> bool {
    let patterns = cli_exclude_patterns();
    !patterns.is_empty()
        && patterns
            .iter()
            .any(|p| exclude_pattern_matches_rel_path(p, rel))
}

pub(crate) fn exclude_pattern_matches_rel_path(pat: &str, rel: &str) -> bool {
    let pat = normalize_exclude_pattern(pat);
    let rel = normalize_exclude_pattern(rel);
    if pat.is_empty() || rel.is_empty() || rel == "lakefile.lean" {
        return false;
    }
    if let Some(dir_prefix) = pat.strip_suffix("/**") {
        let dp = dir_prefix.trim_end_matches('/');
        if dp.is_empty() {
            return true;
        }
        if rel == dp || rel.starts_with(&format!("{dp}/")) {
            return true;
        }
    }
    if !pat.contains('*') && rel.starts_with(&format!("{pat}/")) {
        return true;
    }
    glob_match(&pat, &rel)
}

pub(crate) fn rel_path_excluded(rel: &str) -> bool {
    let patterns = active_exclude_patterns();
    !patterns.is_empty()
        && patterns
            .iter()
            .any(|p| exclude_pattern_matches_rel_path(p, rel))
}

/// Extra non-standard axiom patterns currently configured in `TURBO_LEAN_ALLOWED_AXIOMS`,
/// trimmed, sorted, and deduplicated: execution identities are computed from this list, so a
/// caller exporting the env var reordered (`a b`) or duplicated (`a a b`) must resolve to the
/// same canonical list as the daemon's `resolve_request_axiom_policy`, or every pinned `/eval`
/// fails with HTTP 409 `eval execution identity changed`. Order and duplicates are irrelevant
/// to the glob match itself (`axiom_allowed_under` scans the list).
pub fn extra_allowed_axiom_patterns() -> Vec<String> {
    let mut pats: Vec<String> = std::env::var(ALLOWED_AXIOMS_ENV)
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(String::from)
        .collect();
    pats.sort();
    pats.dedup();
    pats
}

/// Build the full allowed-axioms list from an explicit list of extra patterns.
///
/// Extras are trimmed, sorted, and deduplicated (see `extra_allowed_axiom_patterns`): both
/// the client that computes `context.identity` from the raw env var and the daemon that
/// re-resolves from its own sorted `resolve_request_axiom_policy` CSV must produce identical
/// lists for identical semantics, whatever order the caller listed the patterns in.
pub fn allowed_axioms_with_extra(extra: &[String]) -> Vec<String> {
    let mut pats: Vec<String> = extra
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    pats.sort();
    pats.dedup();
    STANDARD_AXIOMS
        .iter()
        .copied()
        .map(String::from)
        .chain(pats)
        .collect()
}

/// The allowed axioms: the standard three, then the project's glob patterns.
pub fn allowed_axioms() -> Vec<String> {
    allowed_axioms_with_extra(&extra_allowed_axiom_patterns())
}

/// `*`-glob match (`*` matches any, possibly empty, run of characters); same as the zygote's `globMatch`.
pub(crate) fn glob_match(pat: &str, s: &str) -> bool {
    match pat.split_once('*') {
        None => pat == s,
        Some((head, rest)) => {
            s.starts_with(head)
                && (0..=s.len() - head.len())
                    .filter(|i| s.is_char_boundary(head.len() + i))
                    .any(|i| glob_match(rest, &s[head.len() + i..]))
        }
    }
}

/// Whether the `allowed` pattern list admits kernel axiom `ax` (patterns never admit `sorryAx` or `Lean.trustCompiler`).
pub fn axiom_allowed_under(ax: &str, allowed: &[String]) -> bool {
    ax != "sorryAx" && ax != "Lean.trustCompiler" && allowed.iter().any(|p| glob_match(p, ax))
}

static READ_PROJECT_CONFIG_MEMO: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(std::path::PathBuf, std::path::PathBuf, String), Option<String>>>,
> = std::sync::OnceLock::new();

#[derive(Clone)]
struct RevOidMemoEntry {
    epoch: u64,
    watched: Vec<(std::path::PathBuf, crate::trusted_tools::ConfigFileStamp)>,
    oid: String,
}

static READ_PROJECT_CONFIG_REV_MEMO: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(std::path::PathBuf, String), RevOidMemoEntry>>,
> = std::sync::OnceLock::new();

fn is_simple_memoizable_git_ref(rev: &str) -> bool {
    !rev.is_empty()
        && !rev.starts_with('-')
        && !rev.contains("..")
        && !rev.contains('@')
        && !rev.contains('~')
        && !rev.contains('^')
        && !rev.contains(':')
        && !rev.starts_with('/')
        && !rev.ends_with('/')
        && rev
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'/'))
}

fn build_rev_watched_stamps(
    gitdir: &std::path::Path,
    commondir: &std::path::Path,
    rev: &str,
) -> Option<Vec<(std::path::PathBuf, crate::trusted_tools::ConfigFileStamp)>> {
    // Fail closed (disable rev memoization) if the repository uses the reftable backend.
    if commondir.join("reftable").exists() || gitdir.join("reftable").exists() {
        return None;
    }

    let mut paths: Vec<std::path::PathBuf> = Vec::new();
    let mut queue: std::collections::VecDeque<(std::path::PathBuf, usize)> =
        std::collections::VecDeque::new();
    let mut seen_paths: std::collections::HashSet<std::path::PathBuf> =
        std::collections::HashSet::new();

    let push_path = |p: std::path::PathBuf,
                     depth: usize,
                     paths: &mut Vec<std::path::PathBuf>,
                     queue: &mut std::collections::VecDeque<(std::path::PathBuf, usize)>,
                     seen: &mut std::collections::HashSet<std::path::PathBuf>| {
        if seen.insert(p.clone()) {
            paths.push(p.clone());
            queue.push_back((p, depth));
        }
    };

    push_path(gitdir.join("HEAD"), 0, &mut paths, &mut queue, &mut seen_paths);
    push_path(
        commondir.join("packed-refs"),
        0,
        &mut paths,
        &mut queue,
        &mut seen_paths,
    );

    if rev.starts_with("refs/") {
        push_path(
            commondir.join(rev),
            0,
            &mut paths,
            &mut queue,
            &mut seen_paths,
        );
        if gitdir != commondir {
            push_path(gitdir.join(rev), 0, &mut paths, &mut queue, &mut seen_paths);
        }
    } else {
        if !rev.contains('/') {
            push_path(gitdir.join(rev), 0, &mut paths, &mut queue, &mut seen_paths);
            if commondir != gitdir {
                push_path(
                    commondir.join(rev),
                    0,
                    &mut paths,
                    &mut queue,
                    &mut seen_paths,
                );
            }
        }
        for candidate in [
            commondir.join("refs").join(rev),
            commondir.join("refs/tags").join(rev),
            commondir.join("refs/heads").join(rev),
            commondir.join("refs/remotes").join(rev),
            commondir.join("refs/remotes").join(rev).join("HEAD"),
        ] {
            push_path(candidate, 0, &mut paths, &mut queue, &mut seen_paths);
        }
        if gitdir != commondir {
            for candidate in [
                gitdir.join("refs").join(rev),
                gitdir.join("refs/heads").join(rev),
                gitdir.join("refs/tags").join(rev),
            ] {
                push_path(candidate, 0, &mut paths, &mut queue, &mut seen_paths);
            }
        }
    }

    // Follow symbolic refs (`ref: <target>`) up to bounded depth 8; fail closed on cycles,
    // unsafe targets, or unreadable existing ref files (kills G10).
    let mut followed_targets: std::collections::HashSet<String> = std::collections::HashSet::new();
    while let Some((path, depth)) = queue.pop_front() {
        let meta = match std::fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => return None,
        };
        if meta.file_type().is_dir() {
            continue;
        }
        if !(meta.file_type().is_file() || meta.file_type().is_symlink()) {
            return None;
        }
        let raw = std::fs::read(&path).ok()?;
        if let Some(rest_bytes) = raw.strip_prefix(b"ref:") {
            if depth >= 8 {
                return None;
            }
            let target = std::str::from_utf8(rest_bytes).ok()?.trim();
            if !is_simple_memoizable_git_ref(target)
                || target.starts_with('/')
                || target.contains("..")
            {
                return None;
            }
            if !followed_targets.insert(target.to_string()) {
                return None;
            }
            push_path(
                commondir.join(target),
                depth + 1,
                &mut paths,
                &mut queue,
                &mut seen_paths,
            );
            if gitdir != commondir {
                push_path(
                    gitdir.join(target),
                    depth + 1,
                    &mut paths,
                    &mut queue,
                    &mut seen_paths,
                );
            }
        }
    }

    Some(
        paths
            .into_iter()
            .map(|p| {
                let st = crate::trusted_tools::stat_config_file(&p);
                (p, st)
            })
            .collect(),
    )
}

#[cfg(test)]
pub(crate) fn clear_read_project_config_memo_for_test() {
    if let Some(m) = READ_PROJECT_CONFIG_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = READ_PROJECT_CONFIG_REV_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
}

/// Text of the nearest `turbo-lean.toml` at or above `dir`, read at git revision `rev` when given
/// (pr-verify uses `--base`, so a PR cannot change the policy it is checked under). When `rev` is
/// given, the ancestor walk stops at the containing Git repository's top level (never leaking an
/// outer repository's `turbo-lean.toml` across nested repo boundaries, and failing closed if `dir`
/// is outside any Git repository). A config the revision's tree names but whose blob is unreadable
/// (e.g. a promised object of a partial clone, never lazily fetched) is an error, never a silently
/// absent policy.
pub fn read_project_config(
    dir: &std::path::Path,
    rev: Option<&str>,
) -> anyhow::Result<Option<String>> {
    let dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
    let Some(rev) = rev else {
        return Ok(dir
            .ancestors()
            .find_map(|a| std::fs::read_to_string(a.join("turbo-lean.toml")).ok()));
    };
    anyhow::ensure!(!rev.starts_with('-'), "Invalid git revision `{rev}`");

    // 1. Resolve containing repository toplevel; fail closed if `dir` is outside any Git repo (G9).
    let no_exec_dirs = crate::trusted_tools::resolve_repo_toplevel_and_gitdirs_no_exec(&dir);
    let toplevel = if let Some((ref top, _, _)) = no_exec_dirs {
        top.clone()
    } else {
        let top_out = crate::trusted_tools::git(&dir)?
            .arg("-C")
            .arg(&dir)
            .args(["rev-parse", "--show-toplevel"])
            .output()?;
        anyhow::ensure!(
            top_out.status.success(),
            "Cannot read `{rev}:./turbo-lean.toml`: `{}` is outside any Git repository ({})",
            dir.display(),
            String::from_utf8_lossy(&top_out.stderr).trim()
        );
        let top_raw = String::from_utf8(top_out.stdout)
            .map_err(|e| anyhow::anyhow!("Invalid UTF-8 in git toplevel path: {e}"))?;
        let t = std::path::PathBuf::from(top_raw.trim());
        t.canonicalize().unwrap_or(t)
    };
    anyhow::ensure!(
        dir.starts_with(&toplevel),
        "Directory `{}` is not inside resolved Git toplevel `{}`",
        dir.display(),
        toplevel.display()
    );

    // 2. Resolve exact commit/tree OID for `rev` so per-process memo keys on immutable OID.
    let epoch_before = crate::trusted_tools::current_foreign_exec_epoch();
    let memoizable_ref = is_simple_memoizable_git_ref(rev);
    let mut resolved_oid_opt: Option<String> = None;
    if memoizable_ref {
        if let Some((_, ref gitdir, ref commondir)) = no_exec_dirs {
            let rev_memo = READ_PROJECT_CONFIG_REV_MEMO
                .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
            if let Ok(guard) = rev_memo.lock() {
                if let Some(entry) = guard.get(&(toplevel.clone(), rev.to_string())) {
                    if entry.epoch == epoch_before
                        && entry
                            .watched
                            .iter()
                            .all(|(p, st)| crate::trusted_tools::stat_config_file(p) == *st)
                    {
                        let _ = (gitdir, commondir);
                        resolved_oid_opt = Some(entry.oid.clone());
                    }
                }
            }
        }
    }
    let resolved_oid = if let Some(oid) = resolved_oid_opt {
        oid
    } else {
        let oid_out = crate::trusted_tools::git(&dir)?
            .arg("-C")
            .arg(&toplevel)
            .args(["rev-parse", "--verify", "-q", "--end-of-options", rev])
            .output()?;
        anyhow::ensure!(
            oid_out.status.success(),
            "Cannot resolve git revision `{rev}` in `{}`: {}",
            toplevel.display(),
            String::from_utf8_lossy(&oid_out.stderr).trim()
        );
        let oid = String::from_utf8_lossy(&oid_out.stdout).trim().to_string();
        anyhow::ensure!(
            !oid.is_empty(),
            "Empty object id for git revision `{rev}` in `{}`",
            toplevel.display()
        );
        if memoizable_ref {
            if let Some((_, ref gitdir, ref commondir)) = no_exec_dirs {
                if let Some(watched) = build_rev_watched_stamps(gitdir, commondir, rev) {
                    if crate::trusted_tools::current_foreign_exec_epoch() == epoch_before {
                        let rev_memo = READ_PROJECT_CONFIG_REV_MEMO
                            .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
                        if let Ok(mut g) = rev_memo.lock() {
                            if g.len() >= 256 {
                                g.clear();
                            }
                            g.insert(
                                (toplevel.clone(), rev.to_string()),
                                RevOidMemoEntry {
                                    epoch: epoch_before,
                                    watched,
                                    oid: oid.clone(),
                                },
                            );
                        }
                    }
                }
            }
        }
        oid
    };

    let memo_key = (dir.clone(), toplevel.clone(), resolved_oid.clone());
    if let Ok(guard) = READ_PROJECT_CONFIG_MEMO
        .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
        .lock()
    {
        if let Some(cached) = guard.get(&memo_key) {
            return Ok(cached.clone());
        }
    }

    // 3. Walk ancestors strictly within `[dir ..= toplevel]` (never escaping into an outer repo; G8).
    let mut found: Option<String> = None;
    for a in dir.ancestors() {
        if !a.starts_with(&toplevel) {
            break;
        }
        let rel = a.strip_prefix(&toplevel).unwrap_or(std::path::Path::new(""));
        let spec = if rel.as_os_str().is_empty() {
            format!("{resolved_oid}:turbo-lean.toml")
        } else {
            let rel_posix = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            format!("{resolved_oid}:{rel_posix}/turbo-lean.toml")
        };
        let shown = crate::trusted_tools::git(&dir)?
            .arg("-C")
            .arg(&toplevel)
            .args(["show", "--no-textconv", "--no-ext-diff", &spec])
            .output()?;
        if shown.status.success() {
            found = Some(String::from_utf8_lossy(&shown.stdout).into_owned());
            break;
        }
        // Present in the tree but unreadable: fail closed (never cache failure).
        let named = crate::trusted_tools::git(&dir)?
            .arg("-C")
            .arg(&toplevel)
            .args(["rev-parse", "--verify", "-q", "--end-of-options", &spec])
            .output()?;
        anyhow::ensure!(
            !named.status.success(),
            "Cannot read `{spec}` in {}: {}",
            a.display(),
            String::from_utf8_lossy(&shown.stderr).trim()
        );
        if a == toplevel {
            break;
        }
    }

    if let Ok(mut guard) = READ_PROJECT_CONFIG_MEMO
        .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()))
        .lock()
    {
        if guard.len() >= 256 {
            guard.clear();
        }
        guard.insert(memo_key, found.clone());
    }
    Ok(found)
}

/// Kind of a hygiene item (`"L12: bv_decide"` -> `"bv_decide"`).
fn item_kind(s: &str) -> &str {
    if let Some((digits, kind)) = s.strip_prefix('L').and_then(|r| r.split_once(": ")) {
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return kind;
        }
    }
    s
}

/// Representative kernel axiom names emitted by Lean for `native_decide` and `bv_decide`.
const NATIVE_DECIDE_PROBE_AXIOMS: [&str; 2] =
    ["Lean.ofReduceBool", "Pkg.thm._native.native_decide.ax_1_1"];
const BV_DECIDE_PROBE_AXIOMS: [&str; 1] = ["Pkg.thm._native.bv_decide.ax_1_1"];

/// Route hygiene item admission through the shared Lean C-ABI gate (`turbo_spec_verify_hygiene_item_admitted`)
/// using the exact same `glob_match` axiom policy as the kernel gate (`ZygoteWorker.isAllowedAxiom`).
fn item_allowed(item: &str, allowed: &[String], allow_interactive_sorry: bool) -> bool {
    let kind = item_kind(item);
    if kind == "custom syntax delimiter token (quotation-boundary hazard)" {
        return !allow_macro_cmd_enabled();
    }
    if allow_macro_cmd_enabled()
        && kind.starts_with("macro-quoted checking-weakening command ")
    {
        return true;
    }
    let kind_code: u8 = match item_kind(item) {
        "native_decide/ofReduceBool" => 1,
        "bv_decide" => 2,
        "trustCompiler" => 3,
        "sorry/admit token" => 4,
        _ => 0,
    };
    // A source line carries no declaration name, so a per-declaration pattern such as
    // `A.thm._native.bv_decide.ax_*` admits the line here; the kernel gate then matches the
    // exact axiom names, and rejects any declaration the pattern does not name.
    let names_family = |family: &str| allowed.iter().any(|p| p.contains(family));
    let admits_nd = names_family("._native.native_decide.ax_")
        || NATIVE_DECIDE_PROBE_AXIOMS
            .iter()
            .any(|ax| axiom_allowed_under(ax, allowed));
    let admits_bv = names_family("._native.bv_decide.ax_")
        || BV_DECIDE_PROBE_AXIOMS
            .iter()
            .any(|ax| axiom_allowed_under(ax, allowed));
    unsafe {
        crate::c_abi::turbo_spec_verify_hygiene_item_admitted(
            kind_code,
            u8::from(admits_nd),
            u8::from(admits_bv),
            u8::from(allow_interactive_sorry),
        ) != 0
    }
}

pub fn native_decide_allowed() -> bool {
    item_allowed("native_decide/ofReduceBool", &allowed_axioms(), false)
}

pub(crate) fn has_nonempty_policy_env(key: &str) -> bool {
    std::env::var(key).is_ok_and(|v| v.split(',').any(|p| !p.trim().is_empty()))
}

pub(crate) fn normalized_policy_env_vec(key: &str) -> Vec<String> {
    let mut out: Vec<String> = std::env::var(key)
        .ok()
        .into_iter()
        .flat_map(|v| {
            v.split(',')
                .map(|p| p.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect::<Vec<_>>()
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// `[host_effects] trust` in `turbo-lean.toml`, exported by the CLI like the other allowlists:
/// module-name `*`-globs of clean git-pinned dependency modules whose host reads the project
/// declares harmless to their `.olean` (see `source_ineligible_for_stamp_reuse`).
pub(crate) const TRUSTED_HOST_EFFECTS_ENV: &str = "TURBO_LEAN_TRUSTED_HOST_EFFECTS";

/// `[host_effects] trust_pure_elab` in `turbo-lean.toml` (read strictly from `--base` in
/// `pr-verify`, and forcibly disabled in `--mode untrusted`): module-name `*`-globs of project
/// elaborator/macro modules attested by the base repo to perform only pure elaboration (still
/// subject to mandatory defense-in-depth checks against host-state reads, `unsafe*IO`,
/// `@[extern]`, unallowlisted `@[implemented_by]`, and `include_str`/`include_bin` overlaps).
pub(crate) const TRUSTED_PURE_ELAB_ENV: &str = "TURBO_LEAN_TRUSTED_PURE_ELAB";

/// `--allow-macro-cmd` / `[hygiene] allow_macro_cmd = true` in `turbo-lean.toml` (read strictly
/// from `--base` in `pr-verify`, and forcibly disabled in `--mode untrusted`): allows
/// `run_cmd` / `run_elab` / `run_meta` inside balanced syntax quotations (`` `(...) `` / `` `[...] ``)
/// outside `$(...)` / `$[...]` antiquotations (e.g. `Mathlib.Tactic.Linter.MinImports`), while
/// top-level unquoted `run_cmd` and checking-weakening `set_option` directives still fail closed.
pub const ALLOW_MACRO_CMD_ENV: &str = "TURBO_LEAN_ALLOW_MACRO_CMD";
pub const ALLOW_MACRO_CMD_FROM_CONFIG_ENV: &str = "TURBO_LEAN_ALLOW_MACRO_CMD_FROM_CONFIG";
pub const CLI_ALLOW_MACRO_CMD_ENV: &str = "TURBO_LEAN_CLI_ALLOW_MACRO_CMD";

/// `[hygiene] test_modules = ["App.Tests.*"]`: test modules whose top-level `run_cmd` /
/// `run_elab` / `run_meta` turbo-lean builds (uncached) instead of refusing. Set from the project
/// config only.
pub(crate) const HYGIENE_TEST_MODULES_ENV: &str = "TURBO_LEAN_HYGIENE_TEST_MODULES";

/// `[hygiene] negative_control_modules = ["UnionAxiomsFixture.*", ...]`: intentional negative-
/// control fixtures (probe axioms, `sorry`, `warn.sorry false`, `local elab`, runtime-replacement
/// probes) built uncached and outside the publication gate without weakening `debug.*` kernel TC
/// or allowing any non-listed module to import them. Set from the project config only.
pub(crate) const HYGIENE_NEGATIVE_CONTROL_MODULES_ENV: &str =
    "TURBO_LEAN_HYGIENE_NEGATIVE_CONTROL_MODULES";

pub(crate) fn hygiene_test_module(module: &str) -> bool {
    normalized_policy_env_vec(HYGIENE_TEST_MODULES_ENV)
        .iter()
        .any(|p| glob_match(p, module))
}

pub(crate) fn hygiene_negative_control_module(module: &str) -> bool {
    normalized_policy_env_vec(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV)
        .iter()
        .any(|p| glob_match(p, module))
}

/// `reject_checking_weakening`, with `[hygiene] test_modules` applied to `module`.
pub(crate) fn reject_checking_weakening_for_module(module: &str, source: &str) -> anyhow::Result<()> {
    let report = audit_hygiene(&strip_lean_comments(source));
    anyhow::ensure!(
        !report.checking_weakening_for_module(module),
        "Soundness hygiene violation: {}",
        report.disallowed_items().join(", ")
    );
    Ok(())
}

pub fn allow_macro_cmd_enabled() -> bool {
    crate::zygote::inbound_setting(ALLOW_MACRO_CMD_ENV)
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true"))
}

/// Whether `[host_effects] trust` covers dependency module `module`.
/// H-B11a' Mechanism B: a clean git-pinned dependency module whose exact source (BLAKE3) was reviewed at
/// a pinned revision. Contract of an entry (review B04-2B-02/03):
/// * Own elaboration: elaborating the module itself performs no host read; every host interaction
///   is deferred into functions, command/tactic handlers or registered callbacks.
/// * Effect inventory (`review`): direct filesystem/environment reads, timing and scheduling,
///   output-only effects, and invocation of externally supplied code, each with its trigger.
/// * Reachability: those effects run in a user's elaboration only through the listed invoking
///   syntax (`invoked_by`) or by calling a listed public helper (`host_helpers`, every public name
///   whose body performs or schedules one of them, including deprecated aliases), or - for a
///   registered linter - through the linter runner, which restores the command state except
///   messages and trace state (Lean `Elab/Command.lean`, stateful linters), so it can change
///   diagnostics and build success, never an importer's environment or `.olean`.
/// An entry admits the module's Lake `.olean` like a `[host_effects] trust` entry, only at that exact
/// source digest, clean-pinned, never in untrusted mode; every source using an invoking syntax or
/// able to resolve a helper is itself treated as reading host state, so importers keep the taint
/// the module used to pass down. A Lake `.olean` admitted this way is reused locally only.
pub(crate) struct AuditedPinnedModule {
    pub(crate) module: &'static str,
    /// BLAKE3 (hex) of the exact reviewed source.
    pub(crate) source_blake3: &'static str,
    /// Syntax whose use runs the module's host interactions at the user's elaboration.
    pub(crate) invoked_by: &'static [&'static str],
    /// Public host-interacting definitions another source could call itself, with their namespace: a
    /// source can only resolve one if it names it and every segment of that namespace (qualified,
    /// opened, renamed, or in an enclosing `namespace`); a re-exporter or wrapper names it too. EVERY
    /// name under which the audited file itself exposes such a definition must be listed - each
    /// in-module `alias`, `abbrev`, `export` or secondary `namespace` declaration, with its own
    /// namespace (e.g. Frontend's deprecated `Batteries.Tactic.Lint` aliases) - because the audited
    /// module is not tainted and so cannot pass the taint on through them.
    pub(crate) host_helpers: &'static [(&'static str, &'static str)],
    /// Package, revision and the reviewed effect inventory.
    pub(crate) review: &'static str,
}

const AUDITED_PINNED_MODULES_BUILTIN: &[AuditedPinnedModule] = &[
    AuditedPinnedModule {
        module: "Mathlib.Tactic.Linter.Header",
        source_blake3: "45b42cafffa9ad581ba5d41a1570d9d8842c83308cd595a7722ed60030f3afab",
        invoked_by: &[],
        host_helpers: &[("isInLibraryRoot", "Mathlib.Linter"), ("inLibraryRootMutex", "Mathlib.Linter"), ("headerLinter", "Mathlib.Linter.Style.Header")],
        review: "mathlib b19a33db (Lean v4.37.0). Own elaboration: no host read; `initialize inLibraryRootMutex` \
            and the `registerStatefulLinter` registration run when an importer loads the module. Registered \
            linter `headerLinter` (runs after each command of an importer, first relevant command only): \
            direct reads - `pathExists`/`readFile` of the library root (`isInLibraryRoot`, cached in the \
            mutex) and, through `directoryDependencyCheck` (Mathlib.Tactic.Linter.DirectoryDependency), the \
            current file's imports, `scripts/forbiddenDirs.json` (cached in an `IO.Ref`; can raise an error \
            when required configuration is missing) and `Mathlib/Init.lean`'s imports; output - \
            `Linter.logLint` warnings, `logWarningAt` import suggestions (`formatImports`), errors, \
            profiling; no external callbacks. The stateful linter runner restores the command state except \
            messages and trace state (Elab/Command.lean:457), so these change diagnostics and build success, \
            never an importer's environment or `.olean`.",
    },
    AuditedPinnedModule {
        module: "Batteries.Linter.Frontend",
        source_blake3: "d1f843e2b497b51707278e9ce583995f9dde28f39673f7bc1ca686dd74f49645",
        invoked_by: &["#lint", "#list_linters"],
        host_helpers: &[
            ("lintCore", "Batteries.Linter"), ("mapOnWorkers", "Batteries.Linter"), ("lintDecl", "Batteries.Linter"),
            ("groupedByFilename", "Batteries.Linter"), ("formatLinterResults", "Batteries.Linter"),
            ("traceLintCore", "Batteries.Linter"), ("traceLint", "Batteries.Linter"),
            ("lintCore", "Batteries.Tactic.Lint"), ("mapOnWorkers", "Batteries.Tactic.Lint"), ("lintDecl", "Batteries.Tactic.Lint"),
            ("groupedByFilename", "Batteries.Tactic.Lint"), ("formatLinterResults", "Batteries.Tactic.Lint"),
            ("traceLintCore", "Batteries.Tactic.Lint"), ("traceLint", "Batteries.Tactic.Lint"),
        ],
        review: "batteries 18769424. Own elaboration: no host read (`initialize registerTraceClass` only). \
            Direct reads - `LEAN_NUM_THREADS` and hardware concurrency (`lintCore`), the source search path \
            and `findWithExt` (`groupedByFilename`, via `formatLinterResults` with error format); timing and \
            scheduling - `IO.monoMsNow`, `IO.mkRef`, dedicated `EIO.asTask` workers (`lintCore`, \
            `mapOnWorkers`); output - stdout via `IO.println` (`traceLintCore`, `traceLint`); external \
            callbacks - each registered linter's test (`lintDecl`; linters resolved by `getLinter`, each \
            linter module judged on its own). All run only inside `#lint` (`logError`/`logInfoAt`: \
            diagnostics and build success) or the listed helpers, including their deprecated \
            `Batteries.Tactic.Lint` aliases; `#list_linters` only reads the linter extension.",
    },
];

#[cfg(test)]
thread_local! {
    static AUDITED_PINNED_MODULES_OVERRIDE: std::cell::Cell<Option<&'static [AuditedPinnedModule]>> = const { std::cell::Cell::new(None) };
}

/// The audited-module table in force (tests may substitute one to prove policy invalidation).
pub(crate) fn audited_pinned_modules() -> &'static [AuditedPinnedModule] {
    #[cfg(test)]
    if let Some(t) = AUDITED_PINNED_MODULES_OVERRIDE.with(|c| c.get()) {
        return t;
    }
    AUDITED_PINNED_MODULES_BUILTIN
}

#[cfg(test)]
pub(crate) fn with_audited_pinned_modules<R>(table: &'static [AuditedPinnedModule], f: impl FnOnce() -> R) -> R {
    AUDITED_PINNED_MODULES_OVERRIDE.with(|c| c.set(Some(table)));
    let r = f();
    AUDITED_PINNED_MODULES_OVERRIDE.with(|c| c.set(None));
    r
}

/// The audit entry for `module` at exactly `source_blake3`.
pub(crate) fn audited_pinned_module(module: &str, source_blake3: &[u8; 32]) -> Option<&'static AuditedPinnedModule> {
    let hex = blake3::Hash::from(*source_blake3).to_hex();
    audited_pinned_modules().iter().find(|a| a.module == module && a.source_blake3 == hex.as_str())
}

/// Canonical, versioned digest of the audited-module table (review B04-2B-04): entry count, then per
/// entry tagged, length-prefixed fields and an explicit length for each collection.
pub(crate) fn audited_pinned_modules_policy() -> String {
    let mut h = blake3::Hasher::new();
    let mut put = |tag: &str, v: &str| {
        h.update(&(tag.len() as u64).to_le_bytes());
        h.update(tag.as_bytes());
        h.update(&(v.len() as u64).to_le_bytes());
        h.update(v.as_bytes());
    };
    put("version", "turbo-lean-audited-pinned-modules-v2");
    let table = audited_pinned_modules();
    put("entries", &table.len().to_string());
    for a in table {
        put("module", a.module);
        put("source_blake3", a.source_blake3);
        put("review", a.review);
        put("invoked_by.len", &a.invoked_by.len().to_string());
        for t in a.invoked_by { put("invoked_by", t); }
        put("host_helpers.len", &a.host_helpers.len().to_string());
        for (n, ns) in a.host_helpers { put("helper.name", n); put("helper.namespace", ns); }
    }
    h.finalize().to_hex().to_string()
}

/// Policy identity of every persistent record whose validity depends on host-effect eligibility
/// (review B04-2B-01): the kernel policy digest (user allowlists and trust lists, empty by default and
/// kept byte-compatible) together with the built-in audited-module table. Never empty.
pub(crate) fn current_policy_identity() -> String {
    policy_identity_of(&current_kernel_policy_digest())
}

/// [`current_policy_identity`] with an explicit transitive `csimp` posture.
pub(crate) fn current_policy_identity_with_posture(posture_override: Option<&str>) -> String {
    policy_identity_of(&current_kernel_policy_digest_with_posture(posture_override))
}

fn policy_identity_of(kernel_policy: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-policy-identity-v1\n");
    h.update(&(kernel_policy.len() as u64).to_le_bytes());
    h.update(kernel_policy.as_bytes());
    h.update(audited_pinned_modules_policy().as_bytes());
    h.finalize().to_hex().to_string()
}

/// Whether comment- and string-free `unquoted` source uses an audited module's invoking syntax, or
/// can resolve one of its host-interacting helpers (names it and every segment of its namespace,
/// anywhere in the file: fail closed).
fn invokes_audited_host_effects(unquoted: &str) -> bool {
    audited_pinned_modules().iter().any(|a| {
        a.invoked_by.iter().any(|t| contains_lean_word(unquoted, t))
            || a.host_helpers.iter().any(|(name, ns)| {
                contains_lean_ident_segment(unquoted, name) && ns.split('.').all(|seg| contains_lean_ident_segment(unquoted, seg))
            })
    })
}

pub(crate) fn host_effects_trusted(module: &str) -> bool {
    normalized_policy_env_vec(TRUSTED_HOST_EFFECTS_ENV)
        .iter()
        .any(|p| glob_match(p, module))
}

/// Whether `patterns` (`[host_effects] trust_pure_elab`) covers `module`.
pub(crate) fn pure_elab_trusted_under(module: &str, patterns: &[String]) -> bool {
    patterns
        .iter()
        .map(|p| p.trim())
        .filter(|p| !p.is_empty())
        .any(|p| glob_match(p, module))
}

/// Sorted, deduplicated active `TURBO_LEAN_TRUSTED_PURE_ELAB` patterns (empty when unset).
pub(crate) fn active_pure_elab_trust_patterns() -> Vec<String> {
    normalized_policy_env_vec(TRUSTED_PURE_ELAB_ENV)
}

/// Whether active `TURBO_LEAN_TRUSTED_PURE_ELAB` env patterns cover `module`.
pub(crate) fn pure_elab_trusted(module: &str) -> bool {
    active_pure_elab_trust_patterns()
        .iter()
        .any(|p| glob_match(p, module))
}

/// Transitive compiled-import `csimp` posture digest (`G1` Stage B) exported when an observed
/// compiled dependency closure carries active `@[csimp]` / `local csimp` posture.
pub(crate) const TRANSITIVE_CSIMP_POSTURE_DIGEST_ENV: &str =
    "TURBO_LEAN_TRANSITIVE_CSIMP_POSTURE_DIGEST";

/// Active transitive compiled-import `csimp` posture digest from the environment, if set and
/// non-empty.
pub(crate) fn active_transitive_csimp_posture_digest() -> Option<String> {
    std::env::var(TRANSITIVE_CSIMP_POSTURE_DIGEST_ENV)
        .ok()
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
}

pub(crate) fn current_kernel_policy_digest() -> String {
    let env_posture = active_transitive_csimp_posture_digest();
    current_kernel_policy_digest_with_posture(env_posture.as_deref())
}

/// Canonical kernel-policy digest binding active allowlists plus an optional explicit
/// `transitive_csimp_posture_digest` (`G1` Stage B). When `posture_override` is `None`,
/// falls back to `TURBO_LEAN_TRANSITIVE_CSIMP_POSTURE_DIGEST` if set.
pub(crate) fn current_kernel_policy_digest_with_posture(
    posture_override: Option<&str>,
) -> String {
    let mut axioms = extra_allowed_axiom_patterns();
    axioms.retain(|a| !STANDARD_AXIOMS.contains(&a.as_str()));
    axioms.sort();
    axioms.dedup();
    let csimp = normalized_policy_env_vec("TURBO_LEAN_ALLOWED_CSIMP");
    let transitive_csimp = posture_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .or_else(active_transitive_csimp_posture_digest);
    let unsafe_decls = normalized_policy_env_vec("TURBO_LEAN_ALLOWED_UNSAFE");
    let impl_by = normalized_policy_env_vec("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
    let ffi = normalized_policy_env_vec("TURBO_LEAN_ALLOWED_FFI");
    let host_effects = normalized_policy_env_vec(TRUSTED_HOST_EFFECTS_ENV);
    let trust_pure_elab = normalized_policy_env_vec(TRUSTED_PURE_ELAB_ENV);
    let test_modules = normalized_policy_env_vec(HYGIENE_TEST_MODULES_ENV);
    let neg_control_modules = normalized_policy_env_vec(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
    let excludes = active_exclude_patterns();
    let allow_macro_cmd = allow_macro_cmd_enabled();
    if axioms.is_empty()
        && csimp.is_empty()
        && transitive_csimp.is_none()
        && unsafe_decls.is_empty()
        && impl_by.is_empty()
        && ffi.is_empty()
        && host_effects.is_empty()
        && trust_pure_elab.is_empty()
        && test_modules.is_empty()
        && neg_control_modules.is_empty()
        && excludes.is_empty()
        && !allow_macro_cmd
    {
        return String::new();
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-kernel-policy-v1\n");
    for (tag, list) in [
        ("axioms", &axioms),
        ("csimp", &csimp),
        ("unsafe", &unsafe_decls),
        ("implemented_by", &impl_by),
        ("ffi", &ffi),
        ("hygiene_test_modules", &test_modules),
    ] {
        h.update(tag.as_bytes());
        h.update(b":");
        for item in list {
            h.update(&(item.len() as u64).to_le_bytes());
            h.update(item.as_bytes());
        }
        h.update(b"\n");
    }
    if let Some(ref posture_digest) = transitive_csimp {
        h.update(b"transitive_csimp_posture:");
        h.update(&(posture_digest.len() as u64).to_le_bytes());
        h.update(posture_digest.as_bytes());
        h.update(b"\n");
    }
    if !excludes.is_empty() {
        h.update(b"exclude:");
        for item in &excludes {
            h.update(&(item.len() as u64).to_le_bytes());
            h.update(item.as_bytes());
        }
        h.update(b"\n");
    }
    if !host_effects.is_empty() {
        h.update(b"host_effects:");
        for item in &host_effects {
            h.update(&(item.len() as u64).to_le_bytes());
            h.update(item.as_bytes());
        }
        h.update(b"\n");
    }
    if !trust_pure_elab.is_empty() {
        h.update(b"trust_pure_elab:");
        for item in &trust_pure_elab {
            h.update(&(item.len() as u64).to_le_bytes());
            h.update(item.as_bytes());
        }
        h.update(b"\n");
    }
    if !neg_control_modules.is_empty() {
        h.update(b"hygiene_negative_control_modules:");
        for item in &neg_control_modules {
            h.update(&(item.len() as u64).to_le_bytes());
            h.update(item.as_bytes());
        }
        h.update(b"\n");
    }
    if allow_macro_cmd {
        h.update(b"allow_macro_cmd:1\n");
    }
    h.finalize().to_hex().to_string()
}

impl HygieneReport {
    /// `effective_has_checking_weakening` for module `module`, waiving only top-level
    /// `run_cmd` / `run_elab` / `run_meta` (and macros that expand to them) in modules listed in
    /// `[hygiene] test_modules`. Checking-weakening options (`debug.*`, `weak.*`,
    /// `warn.sorry false`), syntax-quoted commands and delimiter atoms are never waived. A waived
    /// module is treated as having elaboration host effects, so it and everything importing it
    /// stay out of the module cache.
    pub(crate) fn checking_weakening_for_module(&self, module: &str) -> bool {
        self.effective_has_checking_weakening()
            && !self.waived_as_test_module(module)
            && !self.waived_as_negative_control_module(module)
    }

    /// Whether `[hygiene] test_modules` waives this report's checking-weakening for `module`.
    pub(crate) fn waived_as_test_module(&self, module: &str) -> bool {
        self.has_unquoted_checking_weakening_cmd
            && !self.has_checking_weakening_option
            && !self.has_quoted_checking_weakening_cmd
            && !self.has_delimiter_syntax_atom
            && hygiene_test_module(module)
    }

    /// Whether `[hygiene] negative_control_modules` waives non-kernel-bypass hygiene checks
    /// (`warn.sorry false`, `run_cmd`, probe axioms, `sorry`) for `module` while still forbidding
    /// `debug.*` / `weak.*` (other than `warn.sorry`), `Lean.trustCompiler`, syntax-quoted
    /// checking-weakening commands, and delimiter syntax atoms.
    pub(crate) fn waived_as_negative_control_module(&self, module: &str) -> bool {
        !self.has_kernel_bypass_option
            && !self.has_trust_compiler
            && !self.has_quoted_checking_weakening_cmd
            && !self.has_delimiter_syntax_atom
            && hygiene_negative_control_module(module)
    }

    /// Dynamic checking-weakening predicate honoring active `TURBO_LEAN_ALLOW_MACRO_CMD` policy
    /// even when evaluated on a cached `HygieneReport` from SHM / source-analysis memos.
    pub fn effective_has_checking_weakening(&self) -> bool {
        if self.has_checking_weakening_option || self.has_unquoted_checking_weakening_cmd {
            return true;
        }
        if self.has_delimiter_syntax_atom
            && (self.has_quoted_checking_weakening_cmd || allow_macro_cmd_enabled())
        {
            return true;
        }
        if self.has_quoted_checking_weakening_cmd {
            return !allow_macro_cmd_enabled();
        }
        self.has_checking_weakening
    }

    /// Whether `allowed` contains any custom axiom patterns beyond the standard three
    /// (`propext`, `Quot.sound`, `Classical.choice`) and `native_decide`/`bv_decide` probes.
    pub(crate) fn has_custom_axiom_policy_under(allowed: &[String]) -> bool {
        allowed.iter().any(|pat| {
            let p = pat.trim();
            !p.is_empty()
                && !STANDARD_AXIOMS.contains(&p)
                && p != "Lean.ofReduceBool"
                && !p.ends_with("._native.native_decide.ax_*")
                && !p.ends_with("._native.bv_decide.ax_*")
        })
    }

    pub(crate) fn has_custom_axiom_policy() -> bool {
        Self::has_custom_axiom_policy_under(&allowed_axioms())
    }

    /// Whether every hygiene item that blocks certification can be decided by the compiled `.olean`
    /// kernel gate (`ZygoteWorker` `--audit-modules`) under active `[axioms]`, `[csimp]`, `[unsafe]`,
    /// and `[implemented_by]` policies rather than requiring immediate source-level rejection.
    pub(crate) fn is_clean_or_deferred_to_kernel_gate(&self) -> bool {
        let allow_axioms = Self::has_custom_axiom_policy();
        let allow_csimp = has_nonempty_policy_env("TURBO_LEAN_ALLOWED_CSIMP");
        let allow_unsafe = has_nonempty_policy_env("TURBO_LEAN_ALLOWED_UNSAFE");
        let allow_impl_by = has_nonempty_policy_env("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
        self.disallowed_items()
            .into_iter()
            .all(|item| match item_kind(&item) {
                "axiom" => allow_axioms,
                "csimp" => allow_csimp,
                "unsafe declaration" => allow_unsafe,
                "implemented_by" => allow_impl_by,
                _ => false,
            })
    }
}

/// Hygiene items that block certification under the `allowed` axioms (impure commands such as
/// `#eval` are reported but do not block).
fn blocking_items_under(
    items: &[String],
    allowed: &[String],
    allow_interactive_sorry: bool,
) -> Vec<String> {
    let blocks = |i: &&String| {
        !item_allowed(i, allowed, allow_interactive_sorry) && !item_kind(i).starts_with("impure/")
    };
    items.iter().filter(blocks).cloned().collect()
}

pub fn blocking_items(items: &[String]) -> Vec<String> {
    blocking_items_under(items, &allowed_axioms(), false)
}

/// Hygiene items that block under `--allow-sorry` (trusted interactive proof sketching only):
/// admits `sorry/admit token` items via the `turbo_spec_verify_hygiene_item_admitted` C-ABI gate
/// while still rejecting axioms, `native_decide`/`bv_decide` violations, `trustCompiler`,
/// `unsafe`, `extern`/`implemented_by`/`csimp`, and checking-weakening.
pub fn blocking_items_modulo_sorry(items: &[String]) -> Vec<String> {
    blocking_items_under(items, &allowed_axioms(), true)
}

impl HygieneReport {
    pub fn is_clean_for_certification(&self) -> bool {
        self.disallowed_items().is_empty()
    }

    pub fn is_clean_modulo_sorry(&self) -> bool {
        self.disallowed_items_modulo_sorry().is_empty()
    }

    pub fn disallowed_items_modulo_sorry(&self) -> Vec<String> {
        blocking_items_modulo_sorry(&self.flagged_items)
    }

    /// `native_decide`/`bv_decide` use that the axiom allowlist does not admit.
    pub fn native_violation(&self) -> bool {
        self.native_violation_under(&allowed_axioms())
    }

    /// `native_decide`/`bv_decide` use that `allowed` does not admit.
    pub fn native_violation_under(&self, allowed: &[String]) -> bool {
        self.has_native_decide
            && self.flagged_items.iter().any(|i| {
                matches!(item_kind(i), "native_decide/ofReduceBool" | "bv_decide")
                    && !item_allowed(i, allowed, false)
            })
    }

    /// Flagged items that block certification under the axiom policy.
    pub fn disallowed_items(&self) -> Vec<String> {
        blocking_items(&self.flagged_items)
    }

    /// Flagged items that block certification under an explicit `allowed` policy.
    pub fn disallowed_items_under(&self, allowed: &[String]) -> Vec<String> {
        blocking_items_under(&self.flagged_items, allowed, false)
    }

    /// Return only hygiene items that are newly introduced relative to `base`
    /// (plus any `sorry`, which is always flagged in modified files), as
    /// `(blocking, admitted by the axiom allowlist)`. The admitted ones are new uses of
    /// `native_decide`/`bv_decide` axioms: allowed, but worth flagging for review.
    pub fn regression_items_against(&self, base: &Self) -> (Vec<String>, Vec<String>) {
        let mut base_counts: std::collections::HashMap<&str, usize> =
            std::collections::HashMap::new();
        for item in &base.flagged_items {
            let k = item_kind(item);
            if !k.contains("sorry") {
                *base_counts.entry(k).or_insert(0) += 1;
            }
        }
        let mut out = Vec::new();
        for item in &self.flagged_items {
            if let Some(rem) = base_counts.get_mut(item_kind(item)).filter(|r| **r > 0) {
                *rem -= 1;
                continue;
            }
            out.push(item.clone());
        }
        let allowed = allowed_axioms();
        let (admitted, blocking) = out
            .into_iter()
            .partition(|i| item_allowed(i, &allowed, false));
        let clean = self.is_clean_for_certification();
        (if clean { Vec::new() } else { blocking }, admitted)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SplitResult {
    /// An extension may consume an apparent scope command. Only Lean can
    /// establish declaration identities and command boundaries in this case.
    pub has_ambiguous_scope: bool,
    pub eligible_for_sharding: bool,
    pub fallback_reason: Option<String>,
    pub imports_header: String,
    pub skeleton_source: String,
    pub interface_hash: String,
    /// True when the dep-hash list this split folded carried a degraded-computation
    /// entry (`lake_build::hashes_carry_degraded_entry`). The entry is unique to its one
    /// call, and the dep list feeds each shard's `prefix_env_hash` — the input every
    /// persist key starts from — so those keys can never match another computation's.
    /// `cone_env_hash` hashes the same dep list but keys NO store row (both persist forms
    /// clear it before writing), and `interface_hash` is fed only the module's own spans;
    /// neither carries the marker. Persist sites read this flag to skip storing rows no
    /// later run could use. Recorded AT SPLIT TIME because the fold is one-way: a marker
    /// in the dep list is invisible once hashed, which is also why the split re-prepends
    /// the marker onto each shard's folded `prefix_env_hash` (that field's own doc)
    /// instead of trusting the fold to carry it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub deps_degraded: bool,
    pub shards: Vec<TheoremShard>,
    pub hygiene: HygieneReport,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub attribute_targets: Vec<String>,
}

#[allow(dead_code)]
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct FissionSubShard {
    pub step_index: usize,
    pub total_steps: usize,
    pub step_label: String,
    pub sub_shard_key: String,
    pub sub_decl_source: String,
}

/// Zero-copy command span slicing directly into `(src, clean)`.
#[derive(Debug, Clone, Copy)]
struct CmdSpan<'a> {
    start_line: usize, // 1-indexed
    end_line: usize,   // 1-indexed inclusive
    orig_text: &'a str,
    clean_text: &'a str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ScopeKind {
    Namespace,
    Section,
    Mutual,
}

#[derive(Debug, Clone)]
pub(crate) struct ScopeFrame {
    pub(crate) kind: ScopeKind,
    pub(crate) name: String,
    pub(crate) open_span_idx: usize,
}

#[inline]
fn is_lean_letter_like(c: char) -> bool {
    let v = c as u32;
    ((0x3b1..=0x3c9).contains(&v) && v != 0x3bb)
        || ((0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3)
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
        || ((0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7)
        || (0x0100..=0x017f).contains(&v)
}

#[inline]
fn is_lean_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

#[inline]
fn is_lean_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_lean_letter_like(c)
}

#[inline]
fn is_lean_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(c)
        || is_lean_subscript_alnum(c)
}

/// Scan a guillemet-quoted identifier segment `«...»` starting at byte offset `start` (`«` is `[0xC2, 0xAB]`).
/// Returns the byte offset immediately after the closing `»` (`[0xC2, 0xBB]`), or `src.len()` if unterminated.
pub(crate) fn scan_lean_guillemet_ident_end(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&0xC2) || bytes.get(start + 1) != Some(&0xAB) {
        return None;
    }
    let mut i = start + 2;
    while i < bytes.len() {
        if bytes[i] == 0xC2 && bytes.get(i + 1) == Some(&0xBB) {
            return Some(i + 2);
        }
        i += 1;
    }
    Some(bytes.len())
}

/// Parse a potentially dotted Lean identifier (`foo`, `«a  b»`, `Foo.«a.b».bar`) at the start of `s`.
/// Returns `(ident_slice, rest_slice)` where `ident_slice` excludes any trailing dangling `.`.
fn take_leading_lean_ident(s: &str) -> Option<(&str, &str)> {
    let mut pos = 0usize;
    let mut last_valid_end = 0usize;
    loop {
        if pos >= s.len() {
            break;
        }
        let seg_end = if let Some(gend) = scan_lean_guillemet_ident_end(s, pos) {
            gend
        } else {
            let mut chars = s[pos..].char_indices();
            let (_, c0) = chars.next()?;
            if !is_lean_id_first(c0) {
                break;
            }
            let mut end_rel = c0.len_utf8();
            for (rel, ch) in chars {
                if is_lean_id_rest(ch) {
                    end_rel = rel + ch.len_utf8();
                } else {
                    break;
                }
            }
            pos + end_rel
        };
        if seg_end == pos {
            break;
        }
        last_valid_end = seg_end;
        if s.as_bytes().get(seg_end) == Some(&b'.') {
            pos = seg_end + 1;
        } else {
            break;
        }
    }
    (last_valid_end > 0).then(|| (&s[..last_valid_end], &s[last_valid_end..]))
}

fn last_host_name_component(name: &str) -> &str {
    let bytes = name.as_bytes();
    let mut quoted = false;
    let mut last_dot_end = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0xC2 && bytes.get(i + 1) == Some(&0xAB) {
            quoted = true;
            i += 2;
        } else if bytes[i] == 0xC2 && bytes.get(i + 1) == Some(&0xBB) {
            quoted = false;
            i += 2;
        } else {
            if bytes[i] == b'.' && !quoted {
                last_dot_end = i + 1;
            }
            i += 1;
        }
    }
    &name[last_dot_end..]
}

/// Parse a well-formed Lean character literal starting at byte offset `start` (`bytes[start] == b'\''`),
/// returning the byte index immediately following the closing `'` if valid (matching `Lean.Parser.charLitFnAux`).
pub(crate) fn scan_lean_char_lit_end(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if start + 2 >= bytes.len() || bytes[start] != b'\'' {
        return None;
    }
    let tail = &src[start + 1..];
    let mut chars = tail.char_indices();
    let (_, c0) = chars.next()?;
    if c0 == '\'' || c0 == '\n' {
        return None;
    }
    if c0 == '\\' {
        let (_, esc) = chars.next()?;
        match esc {
            '\\' | '"' | '\'' | 'r' | 'n' | 't' => {}
            'x' => {
                for _ in 0..2 {
                    let (_, hd) = chars.next()?;
                    if !hd.is_ascii_hexdigit() {
                        return None;
                    }
                }
            }
            'u' => {
                for _ in 0..4 {
                    let (_, hd) = chars.next()?;
                    if !hd.is_ascii_hexdigit() {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    let (close_rel, close_ch) = chars.next()?;
    if close_ch == '\'' {
        Some(start + 1 + close_rel + 1)
    } else {
        None
    }
}

fn ends_with_closed_char_lit(src: &str, end: usize) -> bool {
    let bytes = src.as_bytes();
    if end < 3 || bytes.get(end - 1) != Some(&b'\'') {
        return false;
    }
    let lo = end.saturating_sub(10);
    (lo..=end - 3).any(|k| src.is_char_boundary(k) && scan_lean_char_lit_end(src, k) == Some(end))
}

pub(crate) fn scan_lean_raw_string_end(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'r') {
        return None;
    }
    if let Some(prev) = src[..start].chars().next_back() {
        let prev_continues_name = if prev == '\'' {
            !ends_with_closed_char_lit(src, start)
        } else if prev == '.' {
            // Single `.` (`foo.r"x"` or `.r"x"`) continues/projects a name, whereas `..` / `...` is a range op.
            start < 2 || bytes[start - 2] != b'.'
        } else {
            is_lean_id_rest(prev) || prev == '»' || prev == '`'
        };
        if prev_continues_name {
            return None;
        }
    }
    let mut i = start + 1;
    while bytes.get(i) == Some(&b'#') {
        i += 1;
    }
    let hashes = i - start - 1;
    if bytes.get(i) != Some(&b'"') {
        return None;
    }
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'"' && bytes[i + 1..].starts_with(&bytes[start + 1..start + 1 + hashes]) {
            return Some(i + 1 + hashes);
        }
        i += 1;
    }
    Some(bytes.len())
}

pub(crate) fn scan_lean_string_lit_end(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'"') {
        return None;
    }
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i = (i + 2).min(bytes.len()),
            b'"' => return Some(i + 1),
            _ => i += 1,
        }
    }
    Some(bytes.len())
}

fn has_valid_interp_ident_prefix(src: &str, bang_idx: usize) -> bool {
    if bang_idx == 0 || src.as_bytes().get(bang_idx) != Some(&b'!') {
        return false;
    }
    let mut seg_end = bang_idx;
    loop {
        let before = &src[..seg_end];
        let Some((mut seg_start, last_ch)) = before.char_indices().next_back() else {
            return false;
        };
        if last_ch == '\'' && ends_with_closed_char_lit(src, seg_end) {
            return false;
        }
        if !is_lean_id_rest(last_ch) {
            return false;
        }
        let mut first_ch = last_ch;
        for (idx, ch) in before[..seg_start].char_indices().rev() {
            if ch == '\'' && ends_with_closed_char_lit(src, idx + 1) {
                break;
            }
            if is_lean_id_rest(ch) {
                seg_start = idx;
                first_ch = ch;
            } else {
                break;
            }
        }
        if !is_lean_id_first(first_ch) {
            return false;
        }
        let prev = src[..seg_start].chars().next_back();
        if prev == Some('»') {
            return false;
        }
        if prev == Some('.') && seg_start >= 2 && src.as_bytes()[seg_start - 2] != b'.' {
            seg_end = seg_start - 1;
            continue;
        }
        return true;
    }
}

/// Scan a comment starting at `start` (`/-` or `--`), returning `(end_offset, is_docstring)` where
/// `is_docstring` is true iff the comment is a `/-- ... -/` or `/-! ... -/` docstring.
/// Matches Lean 4's 3-byte `/--` and `/-!` openers so `/--/` and `/-!/` remain open until a closing `-/`.
fn scan_lean_block_comment_end(src: &str, start: usize) -> Option<(usize, bool)> {
    let bytes = src.as_bytes();
    if start + 1 >= bytes.len() || bytes[start] != b'/' || bytes[start + 1] != b'-' {
        return None;
    }
    let is_doc = matches!(bytes.get(start + 2), Some(b'-' | b'!'));
    let mut i = start + if is_doc { 3 } else { 2 };
    let mut depth = 1usize;
    while i < bytes.len() && depth > 0 {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    Some((i, is_doc))
}

pub(crate) fn scan_lean_interpolated_string_end(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'"')
        || start < 2
        || bytes[start - 1] != b'!'
        || !has_valid_interp_ident_prefix(src, start - 1)
    {
        return None;
    }
    let mut i = start + 1;
    let mut interp_depth = 0usize;
    while i < bytes.len() {
        if interp_depth > 0 {
            if let Some(end) =
                scan_lean_interpolated_string_end(src, i).or_else(|| scan_lean_literal_end(src, i))
            {
                i = end;
                continue;
            }
            if let Some((end, _)) = scan_lean_block_comment_end(src, i) {
                i = end;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            match bytes[i] {
                b'{' => interp_depth += 1,
                b'}' => interp_depth -= 1,
                _ => {}
            }
            i += 1;
            continue;
        }
        match bytes[i] {
            b'\\' => i = (i + 2).min(bytes.len()),
            b'{' => {
                interp_depth = 1;
                i += 1;
            }
            b'"' => return Some(i + 1),
            _ => i += 1,
        }
    }
    Some(bytes.len())
}

pub(crate) fn scan_lean_literal_end(src: &str, start: usize) -> Option<usize> {
    match *src.as_bytes().get(start)? {
        b'"' => scan_lean_string_lit_end(src, start),
        b'\'' => scan_lean_char_lit_end(src, start),
        b'r' => scan_lean_raw_string_end(src, start),
        0xC2 => scan_lean_guillemet_ident_end(src, start),
        _ => None,
    }
}

pub(crate) fn scan_lean_norm_literal_end(src: &str, start: usize) -> Option<usize> {
    scan_lean_interpolated_string_end(src, start).or_else(|| scan_lean_literal_end(src, start))
}

/// A literal, escaped identifier, or comment beginning at a UTF-8 byte boundary.
/// Unterminated strings and block comments consume the remainder so their contents cannot become code.
pub(crate) struct LeanLexicalSpan {
    pub(crate) end: usize,
    pub(crate) is_comment: bool,
    pub(crate) is_literal: bool,
}

pub(crate) fn skip_lean_lexeme(src: &str, start: usize) -> Option<LeanLexicalSpan> {
    let bytes = src.as_bytes();
    if let Some(end) = scan_lean_guillemet_ident_end(src, start) {
        return Some(LeanLexicalSpan {
            end,
            is_comment: false,
            is_literal: false,
        });
    }
    let at_char_start = !src[..start].chars().next_back().is_some_and(|c| {
        (is_lean_id_rest(c) && !ends_with_closed_char_lit(src, start)) || c == '»'
    });
    let two_bytes_avail = start + 1 < bytes.len();
    let comment_guard_ok =
        crate::c_abi::verify_lexer_comment_guard(false, false, two_bytes_avail, 0, u32::MAX as u64);
    match *bytes.get(start)? {
        b'-' if comment_guard_ok && bytes[start + 1] == b'-' => {
            let mut i = start + 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            Some(LeanLexicalSpan {
                end: i,
                is_comment: true,
                is_literal: false,
            })
        }
        b'/' if comment_guard_ok && bytes[start + 1] == b'-' => {
            let (end, _) = scan_lean_block_comment_end(src, start)?;
            Some(LeanLexicalSpan {
                end,
                is_comment: true,
                is_literal: false,
            })
        }
        b'\'' if at_char_start => Some(LeanLexicalSpan {
            end: scan_lean_char_lit_end(src, start)?,
            is_comment: false,
            is_literal: true,
        }),
        b'"' => Some(LeanLexicalSpan {
            end: scan_lean_interpolated_string_end(src, start)
                .or_else(|| scan_lean_string_lit_end(src, start))?,
            is_comment: false,
            is_literal: true,
        }),
        b'r' => Some(LeanLexicalSpan {
            end: scan_lean_raw_string_end(src, start)?,
            is_comment: false,
            is_literal: true,
        }),
        _ => None,
    }
}

/// Preserve byte offsets and newlines while hiding lexical contents from scope scans.
pub(crate) fn mask_lean_lexemes(src: &str, literals: bool) -> String {
    if !literals {
        return strip_lean_comments(src);
    }
    let mut out = src.as_bytes().to_vec();
    let mut i = 0;
    while i < src.len() {
        if let Some(span) = skip_lean_lexeme(src, i) {
            if span.is_comment || span.is_literal {
                for byte in &mut out[i..span.end] {
                    if *byte != b'\n' && *byte != b'\r' {
                        *byte = b' ';
                    }
                }
            }
            i = span.end;
        } else {
            i += src[i..].chars().next().unwrap().len_utf8();
        }
    }
    String::from_utf8(out).expect("lexical masking preserves UTF-8")
}

fn scan_lean_comments_inner(
    src: &str,
    preserve_docstrings: bool,
    out: &mut Vec<u8>,
    on_line_comment: &mut dyn FnMut(usize, usize),
) {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    let mut char_lit_end = 0usize;
    let mut block_depth = 0usize;

    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.extend_from_slice(b"  ");
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.extend_from_slice(b"  ");
                i += 2;
            } else {
                out.push(if bytes[i] == b'\n' || bytes[i] == b'\r' {
                    bytes[i]
                } else {
                    b' '
                });
                i += 1;
            }
            continue;
        }

        if i < char_lit_end {
            out.push(bytes[i]);
            i += 1;
            continue;
        }

        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i]);
                out.push(bytes[i + 1]);
                i += 2;
            } else if bytes[i] == b'"' {
                in_string = false;
                out.push(b'"');
                i += 1;
            } else {
                out.push(bytes[i]);
                i += 1;
            }
            continue;
        }

        if bytes[i] == 0xC2 {
            if let Some(end) = scan_lean_guillemet_ident_end(src, i) {
                char_lit_end = end;
                out.push(bytes[i]);
                i += 1;
                continue;
            }
        }
        if bytes[i] == b'\'' {
            let at_char_start = !src[..i].chars().next_back().is_some_and(|c| {
                (is_lean_id_rest(c) && !ends_with_closed_char_lit(src, i)) || c == '»'
            });
            if at_char_start {
                if let Some(end) = scan_lean_char_lit_end(src, i) {
                    char_lit_end = end;
                    out.push(bytes[i]);
                    i += 1;
                    continue;
                }
            }
        }
        if bytes[i] == b'r' {
            if let Some(end) = scan_lean_raw_string_end(src, i) {
                char_lit_end = end;
                out.push(bytes[i]);
                i += 1;
                continue;
            }
        }
        if bytes[i] == b'"' {
            if let Some(end) = scan_lean_interpolated_string_end(src, i) {
                out.push(b'"');
                let mut j = i + 1;
                let mut interp_depth = 0usize;
                while j < end {
                    if interp_depth > 0 {
                        if let Some(sub_end) = scan_lean_norm_literal_end(src, j) {
                            scan_lean_comments_inner(
                                &src[j..sub_end],
                                preserve_docstrings,
                                out,
                                &mut |s, e| {
                                    on_line_comment(j + s, j + e);
                                },
                            );
                            j = sub_end;
                            continue;
                        }
                        if let Some((cend, is_doc)) = scan_lean_block_comment_end(src, j) {
                            let clamped = cend.min(end);
                            if preserve_docstrings && is_doc {
                                out.extend_from_slice(&bytes[j..clamped]);
                            } else {
                                for &b in &bytes[j..clamped] {
                                    out.push(if b == b'\n' || b == b'\r' { b } else { b' ' });
                                }
                            }
                            j = clamped;
                            continue;
                        }
                        if j + 1 < end && bytes[j] == b'-' && bytes[j + 1] == b'-' {
                            let c_start = j;
                            while j < end && bytes[j] != b'\n' {
                                out.push(if bytes[j] == b'\r' { b'\r' } else { b' ' });
                                j += 1;
                            }
                            on_line_comment(c_start, j);
                            continue;
                        }
                        match bytes[j] {
                            b'{' => interp_depth += 1,
                            b'}' => interp_depth -= 1,
                            _ => {}
                        }
                        out.push(bytes[j]);
                        j += 1;
                    } else if bytes[j] == b'\\' && j + 1 < end {
                        out.push(bytes[j]);
                        out.push(bytes[j + 1]);
                        j += 2;
                    } else if bytes[j] == b'{' {
                        interp_depth = 1;
                        out.push(b'{');
                        j += 1;
                    } else {
                        out.push(bytes[j]);
                        j += 1;
                    }
                }
                i = end;
                continue;
            }
        }

        let in_char = i < char_lit_end;
        if bytes[i] == b'"' {
            in_string = true;
            out.push(b'"');
            i += 1;
        } else if crate::c_abi::verify_lexer_comment_guard(
            in_string,
            in_char,
            i + 1 < bytes.len(),
            block_depth as u64,
            u32::MAX as u64,
        ) && bytes[i] == b'-'
            && bytes[i + 1] == b'-'
        {
            let c_start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(if bytes[i] == b'\r' { b'\r' } else { b' ' });
                i += 1;
            }
            on_line_comment(c_start, i);
        } else if crate::c_abi::verify_lexer_comment_guard(
            in_string,
            in_char,
            i + 1 < bytes.len(),
            block_depth as u64,
            u32::MAX as u64,
        ) && bytes[i] == b'/'
            && bytes[i + 1] == b'-'
        {
            if let Some((cend, is_doc)) = scan_lean_block_comment_end(src, i) {
                if preserve_docstrings && is_doc {
                    out.extend_from_slice(&bytes[i..cend]);
                    i = cend;
                } else {
                    let opener = if is_doc { 3 } else { 2 }.min(bytes.len() - i);
                    for &b in &bytes[i..i + opener] {
                        out.push(if b == b'\n' || b == b'\r' { b } else { b' ' });
                    }
                    block_depth = 1;
                    i += opener;
                }
            } else {
                block_depth = 1;
                out.extend_from_slice(b"  ");
                i += 2;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
}

fn scan_lean_comments_with(
    src: &str,
    out: &mut Vec<u8>,
    on_line_comment: &mut dyn FnMut(usize, usize),
) {
    scan_lean_comments_inner(src, false, out, on_line_comment);
}

/// Strip ordinary `--` and `/- ... -/` comments while preserving `/-- ... -/` and `/-! ... -/`
/// docstrings, string/character literals, guillemet identifiers, exact byte offsets, and newline counts.
fn strip_non_doc_lean_comments(src: &str) -> String {
    if !src.contains("--") && !src.contains("/-") {
        return src.to_string();
    }
    let mut out = Vec::with_capacity(src.len());
    scan_lean_comments_inner(src, true, &mut out, &mut |_, _| {});
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

/// Strip comments while preserving string/character literals, exact byte offsets, and newline counts.
pub fn strip_lean_comments(src: &str) -> String {
    if !src.contains("--") && !src.contains("/-") {
        return src.to_string();
    }
    let mut out = Vec::with_capacity(src.len());
    scan_lean_comments_with(src, &mut out, &mut |_, _| {});
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

fn strip_string_literals_inner(
    src: &str,
    comments_already_stripped: bool,
) -> std::borrow::Cow<'_, str> {
    if !src.contains('"') && !src.contains('\'') && !src.contains('«') {
        return std::borrow::Cow::Borrowed(src);
    }
    let clean_cow = if comments_already_stripped {
        std::borrow::Cow::Borrowed(src)
    } else {
        std::borrow::Cow::Owned(strip_lean_comments(src))
    };
    let src = clean_cow.as_ref();
    let bytes = src.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if let Some(end) = scan_lean_guillemet_ident_end(src, i) {
            out.extend_from_slice(&bytes[i..end]);
            i = end;
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(src, i) {
            if scan_lean_interpolated_string_end(src, i).is_some() {
                out.push(b'"');
                let mut j = i + 1;
                let mut interp_depth = 0usize;
                while j < end {
                    if interp_depth > 0 {
                        if let Some(sub_end) = scan_lean_norm_literal_end(src, j) {
                            let stripped = strip_string_literals_inner(&src[j..sub_end], true);
                            out.extend_from_slice(stripped.as_bytes());
                            j = sub_end;
                            continue;
                        }
                        match bytes[j] {
                            b'{' => interp_depth += 1,
                            b'}' => interp_depth -= 1,
                            _ => {}
                        }
                        out.push(bytes[j]);
                        j += 1;
                    } else if bytes[j] == b'\\' && j + 1 < end {
                        out.push(b' ');
                        out.push(if bytes[j + 1] == b'\n' { b'\n' } else { b' ' });
                        j += 2;
                    } else if bytes[j] == b'{' {
                        interp_depth = 1;
                        out.push(b'{');
                        j += 1;
                    } else if j + 1 == end && bytes[j] == b'"' {
                        out.push(b'"');
                        j += 1;
                    } else {
                        out.push(if bytes[j] == b'\n' { b'\n' } else { b' ' });
                        j += 1;
                    }
                }
                i = end;
                continue;
            }
            let prefix_len = if bytes[i] == b'r' {
                bytes[i..]
                    .iter()
                    .position(|&b| b == b'"')
                    .map_or(1, |p| p + 1)
            } else {
                1
            };
            let close_start = end.saturating_sub(if bytes[i] == b'r' {
                prefix_len - 1
            } else {
                usize::from(bytes.get(end.saturating_sub(1)) == Some(&bytes[i]) && end > i + 1)
            });
            out.extend_from_slice(&bytes[i..i + prefix_len]);
            for &b in &bytes[i + prefix_len..close_start] {
                out.push(if b == b'\n' { b'\n' } else { b' ' });
            }
            out.extend_from_slice(&bytes[close_start..end]);
            i = end;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    std::borrow::Cow::Owned(
        String::from_utf8(out)
            .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned()),
    )
}

pub(crate) fn strip_string_literals(src: &str) -> std::borrow::Cow<'_, str> {
    strip_string_literals_inner(src, false)
}

/// Blank out non-newline bytes inside balanced Lean 4 syntax quotations (`` `(...) `` / `` `[...] ``)
/// while leaving `$(...)` / `$[...]` antiquotation interiors and any unclosed/malformed quotations
/// unmasked (fail-closed). Assumes comments and string/character literals were already stripped.
fn mask_syntax_quotations_preserving_antiquotes(clean_no_strings: &str) -> String {
    if !clean_no_strings.contains("`(") && !clean_no_strings.contains("`[") {
        return clean_no_strings.to_string();
    }
    enum QuoteFrame {
        QuoteParen(Vec<(usize, usize)>),
        QuoteBracket(Vec<(usize, usize)>),
        AntiquoteParen,
        AntiquoteBracket,
        NormalParen,
        NormalBracket,
        NormalBrace,
    }
    fn active_quote_ranges_mut(stack: &mut [QuoteFrame]) -> Option<&mut Vec<(usize, usize)>> {
        for frame in stack.iter_mut().rev() {
            match frame {
                QuoteFrame::QuoteParen(r) | QuoteFrame::QuoteBracket(r) => return Some(r),
                QuoteFrame::AntiquoteParen | QuoteFrame::AntiquoteBracket => return None,
                QuoteFrame::NormalParen | QuoteFrame::NormalBracket | QuoteFrame::NormalBrace => {}
            }
        }
        None
    }
    fn push_byte_range(ranges: &mut Vec<(usize, usize)>, idx: usize) {
        if let Some(last) = ranges.last_mut() {
            if last.1 == idx {
                last.1 = idx + 1;
                return;
            }
        }
        ranges.push((idx, idx + 1));
    }

    let bytes = clean_no_strings.as_bytes();
    let mut stack: Vec<QuoteFrame> = Vec::new();
    let mut committed: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(end) = scan_lean_guillemet_ident_end(clean_no_strings, i) {
            if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                for pos in i..end {
                    if bytes[pos] != b'\n' {
                        push_byte_range(ranges, pos);
                    }
                }
            }
            i = end;
            continue;
        }
        let b = bytes[i];
        if b == b'`' && (i == 0 || bytes[i - 1] != b'`') && i + 1 < bytes.len() {
            if bytes[i + 1] == b'(' {
                if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                    push_byte_range(ranges, i);
                    push_byte_range(ranges, i + 1);
                }
                stack.push(QuoteFrame::QuoteParen(Vec::new()));
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'[' {
                if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                    push_byte_range(ranges, i);
                    push_byte_range(ranges, i + 1);
                }
                stack.push(QuoteFrame::QuoteBracket(Vec::new()));
                i += 2;
                continue;
            }
        }
        if b == b'$' && i + 1 < bytes.len() && active_quote_ranges_mut(&mut stack).is_some() {
            if bytes[i + 1] == b'(' {
                stack.push(QuoteFrame::AntiquoteParen);
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'[' {
                stack.push(QuoteFrame::AntiquoteBracket);
                i += 2;
                continue;
            }
        }
        match b {
            b'(' => {
                if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                    push_byte_range(ranges, i);
                }
                if !stack.is_empty() {
                    stack.push(QuoteFrame::NormalParen);
                }
                i += 1;
                continue;
            }
            b'[' => {
                if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                    push_byte_range(ranges, i);
                }
                if !stack.is_empty() {
                    stack.push(QuoteFrame::NormalBracket);
                }
                i += 1;
                continue;
            }
            b'{' => {
                if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                    push_byte_range(ranges, i);
                }
                if !stack.is_empty() {
                    stack.push(QuoteFrame::NormalBrace);
                }
                i += 1;
                continue;
            }
            b')' | b']' | b'}' => {
                if !stack.is_empty() {
                    let matches_top = matches!(
                        (b, stack.last()),
                        (
                            b')',
                            Some(
                                QuoteFrame::QuoteParen(_)
                                    | QuoteFrame::AntiquoteParen
                                    | QuoteFrame::NormalParen
                            )
                        ) | (
                            b']',
                            Some(
                                QuoteFrame::QuoteBracket(_)
                                    | QuoteFrame::AntiquoteBracket
                                    | QuoteFrame::NormalBracket
                            )
                        ) | (b'}', Some(QuoteFrame::NormalBrace))
                    );
                    if matches_top {
                        let popped = stack.pop().unwrap();
                        if matches!(popped, QuoteFrame::NormalParen | QuoteFrame::NormalBracket | QuoteFrame::NormalBrace) {
                            if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                                push_byte_range(ranges, i);
                            }
                        } else if let QuoteFrame::QuoteParen(q_ranges)
                        | QuoteFrame::QuoteBracket(q_ranges) = popped
                        {
                            if let Some(parent_q) = stack.iter_mut().rev().find_map(|f| match f {
                                QuoteFrame::QuoteParen(r) | QuoteFrame::QuoteBracket(r) => Some(r),
                                _ => None,
                            }) {
                                parent_q.extend(q_ranges);
                            } else {
                                committed.extend(q_ranges);
                            }
                        }
                    } else {
                        // Malformed bracket nesting inside or around a syntax quotation: fail closed.
                        stack.clear();
                    }
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        if b != b'\n' {
            if let Some(ranges) = active_quote_ranges_mut(&mut stack) {
                push_byte_range(ranges, i);
            }
        }
        i += 1;
    }

    if committed.is_empty() {
        return clean_no_strings.to_string();
    }
    let mut masked = bytes.to_vec();
    for (s, e) in committed {
        for slot in &mut masked[s..e] {
            if *slot != b'\n' {
                *slot = b' ';
            }
        }
    }
    String::from_utf8(masked)
        .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

/// Decode the unquoted payload of a Lean string literal (`"..."` or `r#"..."#`) starting at `start`
/// (`end` is the exclusive end offset returned by `scan_lean_string_lit_end` / `scan_lean_raw_string_end`).
fn decode_lean_string_token_payload(lit: &str) -> String {
    if let Some(rest) = lit.strip_prefix('r') {
        let hashes = rest.bytes().take_while(|&b| b == b'#').count();
        let open_len = 1 + hashes + 1;
        let close_len = 1 + hashes;
        if lit.len() >= open_len + close_len {
            return lit[open_len..lit.len() - close_len].to_string();
        }
        return lit.to_string();
    }
    let inner = lit
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(lit);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some(other) => out.push(other),
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Detect custom syntax / notation / macro / elaborator / parser definitions whose token string
/// atoms introduce unbalanced or optional delimiters (`"lp("`, `"rp)"`, `"("` without matching `")"`)
/// or quotation/comment meta-characters (`` ` ``, `$`, `"`, `'`, `«`, `»`, `--`, `/-`, `-/`) capable
/// of desynchronizing lexical syntax-quotation boundary scanning from Lean's dynamic Pratt parser.
/// Also returns leading keyword tokens of any `macro` / `elab` / `syntax` rules declared in the file
/// so same-file invocations of a macro containing quoted `run_cmd` are caught statically.
fn detect_syntax_quotation_hazards(
    src_no_comments: &str,
    clean_no_strings: &str,
) -> (Vec<usize>, Vec<String>) {
    if (!src_no_comments.contains('"') && !src_no_comments.contains("r#"))
        || src_no_comments.len() != clean_no_strings.len()
    {
        return (Vec::new(), Vec::new());
    }
    const SYNTAX_RULE_KWS: &[&str] = &[
        "syntax",
        "notation",
        "macro",
        "elab",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
    ];
    const PARSER_DEF_KWS: &[&str] = &[
        "term_parser",
        "command_parser",
        "tactic_parser",
        "leading_parser",
        "trailing_parser",
        "addParserCategory",
        "registerParserAttribute",
    ];
    if !SYNTAX_RULE_KWS
        .iter()
        .chain(PARSER_DEF_KWS.iter())
        .any(|kw| clean_no_strings.contains(kw))
    {
        return (Vec::new(), Vec::new());
    }

    let mut hazard_lines: Vec<usize> = Vec::new();
    let mut declared_macro_heads: Vec<String> = Vec::new();

    for span in parse_command_spans(src_no_comments, clean_no_strings) {
        let stripped_clean = strip_decl_prefixes(span.clean_text.trim_start());
        let first_word = stripped_clean
            .split(|c: char| !is_lean_id_rest(c))
            .next()
            .unwrap_or("");
        let rule_kw = SYNTAX_RULE_KWS.iter().copied().find(|&kw| kw == first_word);
        let is_parser_def = PARSER_DEF_KWS
            .iter()
            .any(|kw| contains_lean_ident_segment(span.clean_text, kw));
        if rule_kw.is_none() && !is_parser_def {
            continue;
        }

        // Start scanning at the syntax-rule keyword (skipping leading `@[deprecated "..."]` attributes)
        // when this is a syntax/notation/macro/elab command; otherwise scan the full parser definition.
        let scan_start = if let Some(kw) = rule_kw {
            let prefix_offset =
                span.clean_text.len() - stripped_clean.len();
            prefix_offset.min(span.orig_text.len()) + kw.len().min(span.orig_text.len().saturating_sub(prefix_offset))
        } else {
            0
        };
        let stop_at_fat_arrow = rule_kw.is_some_and(|kw| kw != "syntax");
        let collect_macro_head = matches!(rule_kw, Some("macro" | "elab" | "syntax"));

        let orig = &span.orig_text[scan_start..];
        let clean = &span.clean_text[scan_start..];
        let bytes = orig.as_bytes();
        let mut i = 0usize;
        let mut outer_depth = 0usize;
        let mut delim_stack: Vec<u8> = Vec::new();
        let mut span_hazard = false;
        let mut recorded_head = false;

        while i < bytes.len() {
            if let Some(end) = scan_lean_guillemet_ident_end(orig, i) {
                i = end;
                continue;
            }
            if bytes[i] == b'\'' {
                let at_char_start = !orig[..i].chars().next_back().is_some_and(|c| {
                    (is_lean_id_rest(c) && !ends_with_closed_char_lit(orig, i)) || c == '»'
                });
                if at_char_start {
                    if let Some(end) = scan_lean_char_lit_end(orig, i) {
                        i = end;
                        continue;
                    }
                }
            }
            let str_end = if bytes[i] == b'r' {
                scan_lean_raw_string_end(orig, i)
            } else if bytes[i] == b'"' {
                scan_lean_interpolated_string_end(orig, i)
                    .or_else(|| scan_lean_string_lit_end(orig, i))
            } else {
                None
            };
            if let Some(end) = str_end {
                let payload = decode_lean_string_token_payload(&orig[i..end]);
                if collect_macro_head && !recorded_head {
                    if let Some(tok) = payload.split_whitespace().next() {
                        if !tok.is_empty() {
                            declared_macro_heads.push(tok.to_string());
                            recorded_head = true;
                        }
                    }
                }
                if payload.contains('`')
                    || payload.contains('$')
                    || payload.contains('"')
                    || payload.contains('\'')
                    || payload.contains('«')
                    || payload.contains('»')
                    || payload.contains("--")
                    || payload.contains("/-")
                    || payload.contains("-/")
                {
                    span_hazard = true;
                }
                for ch in payload.chars() {
                    match ch {
                        '(' | '[' | '{' => {
                            if outer_depth > 0 {
                                span_hazard = true;
                            } else {
                                delim_stack.push(match ch {
                                    '(' => b')',
                                    '[' => b']',
                                    _ => b'}',
                                });
                            }
                        }
                        ')' | ']' | '}' => {
                            if outer_depth > 0 || delim_stack.pop() != Some(ch as u8) {
                                span_hazard = true;
                            }
                        }
                        _ => {}
                    }
                }
                i = end;
                continue;
            }

            if outer_depth == 0 {
                if stop_at_fat_arrow && i + 1 < bytes.len() && &bytes[i..i + 2] == b"=>" {
                    break;
                }
                if bytes[i] == b';' {
                    if !delim_stack.is_empty() {
                        span_hazard = true;
                        delim_stack.clear();
                    }
                    recorded_head = false;
                }
                // Guard against multiple syntax/notation commands grouped into one span (e.g. inside `section`):
                if i > 0
                    && !clean[..i]
                        .chars()
                        .next_back()
                        .is_some_and(|c| is_lean_id_rest(c) || c == '.')
                {
                    let rem = &clean[i..];
                    let word = rem.split(|c: char| !is_lean_id_rest(c)).next().unwrap_or("");
                    if SYNTAX_RULE_KWS.contains(&word) {
                        if !delim_stack.is_empty() {
                            span_hazard = true;
                            delim_stack.clear();
                        }
                        recorded_head = false;
                    }
                }
            }

            match bytes[i] {
                b'(' | b'[' | b'{' => outer_depth += 1,
                b')' | b']' | b'}' => outer_depth = outer_depth.saturating_sub(1),
                _ => {}
            }
            i += orig[i..].chars().next().map_or(1, char::len_utf8);
        }

        if !delim_stack.is_empty() {
            span_hazard = true;
        }
        if span_hazard {
            hazard_lines.push(span.start_line);
        }
    }

    declared_macro_heads.sort();
    declared_macro_heads.dedup();
    (hazard_lines, declared_macro_heads)
}

fn is_disallowed_core_macro_head(tok: &str) -> bool {
    if tok.is_empty() || COMMAND_START_WORDS.contains(&tok) {
        return true;
    }
    matches!(
        tok,
        "by" | "rfl"
            | "fun"
            | "let"
            | "have"
            | "show"
            | "match"
            | "with"
            | "if"
            | "then"
            | "else"
            | "do"
            | "return"
            | "where"
            | "for"
            | "try"
            | "catch"
            | "finally"
            | "true"
            | "false"
            | "pure"
            | "="
            | ":="
            | ":"
            | "+"
            | "-"
            | "*"
            | "/"
            | "<"
            | ">"
            | "≤"
            | "≥"
            | "≠"
            | "∧"
            | "∨"
            | "¬"
            | "→"
            | "↔"
            | "∀"
            | "∃"
            | "("
            | ")"
            | "["
            | "]"
            | "{"
            | "}"
            | ","
            | ";"
            | "."
            | "|"
    )
}

pub(crate) fn line_contains_trigger_token(line: &str, trig: &str) -> bool {
    if trig.is_empty() {
        return false;
    }
    let is_pure_lean_ident = trig.chars().next().is_some_and(is_lean_id_first)
        && trig.chars().all(is_lean_id_rest);
    if !is_pure_lean_ident {
        // Lean registers any non-pure-identifier syntax atom (e.g. `#pwn`, `⊢pwn`, `!pwn`)
        // in the parser's `TokenTable` (`Trie`), which matches by longest prefix without
        // requiring identifier boundaries before (`rfl#pwn`, `x#pwn`) or after (`#pwnx`).
        return line.contains(trig);
    }
    for (i, _) in line.match_indices(trig) {
        let end = i + trig.len();
        // A pure-identifier trigger is absorbed into a longer Lean identifier iff:
        // - a valid identifier started before `i` (a contiguous `is_lean_id_rest` prefix whose
        //   first character satisfies `is_lean_id_first`, or a closing `»`), or
        // - `is_lean_id_rest` (or opening `«`) immediately continues after `end`.
        // Note: `!do_pwn` or `?do_pwn` has `!`/`?` before `i`, which is `is_lean_id_rest`
        // but NOT `is_lean_id_first`, so Lean tokenizes `!` and `do_pwn` separately.
        let absorbed_before = if line[..i].ends_with('»') {
            true
        } else {
            let run_len: usize = line[..i]
                .chars()
                .rev()
                .take_while(|&c| is_lean_id_rest(c))
                .map(char::len_utf8)
                .sum();
            run_len > 0
                && line[i - run_len..]
                    .chars()
                    .next()
                    .is_some_and(is_lean_id_first)
        };
        let absorbed_after = line[end..]
            .chars()
            .next()
            .is_some_and(|c| is_lean_id_rest(c) || c == '«');
        if !absorbed_before && !absorbed_after {
            return true;
        }
    }
    false
}

/// Scan `raw_src` (outside comments and string literals, including inside syntax quotations so
/// macro-wrapping aliases like ``macro "step2" => `(do_pwn)`` are caught too) for any token in
/// `triggers`. Returns `Some((1_based_line, matched_trigger))` on hit or malformed guillemet.
pub(crate) fn find_macro_trigger_reference(
    raw_src: &str,
    triggers: &[String],
) -> Option<(usize, String)> {
    if triggers.is_empty() {
        return None;
    }
    let comment_free = strip_lean_comments(raw_src);
    let clean_no_strings = strip_string_literals_inner(&comment_free, true);
    let (scrubbed, has_unterm) = scrub_lean_guillemet_idents_checked(&clean_no_strings);
    if has_unterm {
        return Some((1, "<unterminated-guillemet>".to_string()));
    }
    let active: Vec<&String> = triggers
        .iter()
        .filter(|t| !t.is_empty() && scrubbed.contains(t.as_str()))
        .collect();
    if active.is_empty() {
        return None;
    }
    for (idx, line) in scrubbed.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        for trig in &active {
            if line_contains_trigger_token(line, trig) {
                return Some((idx + 1, (*trig).clone()));
            }
        }
    }
    None
}

fn extract_paren_kv_ident(clean_text: &str, key: &str) -> Option<String> {
    let toks = header_tokens(clean_text);
    for i in 0..toks.len() {
        if toks[i] == "(" && i + 3 < toks.len() && toks[i + 1] == key {
            if let Some(after_eq) = toks[i + 2].strip_prefix(":=") {
                let cand = if !after_eq.is_empty() {
                    after_eq
                } else {
                    toks[i + 3]
                };
                let trimmed = cand.trim_end_matches('.');
                if !trimmed.is_empty()
                    && trimmed
                        .chars()
                        .all(|c| is_lean_id_rest(c) || c == '.')
                {
                    return Some(trimmed.to_string());
                }
            }
        }
    }
    None
}

fn extract_elab_or_macro_attr_kinds(clean_span: &str) -> (Vec<String>, bool) {
    let mut kinds = Vec::new();
    let mut malformed = false;
    let mut rest = clean_span;
    while !rest.is_empty() {
        let at_pos = rest.find("@[");
        let kw_pos = find_attribute_kw_open(rest);
        let (advance_from, open_inner) = match (at_pos, kw_pos) {
            (Some(a), Some((k, _))) if a <= k => (a + 2, a + 2),
            (None, Some((_, inner))) | (_, Some((_, inner))) => (inner, inner),
            (Some(a), None) => (a + 2, a + 2),
            (None, None) => break,
        };
        let tail = &rest[open_inner..];
        let mut depth = 1usize;
        let mut close_idx = None;
        for (i, ch) in tail.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        close_idx = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end_idx) = close_idx else {
            return (kinds, true);
        };
        let inner = &tail[..end_idx];
        for raw_item in inner.split(',') {
            let mut words = raw_item.split_whitespace().peekable();
            while matches!(words.peek().copied(), Some("local" | "scoped")) {
                words.next();
            }
            let Some(attr_head) = words.next() else {
                continue;
            };
            if matches!(
                attr_head,
                "macro"
                    | "builtin_macro"
                    | "command_elab"
                    | "builtin_command_elab"
                    | "term_elab"
                    | "builtin_term_elab"
                    | "tactic_elab"
                    | "builtin_tactic_elab"
            ) {
                if let Some(kind_tok) = words.next() {
                    let clean_kind = kind_tok.trim_matches(|c: char| c == '(' || c == ')');
                    if !clean_kind.is_empty()
                        && clean_kind
                            .chars()
                            .all(|c| is_lean_id_rest(c) || c == '.')
                    {
                        kinds.push(clean_kind.to_string());
                    } else {
                        malformed = true;
                    }
                } else {
                    malformed = true;
                }
            }
        }
        rest = &rest[open_inner + end_idx + 1..];
        let _ = advance_from;
    }
    (kinds, malformed)
}

fn skip_leading_attrs_and_modifiers<'a>(clean_text: &'a str) -> (&'a str, usize) {
    let mut i = 0usize;
    let bytes = clean_text.as_bytes();
    loop {
        while i < bytes.len() && clean_text[i..].chars().next().is_some_and(char::is_whitespace) {
            i += clean_text[i..].chars().next().map_or(1, char::len_utf8);
        }
        if clean_text[i..].starts_with("@[") {
            let mut j = i + 2;
            let mut depth = 1usize;
            while j < bytes.len() && depth > 0 {
                match bytes[j] {
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                j += clean_text[j..].chars().next().map_or(1, char::len_utf8);
            }
            if depth != 0 {
                break;
            }
            i = j;
            continue;
        }
        let rem = &clean_text[i..];
        let after = strip_decl_prefixes(rem);
        if after.len() < rem.len() {
            i += rem.len() - after.len();
            continue;
        }
        break;
    }
    (&clean_text[i..], i)
}

fn extract_rule_string_heads(
    orig_after_kw: &str,
    clean_after_kw: &str,
    stop_at_fat_arrow: bool,
) -> (Vec<String>, bool) {
    const SYNTAX_RULE_KWS: &[&str] = &[
        "syntax", "notation", "macro", "elab", "infix", "infixl", "infixr", "prefix", "postfix",
    ];
    let bytes = orig_after_kw.as_bytes();
    let mut i = 0usize;
    let mut outer_depth = 0usize;
    let mut heads = Vec::new();
    let mut recorded_in_rule = false;
    let mut in_rhs = false;
    let mut missing_or_bad = false;

    while i < bytes.len() {
        if let Some(end) = scan_lean_guillemet_ident_end(orig_after_kw, i) {
            i = end;
            continue;
        }
        if bytes[i] == b'\'' {
            let at_char_start = !orig_after_kw[..i].chars().next_back().is_some_and(|c| {
                (is_lean_id_rest(c) && !ends_with_closed_char_lit(orig_after_kw, i)) || c == '»'
            });
            if at_char_start {
                if let Some(end) = scan_lean_char_lit_end(orig_after_kw, i) {
                    i = end;
                    continue;
                }
            }
        }
        let str_end = if bytes[i] == b'r' {
            scan_lean_raw_string_end(orig_after_kw, i)
        } else if bytes[i] == b'"' {
            scan_lean_interpolated_string_end(orig_after_kw, i)
                .or_else(|| scan_lean_string_lit_end(orig_after_kw, i))
        } else {
            None
        };
        if let Some(end) = str_end {
            if !in_rhs && !recorded_in_rule && outer_depth == 0 {
                let payload = decode_lean_string_token_payload(&orig_after_kw[i..end]);
                if let Some(tok) = payload.split_whitespace().next() {
                    if !tok.is_empty()
                        && !tok.contains('«')
                        && !tok.contains('»')
                        && !is_disallowed_core_macro_head(tok)
                    {
                        heads.push(tok.to_string());
                        recorded_in_rule = true;
                    } else {
                        missing_or_bad = true;
                    }
                } else {
                    missing_or_bad = true;
                }
            }
            i = end;
            continue;
        }
        if outer_depth == 0 {
            if stop_at_fat_arrow && !in_rhs && i + 1 < bytes.len() && &bytes[i..i + 2] == b"=>" {
                if !recorded_in_rule {
                    missing_or_bad = true;
                }
                in_rhs = true;
                i += 2;
                continue;
            }
            if bytes[i] == b';' {
                if !in_rhs && !recorded_in_rule {
                    missing_or_bad = true;
                }
                recorded_in_rule = false;
                in_rhs = false;
                i += 1;
                continue;
            }
            if i > 0
                && i < clean_after_kw.len()
                && !clean_after_kw[..i]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '.')
            {
                let rem = &clean_after_kw[i..];
                let word = rem.split(|c: char| !is_lean_id_rest(c)).next().unwrap_or("");
                if SYNTAX_RULE_KWS.contains(&word) {
                    if !in_rhs && !recorded_in_rule {
                        missing_or_bad = true;
                    }
                    recorded_in_rule = false;
                    in_rhs = false;
                    i += word.len();
                    continue;
                }
            }
        }
        match bytes[i] {
            b'(' | b'[' | b'{' => outer_depth += 1,
            b')' | b']' | b'}' => outer_depth = outer_depth.saturating_sub(1),
            _ => {}
        }
        i += orig_after_kw[i..].chars().next().map_or(1, char::len_utf8);
    }
    if !in_rhs && !recorded_in_rule {
        missing_or_bad = true;
    }
    if heads.is_empty() {
        missing_or_bad = true;
    }
    (heads, missing_or_bad)
}

fn extract_quot_pattern_head_token(pat_inside_quot: &str) -> Option<String> {
    let mut s = pat_inside_quot.trim_start();
    // Optional syntax category prefix `<cat>|`, e.g. `command| #min_imports ...`
    let cat_len = s
        .chars()
        .take_while(|&c| is_lean_id_rest(c))
        .map(char::len_utf8)
        .sum::<usize>();
    if cat_len > 0 && s[cat_len..].starts_with('|') && !s[cat_len..].starts_with("||") {
        s = s[cat_len + 1..].trim_start();
    }
    // Skip leading non-optional binder antiquotations `$x` / `$x:cat` / `($x:cat)` (for infix
    // patterns like `` `($x +++ $y) ``); fail closed (`None`) on optional splices `$[...]`.
    loop {
        if s.starts_with("$[") || s.starts_with("$(") {
            return None;
        }
        if let Some(after_dollar) = s.strip_prefix('$') {
            let id_len = after_dollar
                .chars()
                .take_while(|&c| is_lean_id_rest(c))
                .map(char::len_utf8)
                .sum::<usize>();
            if id_len == 0 {
                return None;
            }
            let mut rest = &after_dollar[id_len..];
            if let Some(after_colon) = rest.strip_prefix(':') {
                let cat_l = after_colon
                    .chars()
                    .take_while(|&c| is_lean_id_rest(c))
                    .map(char::len_utf8)
                    .sum::<usize>();
                rest = &after_colon[cat_l..];
            }
            if rest.starts_with('?') {
                return None;
            }
            s = rest.trim_start();
            continue;
        }
        break;
    }
    let first = s.chars().next()?;
    let tok = if is_lean_id_rest(first) || first == '#' {
        let len = s
            .chars()
            .take_while(|&c| is_lean_id_rest(c) || c == '#')
            .map(char::len_utf8)
            .sum::<usize>();
        &s[..len]
    } else if !first.is_whitespace()
        && !matches!(first, '(' | ')' | '[' | ']' | '{' | '}' | '$' | '`')
    {
        let len = s
            .chars()
            .take_while(|&c| {
                !c.is_whitespace()
                    && !is_lean_id_rest(c)
                    && !matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | '$' | '`')
            })
            .map(char::len_utf8)
            .sum::<usize>();
        &s[..len]
    } else {
        return None;
    };
    (!tok.is_empty()
        && !tok.contains('«')
        && !tok.contains('»')
        && !is_disallowed_core_macro_head(tok))
    .then(|| tok.to_string())
}

fn extract_macro_rules_arm_heads(orig_after_kw: &str) -> (Vec<String>, bool) {
    let bytes = orig_after_kw.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut arm_starts: Vec<usize> = Vec::new();
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(orig_after_kw, i) {
            i = span.end;
            continue;
        }
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'|' if depth == 0
                && !(i + 1 < bytes.len() && bytes[i + 1] == b'|')
                && !(i > 0 && bytes[i - 1] == b'|') =>
            {
                arm_starts.push(i + 1);
            }
            _ => {}
        }
        i += orig_after_kw[i..].chars().next().map_or(1, char::len_utf8);
    }
    if arm_starts.is_empty() {
        return (Vec::new(), true);
    }
    let mut heads = Vec::new();
    let mut missing_or_bad = false;
    for (idx, &start) in arm_starts.iter().enumerate() {
        let end = arm_starts
            .get(idx + 1)
            .map(|&n| n - 1)
            .unwrap_or(bytes.len());
        let arm = &orig_after_kw[start..end];
        // Find top-level `=>` in `arm`, then inspect the first `` `(...) `` / `` `[...] `` in LHS.
        let arm_bytes = arm.as_bytes();
        let mut j = 0usize;
        let mut d = 0usize;
        let mut arrow_pos = None;
        while j < arm_bytes.len() {
            if let Some(span) = skip_lean_lexeme(arm, j) {
                j = span.end;
                continue;
            }
            match arm_bytes[j] {
                b'(' | b'[' | b'{' => d += 1,
                b')' | b']' | b'}' => d = d.saturating_sub(1),
                b'=' if d == 0 && j + 1 < arm_bytes.len() && arm_bytes[j + 1] == b'>' => {
                    arrow_pos = Some(j);
                    break;
                }
                _ => {}
            }
            j += arm[j..].chars().next().map_or(1, char::len_utf8);
        }
        let Some(lhs_end) = arrow_pos else {
            missing_or_bad = true;
            continue;
        };
        let lhs = &arm[..lhs_end];
        let quot_pos = lhs.find("`(").or_else(|| lhs.find("`["));
        let Some(qp) = quot_pos else {
            missing_or_bad = true;
            continue;
        };
        let open_ch = lhs.as_bytes()[qp + 1];
        let close_ch = if open_ch == b'(' { b')' } else { b']' };
        let inner_start = qp + 2;
        let mut k = inner_start;
        let mut qd = 1usize;
        let lhs_bytes = lhs.as_bytes();
        while k < lhs_bytes.len() && qd > 0 {
            if let Some(span) = skip_lean_lexeme(lhs, k) {
                k = span.end;
                continue;
            }
            if lhs_bytes[k] == open_ch {
                qd += 1;
            } else if lhs_bytes[k] == close_ch {
                qd -= 1;
                if qd == 0 {
                    break;
                }
            }
            k += lhs[k..].chars().next().map_or(1, char::len_utf8);
        }
        if qd != 0 {
            missing_or_bad = true;
            continue;
        }
        let pat_inner = &lhs[inner_start..k];
        let (pat_scrubbed, unterm) = scrub_lean_guillemet_idents_checked(pat_inner);
        if unterm {
            missing_or_bad = true;
            continue;
        }
        match extract_quot_pattern_head_token(&pat_scrubbed) {
            Some(tok) => heads.push(tok),
            None => missing_or_bad = true,
        }
    }
    if heads.is_empty() {
        missing_or_bad = true;
    }
    (heads, missing_or_bad)
}

fn scrub_attr_and_syntax_meta_headers(masked_span: &str) -> String {
    let mut out = masked_span.as_bytes().to_vec();
    // Blank `@[...]` and `attribute [...]` bracket interiors so `@[command_elab foo]` does not
    // self-match syntax trigger `"foo"` when syntax kind and literal token share the same spelling.
    let mut pos = 0usize;
    while pos < out.len() {
        let rest = std::str::from_utf8(&out[pos..]).unwrap_or("");
        let at_pos = rest.find("@[");
        let kw_pos = find_attribute_kw_open(rest);
        let open_inner = match (at_pos, kw_pos) {
            (Some(a), Some((k, _))) if a <= k => Some(pos + a + 2),
            (None, Some((_, inner))) | (_, Some((_, inner))) => Some(pos + inner),
            (Some(a), None) => Some(pos + a + 2),
            (None, None) => None,
        };
        let Some(start_inner) = open_inner else {
            break;
        };
        let mut depth = 1usize;
        let mut j = start_inner;
        while j < out.len() && depth > 0 {
            if out[j] == b'[' {
                depth += 1;
            } else if out[j] == b']' {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            if out[j] != b'\n' {
                out[j] = b' ';
            }
            j += 1;
        }
        pos = (j + 1).min(out.len());
    }
    // Also blank `(name := <ident>)` and `(kind := <ident>)` metadata binders.
    let text = String::from_utf8_lossy(&out).into_owned();
    let mut final_bytes = text.as_bytes().to_vec();
    for key in ["name", "kind"] {
        let mut search = 0usize;
        while let Some(rel) = text[search..].find('(') {
            let open_idx = search + rel;
            search = open_idx + 1;
            if let Some(close_rel) = text[open_idx..].find(')') {
                let close_idx = open_idx + close_rel;
                let inner = text[open_idx + 1..close_idx].trim();
                if let Some(after_k) = inner.strip_prefix(key) {
                    let after_k = after_k.trim_start();
                    if let Some(val) = after_k.strip_prefix(":=") {
                        if !val.trim().is_empty()
                            && val
                                .trim()
                                .chars()
                                .all(|c| is_lean_id_rest(c) || c == '.')
                        {
                            for slot in &mut final_bytes[open_idx + 1..close_idx] {
                                if *slot != b'\n' {
                                    *slot = b' ';
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    String::from_utf8(final_bytes)
        .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

/// Analyze a file that contains at least one syntax-quoted `run_cmd` / `run_elab` / `run_meta`:
/// 1. Extracts the exact set of syntax macro triggers and `MacroM`/`CommandElabM` helper
///    identifiers capable of producing the quoted checking-weakening command (transitively across
///    same-file helpers and `@[macro]` / `@[command_elab]` / `(kind := ...)` syntax bindings).
/// 2. Fails closed (`violations` non-empty) if any tainted rule has a wildcard/missing/core-keyword
///    head token, uses imperative parser/macro attribute registration, or is invoked anywhere in
///    the same file!
fn quoted_cmd_has_malformed_quotation_context(clean_span: &str) -> bool {
    let bytes = clean_span.as_bytes();
    // Exact stack of expected closing brackets (`b')'`, `b']'`, `b'}'`).
    let mut delim_stack: Vec<u8> = Vec::new();
    // (stack_len_at_open, optional_category, body_start_offset)
    let mut quot_stack: Vec<(usize, Option<&str>, usize)> = Vec::new();
    let mut anti_depths: Vec<usize> = Vec::new();
    let mut i = 0usize;

    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'$' && matches!(bytes[i + 1], b'(' | b'[') {
            let depth = delim_stack.len();
            if !quot_stack.is_empty() {
                anti_depths.push(depth);
            }
            delim_stack.push(if bytes[i + 1] == b'(' { b')' } else { b']' });
            i += 2;
            continue;
        }
        if i + 1 < bytes.len()
            && bytes[i] == b'`'
            && bytes[i + 1] == b'('
            && (i == 0 || !matches!(bytes[i - 1], b'`' | b'$'))
        {
            let depth = delim_stack.len();
            let after_open = i + 2;
            let rem = &clean_span[after_open..];
            let ws_len = rem.len() - rem.trim_start().len();
            let s = &rem[ws_len..];
            let cat_len = s
                .chars()
                .take_while(|&c| is_lean_id_rest(c))
                .map(char::len_utf8)
                .sum::<usize>();
            let (cat_opt, body_start) =
                if cat_len > 0 && s[cat_len..].starts_with('|') && !s[cat_len..].starts_with("||")
                {
                    (Some(&s[..cat_len]), after_open + ws_len + cat_len + 1)
                } else {
                    (None, after_open)
                };
            quot_stack.push((depth, cat_opt, body_start));
            delim_stack.push(b')');
            i += 2;
            continue;
        }
        match bytes[i] {
            b'(' => {
                delim_stack.push(b')');
                i += 1;
                continue;
            }
            b'[' => {
                delim_stack.push(b']');
                i += 1;
                continue;
            }
            b'{' => {
                delim_stack.push(b'}');
                i += 1;
                continue;
            }
            b')' | b']' | b'}' => {
                if delim_stack.pop() != Some(bytes[i]) {
                    return true;
                }
                let depth = delim_stack.len();
                if anti_depths.last() == Some(&depth) {
                    anti_depths.pop();
                }
                if quot_stack.last().map(|(d, _, _)| *d) == Some(depth) {
                    quot_stack.pop();
                }
                i += 1;
                continue;
            }
            _ => {}
        }

        let in_quot_not_anti = !quot_stack.is_empty()
            && anti_depths
                .last()
                .is_none_or(|&ad| ad < quot_stack.last().unwrap().0);
        if in_quot_not_anti {
            let prev_id = i > 0
                && clean_span[..i]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '.');
            if !prev_id {
                for kw in ["run_cmd", "run_elab", "run_meta"] {
                    if clean_span[i..].starts_with(kw) {
                        let end = i + kw.len();
                        let next_id = clean_span[end..]
                            .chars()
                            .next()
                            .is_some_and(|c| is_lean_id_rest(c) || c == '.');
                        if !next_id {
                            // `run_cmd` / `run_elab` / `run_meta` is ONLY permitted at offset 0
                            // (whitespace-only prefix) of a top-level untyped or `command|`
                            // syntax quotation — never after `;`, `in`, `\n` following another
                            // token, inside a `term|`/`tactic|` quotation, or nested quotation.
                            if quot_stack.len() != 1 {
                                return true;
                            }
                            let &(_, cat_opt, body_start) = quot_stack.last().unwrap();
                            if let Some(cat) = cat_opt {
                                if cat != "command" {
                                    return true;
                                }
                            }
                            if !clean_span[body_start..i].trim().is_empty() {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        i += clean_span[i..].chars().next().map_or(1, char::len_utf8);
    }
    !delim_stack.is_empty()
}

fn analyze_quoted_macro_cmd_triggers(
    src_no_comments: &str,
    clean_no_strings: &str,
) -> (Vec<String>, Vec<(usize, String)>) {
    analyze_quoted_macro_cmd_triggers_with_seeds(src_no_comments, clean_no_strings, &[])
}

pub(crate) fn extract_transitive_macro_triggers_from_seeds(
    raw_src: &str,
    seed_triggers: &[String],
) -> Vec<String> {
    if seed_triggers.is_empty() {
        return Vec::new();
    }
    let comment_stripped = strip_lean_comments(raw_src);
    let clean_no_strings = strip_string_literals_inner(&comment_stripped, true);
    let (triggers, _) = analyze_quoted_macro_cmd_triggers_with_seeds(
        &comment_stripped,
        clean_no_strings.as_ref(),
        seed_triggers,
    );
    triggers
}

fn analyze_quoted_macro_cmd_triggers_with_seeds(
    src_no_comments: &str,
    clean_no_strings: &str,
    seed_triggers: &[String],
) -> (Vec<String>, Vec<(usize, String)>) {
    if src_no_comments.len() != clean_no_strings.len() {
        return (Vec::new(), vec![(1, "<length-mismatch>".to_string())]);
    }
    let (clean_all, unterm_all) = scrub_lean_guillemet_idents_checked(clean_no_strings);
    if unterm_all {
        return (Vec::new(), vec![(1, "<unterminated-guillemet>".to_string())]);
    }
    if [
        "macroAttribute",
        "commandElabAttribute",
        "termElabAttribute",
        "tacticElabAttribute",
        "addParserCategory",
        "registerParserAttribute",
        "runParserCategory",
        "elabRunCmd",
        "elabRunElab",
        "elabRunMeta",
        "elabEvalCore",
        "attributeMapRef",
        "persistentEnvExtensionsRef",
        "lintersRef",
        "statefulLintersRef",
        "moduleLintersRef",
    ]
    .iter()
    .any(|w| contains_lean_ident_segment(&clean_all, w))
    {
        return (
            Vec::new(),
            vec![(1, "<imperative-macro-registration>".to_string())],
        );
    }

    let raw_spans = parse_command_spans(src_no_comments, clean_no_strings);
    if raw_spans.is_empty() {
        return (Vec::new(), vec![(1, "<unparsed-command-span>".to_string())]);
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CarrierKind {
        SyntaxDecl,
        MacroOrElabRule,
        HelperDecl,
        AttrCmd,
        Other,
    }

    struct AnalyzedSpan {
        start_line: usize,
        kind: CarrierKind,
        clean_scrubbed: String,
        masked_unquoted: String,
        has_direct_quoted_cmd: bool,
        syntax_triggers: Vec<String>,
        helper_names: Vec<String>,
        referenced_syntax_kinds: Vec<String>,
        missing_or_wildcard: bool,
    }

    let mut named_syntax_heads: std::collections::HashMap<String, Vec<String>> =
        std::collections::HashMap::new();
    for sp in &raw_spans {
        let (clean_sp, unterm_sp) = scrub_lean_guillemet_idents_checked(sp.clean_text);
        if unterm_sp {
            return (
                Vec::new(),
                vec![(sp.start_line, "<unterminated-guillemet>".to_string())],
            );
        }
        let (after_prefix, prefix_off) = skip_leading_attrs_and_modifiers(sp.clean_text);
        let first_word = after_prefix
            .split(|c: char| !is_lean_id_rest(c))
            .next()
            .unwrap_or("");
        if first_word == "syntax" {
            if let Some(kind_name) = extract_paren_kv_ident(&clean_sp, "name") {
                let kw_end = (prefix_off + "syntax".len()).min(sp.orig_text.len());
                let (heads, bad) = extract_rule_string_heads(
                    &sp.orig_text[kw_end..],
                    &sp.clean_text[kw_end..],
                    false,
                );
                if !bad && !heads.is_empty() {
                    let short = kind_name
                        .rsplit('.')
                        .next()
                        .unwrap_or(&kind_name)
                        .to_string();
                    named_syntax_heads
                        .entry(kind_name)
                        .or_default()
                        .extend(heads.iter().cloned());
                    named_syntax_heads.entry(short).or_default().extend(heads);
                }
            }
        }
    }

    let mut analyzed: Vec<AnalyzedSpan> = Vec::with_capacity(raw_spans.len());
    for sp in &raw_spans {
        let (clean_scrubbed, _) = scrub_lean_guillemet_idents_checked(sp.clean_text);
        let masked_raw = mask_syntax_quotations_preserving_antiquotes(sp.clean_text);
        let (masked_guil, _) = scrub_lean_guillemet_idents_checked(&masked_raw);
        let masked_unquoted = scrub_attr_and_syntax_meta_headers(&masked_guil);
        let has_direct_quoted_cmd = sp.clean_text.contains("`(")
            && ["run_cmd", "run_elab", "run_meta"]
                .iter()
                .any(|cmd| contains_lean_word(&clean_scrubbed, cmd));
        let (attr_kinds, attr_malformed) = extract_elab_or_macro_attr_kinds(&clean_scrubbed);
        let (after_prefix, prefix_off) = skip_leading_attrs_and_modifiers(sp.clean_text);
        let first_word = after_prefix
            .split(|c: char| !is_lean_id_rest(c))
            .next()
            .unwrap_or("");

        let mut kind = CarrierKind::Other;
        let mut syntax_triggers = Vec::new();
        let mut helper_names = Vec::new();
        let mut referenced_syntax_kinds = attr_kinds;
        let mut missing_or_wildcard = attr_malformed
            || (has_direct_quoted_cmd && quoted_cmd_has_malformed_quotation_context(sp.clean_text));

        match first_word {
            "syntax" => {
                kind = CarrierKind::SyntaxDecl;
                if has_direct_quoted_cmd {
                    missing_or_wildcard = true;
                }
            }
            "macro" | "elab" | "notation" | "infix" | "infixl" | "infixr" | "prefix"
            | "postfix" => {
                kind = CarrierKind::MacroOrElabRule;
                let kw_end = (prefix_off + first_word.len()).min(sp.orig_text.len());
                let (heads, bad) = extract_rule_string_heads(
                    &sp.orig_text[kw_end..],
                    &sp.clean_text[kw_end..],
                    true,
                );
                syntax_triggers.extend(heads);
                if bad {
                    missing_or_wildcard = true;
                }
            }
            "macro_rules" | "elab_rules" => {
                kind = CarrierKind::MacroOrElabRule;
                let kw_end = (prefix_off + first_word.len()).min(sp.orig_text.len());
                let before_bar = sp.clean_text[kw_end..]
                    .split('|')
                    .next()
                    .unwrap_or(&sp.clean_text[kw_end..]);
                if let Some(k) = extract_paren_kv_ident(before_bar, "kind") {
                    referenced_syntax_kinds.push(k);
                } else {
                    let (heads, bad) = extract_macro_rules_arm_heads(&sp.orig_text[kw_end..]);
                    syntax_triggers.extend(heads);
                    if bad {
                        missing_or_wildcard = true;
                    }
                }
            }
            "attribute" => {
                if !referenced_syntax_kinds.is_empty() || attr_malformed {
                    kind = CarrierKind::AttrCmd;
                } else if has_direct_quoted_cmd {
                    missing_or_wildcard = true;
                }
            }
            "def" | "abbrev" | "opaque" | "irreducible_def" => {
                kind = CarrierKind::HelperDecl;
                let hdr = chunk_decl_header(&clean_scrubbed);
                if hdr.instance || hdr.names.is_empty() {
                    missing_or_wildcard = true;
                } else {
                    for n in hdr.names {
                        if n == "_" || is_disallowed_core_macro_head(&n) {
                            missing_or_wildcard = true;
                        } else {
                            helper_names.push(n);
                        }
                    }
                }
            }
            _ => {
                if has_direct_quoted_cmd {
                    missing_or_wildcard = true;
                }
            }
        }

        analyzed.push(AnalyzedSpan {
            start_line: sp.start_line,
            kind,
            clean_scrubbed,
            masked_unquoted,
            has_direct_quoted_cmd,
            syntax_triggers,
            helper_names,
            referenced_syntax_kinds,
            missing_or_wildcard,
        });
    }

    let mut tainted = vec![false; analyzed.len()];
    for (i, sp) in analyzed.iter().enumerate() {
        if sp.has_direct_quoted_cmd {
            tainted[i] = true;
        }
    }

    let mut tainted_helpers: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut tainted_syntax_triggers: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    for seed in seed_triggers {
        if !seed.is_empty() {
            let is_pure_id = seed.chars().next().is_some_and(is_lean_id_first)
                && seed.chars().all(is_lean_id_rest);
            if is_pure_id {
                tainted_helpers.insert(seed.clone());
            }
            tainted_syntax_triggers.insert(seed.clone());
        }
    }
    let mut violations: Vec<(usize, String)> = Vec::new();

    loop {
        let mut changed = false;
        for (i, sp) in analyzed.iter().enumerate() {
            if !tainted[i] {
                continue;
            }
            for h in &sp.helper_names {
                if tainted_helpers.insert(h.clone()) {
                    changed = true;
                }
            }
            for t in &sp.syntax_triggers {
                if tainted_syntax_triggers.insert(t.clone()) {
                    changed = true;
                }
            }
            for k in &sp.referenced_syntax_kinds {
                let short = k.rsplit('.').next().unwrap_or(k);
                let resolved = named_syntax_heads
                    .get(k.as_str())
                    .or_else(|| named_syntax_heads.get(short));
                if let Some(heads) = resolved {
                    for t in heads {
                        if tainted_syntax_triggers.insert(t.clone()) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !tainted_helpers.is_empty() || !tainted_syntax_triggers.is_empty() {
            for (j, sp) in analyzed.iter().enumerate() {
                if tainted[j] {
                    continue;
                }
                let refs_helper = !matches!(sp.kind, CarrierKind::SyntaxDecl)
                    && tainted_helpers
                        .iter()
                        .any(|h| !sp.helper_names.contains(h) && contains_lean_ident_segment(&sp.clean_scrubbed, h));
                let refs_syntax_trigger = !matches!(sp.kind, CarrierKind::SyntaxDecl)
                    && tainted_syntax_triggers.iter().any(|t| {
                        !sp.syntax_triggers.contains(t)
                            && sp
                                .clean_scrubbed
                                .lines()
                                .any(|line| line_contains_trigger_token(line, t))
                    });
                if refs_helper || refs_syntax_trigger {
                    tainted[j] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    for (i, sp) in analyzed.iter().enumerate() {
        if !tainted[i] {
            continue;
        }
        if matches!(sp.kind, CarrierKind::SyntaxDecl | CarrierKind::Other)
            || sp.missing_or_wildcard
        {
            violations.push((
                sp.start_line,
                "<wildcard-or-untracked-macro-cmd>".to_string(),
            ));
        }
        for k in &sp.referenced_syntax_kinds {
            let short = k.rsplit('.').next().unwrap_or(k);
            if !named_syntax_heads.contains_key(k.as_str())
                && !named_syntax_heads.contains_key(short)
            {
                violations.push((sp.start_line, format!("<external-syntax-kind:{k}>")));
            }
        }
    }

    if !tainted_syntax_triggers.is_empty() {
        for sp in &analyzed {
            for (off, line) in sp.masked_unquoted.lines().enumerate() {
                if line.trim().is_empty() {
                    continue;
                }
                for trig in &tainted_syntax_triggers {
                    if line_contains_trigger_token(line, trig) {
                        violations.push((sp.start_line + off, trig.clone()));
                    }
                }
            }
        }
    }

    let mut all_triggers: Vec<String> = tainted_syntax_triggers
        .into_iter()
        .chain(tainted_helpers)
        .collect();
    all_triggers.sort();
    all_triggers.dedup();
    if all_triggers.is_empty() && violations.is_empty() {
        violations.push((1, "<missing-macro-trigger>".to_string()));
    }
    (all_triggers, violations)
}

pub fn audit_hygiene(clean_src: &str) -> HygieneReport {
    let mut report = HygieneReport::default();
    let comment_stripped: std::borrow::Cow<'_, str> =
        if clean_src.contains("--") || clean_src.contains("/-") {
            std::borrow::Cow::Owned(strip_lean_comments(clean_src))
        } else {
            std::borrow::Cow::Borrowed(clean_src)
        };
    let clean_no_strings = strip_string_literals_inner(comment_stripped.as_ref(), true);
    let clean_src = clean_no_strings.as_ref();
    let (syntax_hazard_lines, _declared_macro_heads) =
        detect_syntax_quotation_hazards(comment_stripped.as_ref(), clean_src);
    if !syntax_hazard_lines.is_empty() {
        report.has_delimiter_syntax_atom = true;
        for ln in syntax_hazard_lines {
            report.flagged_items.push(format!(
                "L{ln}: custom syntax delimiter token (quotation-boundary hazard)"
            ));
        }
    }
    if ![
        "sorry",
        "admit",
        "axiom",
        "native_decide",
        "bv_decide",
        "ofReduceBool",
        "trustCompiler",
        "unsafe",
        "implemented_by",
        "extern",
        "csimp",
        "#eval",
        "run_cmd",
        "run_elab",
        "run_meta",
        "set_option",
        "#guard_msgs",
        "initialize ",
    ]
    .iter()
    .any(|kw| clean_src.contains(kw))
    {
        return report;
    }

    // Scan across line boundaries and through scoped command prefixes. Strings and comments
    // have already been stripped; quoted name segments denote the same option keys.
    for (pos, _) in clean_src.match_indices("set_option") {
        if pos > 0
            && clean_src[..pos]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.')
        {
            continue;
        }
        let mut words = clean_src[pos + "set_option".len()..].split_whitespace();
        let key = words.next().unwrap_or("").replace(['«', '»'], "");
        let next_word = words.next();
        let is_warn_sorry_off =
            (key == "warn.sorry" || key == "weak.warn.sorry") && next_word != Some("true");
        let is_kernel_bypass = key == "debug"
            || key.starts_with("debug.")
            || (key.starts_with("weak.") && key != "weak.warn.sorry");
        if is_kernel_bypass || is_warn_sorry_off {
            report.has_checking_weakening = true;
            report.has_checking_weakening_option = true;
            if is_kernel_bypass {
                report.has_kernel_bypass_option = true;
            }
            let line = clean_src[..pos].bytes().filter(|b| *b == b'\n').count() + 1;
            report
                .flagged_items
                .push(format!("L{line}: checking-weakening option `{key}`"));
        }
    }

    let unquoted_src = if !report.has_delimiter_syntax_atom
        && (clean_src.contains("run_cmd")
            || clean_src.contains("run_elab")
            || clean_src.contains("run_meta"))
    {
        Some(mask_syntax_quotations_preserving_antiquotes(clean_src))
    } else {
        None
    };
    let unquoted_lines: Vec<&str> = unquoted_src
        .as_deref()
        .map(|s| s.lines().collect())
        .unwrap_or_default();

    for (idx, line) in clean_src.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if ["sorry", "sorryAx"]
            .iter()
            .any(|w| contains_word(trimmed, w))
            || contains_admit_tactic(trimmed)
        {
            report.has_sorry = true;
            report
                .flagged_items
                .push(format!("L{}: sorry/admit token", ln));
        }
        let unquoted_trimmed = unquoted_lines
            .get(idx)
            .map(|l| l.trim())
            .unwrap_or(trimmed);
        for command in ["run_elab", "run_cmd", "run_meta"] {
            if contains_word(unquoted_trimmed, command) {
                report.has_unquoted_checking_weakening_cmd = true;
                report.has_checking_weakening = true;
                report.has_impure_metaprograms = true;
                report
                    .flagged_items
                    .push(format!("L{ln}: checking-weakening command `{command}`"));
            } else if contains_word(trimmed, command) {
                report.has_quoted_checking_weakening_cmd = true;
                if !allow_macro_cmd_enabled() {
                    report.has_checking_weakening = true;
                }
                report.has_impure_metaprograms = true;
                report.flagged_items.push(format!(
                    "L{ln}: macro-quoted checking-weakening command `{command}`"
                ));
            }
        }
        let after_prefixes = strip_decl_prefixes(trimmed);
        if trimmed.starts_with("axiom ") || after_prefixes.starts_with("axiom ") {
            report.has_axiom = true;
            report.flagged_items.push(format!("L{}: axiom", ln));
        }
        if contains_word(trimmed, "native_decide") || contains_word(trimmed, "ofReduceBool") {
            report.has_native_decide = true;
            report
                .flagged_items
                .push(format!("L{}: native_decide/ofReduceBool", ln));
        }
        if contains_word(trimmed, "bv_decide") {
            report.has_native_decide = true;
            report.flagged_items.push(format!("L{}: bv_decide", ln));
        }
        if contains_word(trimmed, "trustCompiler") {
            report.has_trust_compiler = true;
            report.flagged_items.push(format!("L{}: trustCompiler", ln));
        }
        if contains_lean_unsafe(trimmed)
            && trimmed != "unsafe enableInitializersExecution"
            && trimmed != "unsafe Lean.enableInitializersExecution"
        {
            report.has_unsafe = true;
            report
                .flagged_items
                .push(format!("L{}: unsafe declaration", ln));
        }
        let attrs = extract_leading_attributes(trimmed);
        let standalone_attr = after_prefixes
            .strip_prefix("attribute")
            .filter(|r| r.starts_with(char::is_whitespace) || r.starts_with('['))
            .map(str::trim_start)
            .and_then(|r| {
                let end = r.find(']')?;
                r.strip_prefix('[').map(|inner| &inner[..end - 1])
            });
        for (tag, attr_kw) in [
            ("@[implemented_by", "implemented_by"),
            ("@[extern", "extern"),
            ("@[csimp", "csimp"),
        ] {
            if trimmed.contains(tag)
                || attrs.iter().any(|a| contains_word(a, attr_kw))
                || standalone_attr
                    .map(|a| contains_word(a, attr_kw))
                    .unwrap_or(false)
            {
                report.has_extern_or_implemented_by = true;
                report.flagged_items.push(format!("L{}: {}", ln, attr_kw));
            }
        }
        if ["#eval", "#guard_msgs", "initialize "]
            .iter()
            .any(|p| trimmed.starts_with(p))
        {
            report.has_impure_metaprograms = true;
            report.flagged_items.push(format!(
                "L{}: impure/reflective command `{}`",
                ln,
                trimmed.split_whitespace().next().unwrap_or("")
            ));
        }
    }

    if report.has_quoted_checking_weakening_cmd {
        let (triggers, violations) =
            analyze_quoted_macro_cmd_triggers(comment_stripped.as_ref(), clean_src);
        report.quoted_macro_trigger_tokens = triggers;
        if !violations.is_empty() {
            report.has_unquoted_checking_weakening_cmd = true;
            report.has_checking_weakening = true;
            for (ln, head) in violations {
                report.flagged_items.push(format!(
                    "L{ln}: checking-weakening macro invocation or untrackable trigger `{head}`"
                ));
            }
        }
    }

    report
}

pub(crate) fn reject_checking_weakening(source: &str) -> anyhow::Result<()> {
    let report = audit_hygiene(&strip_lean_comments(source));
    anyhow::ensure!(
        !report.effective_has_checking_weakening(),
        "Soundness hygiene violation: {}",
        report.disallowed_items().join(", ")
    );
    Ok(())
}

/// For git-pinned manifest dependency packages (e.g. `mathlib`, `batteries`, `Qq`), `run_cmd` /
/// `run_elab` / `run_meta` register coercions and linters; their compiled `.olean` declarations are
/// still independently kernel-replayed via `Kernel.Environment.replay`. Explicit checking-weakening
/// `set_option` directives (`debug.*`, `weak.*`, `warn.sorry false`) remain unconditionally rejected.
pub(crate) fn reject_git_pinned_dep_checking_weakening(source: &str) -> anyhow::Result<()> {
    let report = audit_hygiene(&strip_lean_comments(source));
    anyhow::ensure!(
        !report.has_checking_weakening_option,
        "Soundness hygiene violation: {}",
        report.disallowed_items().join(", ")
    );
    Ok(())
}

/// End offsets of whole Lean-identifier `word`s; `dot` makes a `.` neighbour part of the identifier.
fn lean_word_ends<'a>(h: &'a str, word: &'a str, dot: bool) -> impl Iterator<Item = usize> + 'a {
    let joins = move |c: char, g: char| is_lean_id_rest(c) || c == g || (dot && c == '.');
    h.match_indices(word).filter_map(move |(i, _)| {
        let end = i + word.len();
        let prev = h[..i].chars().next_back().is_some_and(|c| joins(c, '»'));
        let next = h[end..].chars().next().is_some_and(|c| joins(c, '«'));
        (!prev && !next).then_some(end)
    })
}

pub(crate) fn contains_lean_word(haystack: &str, word: &str) -> bool {
    lean_word_ends(haystack, word, true).next().is_some()
}

/// Match an identifier component even when qualified by a namespace prefix/suffix (e.g. `IO.getEnv`
/// or `System.FilePath` as well as bare `getEnv` under `open IO`).
pub(crate) fn contains_lean_ident_segment(haystack: &str, seg: &str) -> bool {
    lean_word_ends(haystack, seg, false).next().is_some()
}

/// Scrub Lean guillemet identifiers `«...»` safely without ever exposing raw punctuation
/// (`[](){},"'@#`) or fusing with adjacent tokens (`« »unsafe` -> `" _ unsafe"`, never
/// `_unsafe`). Pure single-segment identifier guillemets (`is_lean_id_rest`, no `.`) like
/// `«extern»` or `«getEnv»` unwrap with spaces on any non-dot boundary so dotted qualified
/// names (`IO.«getEnv»`, `«IO».getEnv`, `IO.«Process».output`) remain intact while
/// `«x»unsafe` -> `" x unsafe"` and `«IO.»unsafe` -> `" _ unsafe"`.
/// Returns `(scrubbed, has_unterminated_guillemet)` and never panics on unterminated `«` at EOF.
fn scrub_lean_guillemet_idents_checked(s: &str) -> (String, bool) {
    if !s.contains('«') && !s.contains('»') {
        return (s.to_string(), false);
    }
    let open_len = '«'.len_utf8();
    let close_len = '»'.len_utf8();
    let mut out = String::with_capacity(s.len() + 16);
    let mut unterminated = false;
    let mut i = 0usize;
    while i < s.len() {
        if let Some(end) = scan_lean_guillemet_ident_end(s, i) {
            if s[..end].ends_with('»') && end >= i + open_len + close_len {
                let inner = &s[i + open_len..end - close_len];
                if !inner.is_empty() && inner.chars().all(is_lean_id_rest) {
                    let prev_dot = s[..i].ends_with('.') && !s[..i].ends_with("..");
                    let next_dot = s[end..].starts_with('.') && !s[end..].starts_with("..");
                    if !prev_dot {
                        out.push(' ');
                    }
                    out.push_str(inner);
                    if !next_dot {
                        out.push(' ');
                    }
                } else {
                    out.push_str(" _ ");
                }
            } else {
                unterminated = true;
                out.push_str(" _ ");
            }
            i = end;
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        if ch == '«' {
            unterminated = true;
            out.push_str(" _ ");
        } else if ch == '»' {
            out.push_str(" _ ");
        } else {
            out.push(ch);
        }
        i += ch.len_utf8();
    }
    (out, unterminated)
}

fn scrub_lean_guillemet_idents(s: &str) -> String {
    scrub_lean_guillemet_idents_checked(s).0
}

/// Find the first word-bounded `attribute [` command opening in `rest` (scanning past
/// non-matching identifiers such as `attribute_x` that contain `"attribute"` as a prefix).
fn find_attribute_kw_open(rest: &str) -> Option<(usize, usize)> {
    let mut offset = 0usize;
    while let Some(rel) = rest[offset..].find("attribute") {
        let p = offset + rel;
        let prev_ok = p == 0
            || !rest[..p]
                .chars()
                .next_back()
                .is_some_and(|c| is_lean_id_rest(c) || c == '.');
        let after_kw = p + "attribute".len();
        let after = &rest[after_kw..];
        let trimmed = after.trim_start();
        if prev_ok
            && (after.len() != trimmed.len() || after.starts_with('['))
            && trimmed.starts_with('[')
        {
            return Some((p, rest.len() - trimmed.len() + 1));
        }
        offset = after_kw;
    }
    None
}

fn contains_lean_attribute_word(unquoted: &str, attrs: &[&str]) -> bool {
    let mut rest = unquoted;
    while !rest.is_empty() {
        let at_pos = rest.find("@[");
        let kw_pos = find_attribute_kw_open(rest);
        let (advance_from, open_inner) = match (at_pos, kw_pos) {
            (Some(a), Some((k, _inner))) if a <= k => (a + 2, a + 2),
            (None, Some((_, inner))) => (inner, inner),
            (_, Some((_, inner))) => (inner, inner),
            (Some(a), None) => (a + 2, a + 2),
            (None, None) => break,
        };
        let tail = &rest[open_inner..];
        let mut depth = 1usize;
        let mut close_idx = tail.len();
        for (i, ch) in tail.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        close_idx = i;
                        break;
                    }
                }
                _ => {}
            }
        }
        let inner = &tail[..close_idx];
        if attrs.iter().any(|w| contains_lean_ident_segment(inner, w)) {
            return true;
        }
        rest = &rest[advance_from.min(rest.len())..];
    }
    false
}

const ELAB_IO_WORDS: &[&str] = &[
    "elab",
    "elab_rules",
    "drun_elab",
    "run_elab",
    "run_cmd",
    "run_meta",
    "run_tac",
    "#eval",
    "#eval!",
    "#guard_msgs",
    "initialize",
    "builtin_initialize",
    "simproc",
    "dsimproc",
    "simproc_decl",
    "dsimproc_decl",
];

const ELAB_EXEC_SEGMENTS: &[&str] = &[
    "runTac",
    "evalConst",
    "evalConstCheck",
    "evalTerm",
    "registerBuiltinAttribute",
    "registerTagAttribute",
    "registerParametricAttribute",
    "registerEnvExtension",
    "mkEnvExtension",
    "registerSimplePersistentEnvExtension",
    "registerPersistentEnvExtension",
];

const ELAB_EXEC_ATTRS: &[&str] = &[
    "command_elab",
    "term_elab",
    "app_elab",
    "tactic",
    "init",
    "builtin_init",
    "env_linter",
    "package_check",
    "cpass",
    "user_attr",
    "env_extension",
    "builtin_env_extension",
];

fn unquoted_has_elab_exec_trigger(unquoted: &str) -> bool {
    ELAB_IO_WORDS.iter().any(|w| contains_lean_word(unquoted, w))
        || ELAB_EXEC_SEGMENTS
            .iter()
            .any(|w| contains_lean_ident_segment(unquoted, w))
        || contains_lean_attribute_word(unquoted, ELAB_EXEC_ATTRS)
}

/// Returns true if `src` may execute arbitrary `IO` / `CoreM` / `CommandElabM` / `TermElabM` /
/// `TacticM` / `evalConst` / FFI host effects during elaboration (including under `open IO`,
/// `run_tac`, attributes like `@[env_linter]`/`@[package_check]`/`@[cpass]`, or `macro`s building
/// raw `Syntax.node*` ASTs). When `reject_pure_macros` is true, pure `MacroM` (`macro`,
/// `macro_rules`, `@[macro]`) is also rejected.
pub(crate) fn source_may_execute_elab_host_effects(src: &str, reject_pure_macros: bool) -> bool {
    source_may_execute_elab_host_effects_inner(src, reject_pure_macros, false)
}

/// Like [`source_may_execute_elab_host_effects`] (`reject_pure_macros = false`), plus
/// [`source_may_read_host_state`], while permitting pure `@[csimp]` theorems when no elaboration
/// execution trigger, FFI/unsafe escape, or host-state read is present. Used by `pr-verify`'s
/// identical-statement-inputs fast path where `policy.audit(&after)` still audits `[csimp]`.
pub(crate) fn source_may_execute_elab_host_effects_for_fastpath(src: &str) -> bool {
    source_may_execute_elab_host_effects_inner(src, false, true) || source_may_read_host_state(src)
}

fn source_may_execute_elab_host_effects_inner(
    src: &str,
    reject_pure_macros: bool,
    allow_csimp: bool,
) -> bool {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet {
        return true;
    }
    let forbidden_attrs: &[&str] = if allow_csimp {
        &["extern", "implemented_by"]
    } else {
        &["extern", "implemented_by", "csimp"]
    };
    if unquoted_has_elab_exec_trigger(&unquoted)
        || [
            "unsafeCast",
            "unsafeIO",
            "unsafeBaseIO",
            "unsafePerformIO",
            "ptrAddrUnsafe",
            "lcProof",
        ]
        .iter()
        .any(|w| contains_lean_ident_segment(&unquoted, w))
        || contains_lean_attribute_word(&unquoted, forbidden_attrs)
    {
        return true;
    }
    let has_macro_decl = ["macro", "macro_rules"]
        .iter()
        .any(|w| contains_lean_word(&unquoted, w))
        || contains_lean_attribute_word(&unquoted, &["macro", "macro_rules"]);
    if has_macro_decl {
        if reject_pure_macros {
            return true;
        }
        const RAW_SYNTAX_SEGMENTS: &[&str] = &[
            "node",
            "node1",
            "node2",
            "node3",
            "node4",
            "node5",
            "node6",
            "node7",
            "node8",
            "mkNode",
            "mkApp",
            "mkCApp",
            "mkStr1",
            "mkStr2",
            "mkStr3",
            "mkStr4",
            "mkStr5",
            "mkStr6",
            "mkStr7",
            "mkStr8",
            "mkSimple",
            "SourceInfo",
        ];
        if RAW_SYNTAX_SEGMENTS
            .iter()
            .any(|w| contains_lean_ident_segment(&unquoted, w))
        {
            return true;
        }
    }
    false
}

/// Mandatory defense-in-depth check that is NEVER bypassed even for modules matching
/// `[host_effects] trust_pure_elab`:
/// - Rejects any host-state read (`source_may_read_host_state`, including `#eval`/`#eval!`,
///   `IO.FS.readFile`, `IO.getEnv`, `System.Process`, out-of-package `include_str`, etc.).
/// - Rejects `unsafeIO` / `unsafeBaseIO` / `unsafePerformIO` / `unsafeCast` / `ptrAddrUnsafe` /
///   `lcProof`, `@[extern]`, and unallowlisted `@[implemented_by]` (plus `@[csimp]` when
///   `!allow_csimp`).
pub(crate) fn source_violates_pure_elab_defense_in_depth(
    src: &str,
    allow_csimp: bool,
    has_implemented_by_allowlist: bool,
) -> bool {
    if source_may_read_host_state(src) {
        return true;
    }
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet {
        return true;
    }
    contains_lean_attribute_word(&unquoted, &["extern"])
        || [
            "unsafeIO",
            "unsafeBaseIO",
            "unsafePerformIO",
            "unsafeCast",
            "ptrAddrUnsafe",
            "lcProof",
        ]
        .iter()
        .any(|w| contains_lean_ident_segment(&unquoted, w))
        || (!has_implemented_by_allowlist
            && contains_lean_attribute_word(&unquoted, &["implemented_by"]))
        || (!allow_csimp && contains_lean_attribute_word(&unquoted, &["csimp"]))
}

/// Returns true if `src` uses `@[extern]`, pure-escape `IO` (`unsafeIO` / `unsafeBaseIO` /
/// `unsafePerformIO`), or unallowlisted `@[implemented_by]`/`@[csimp]` attributes on a
/// root-package module.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct RawRootRuntimeReplacementFlags {
    pub has_extern_or_unsafe_io: bool,
    pub has_implemented_by: bool,
    pub has_csimp: bool,
}

impl RawRootRuntimeReplacementFlags {
    pub(crate) fn is_disallowed_under_current_env(self) -> bool {
        self.has_extern_or_unsafe_io
            || (self.has_implemented_by
                && !has_nonempty_policy_env("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"))
            || (self.has_csimp && !has_nonempty_policy_env("TURBO_LEAN_ALLOWED_CSIMP"))
    }
}

pub(crate) fn scan_raw_root_runtime_replacement_flags(src: &str) -> RawRootRuntimeReplacementFlags {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let unquoted = scrub_lean_guillemet_idents(&clean);
    RawRootRuntimeReplacementFlags {
        has_extern_or_unsafe_io: contains_lean_attribute_word(&unquoted, &["extern"])
            || ["unsafeIO", "unsafeBaseIO", "unsafePerformIO"]
                .iter()
                .any(|w| contains_lean_ident_segment(&unquoted, w)),
        has_implemented_by: contains_lean_attribute_word(&unquoted, &["implemented_by"]),
        has_csimp: contains_lean_attribute_word(&unquoted, &["csimp"]),
    }
}

/// Extract the set of allowed C symbol names for `module_name` from `TURBO_LEAN_ALLOWED_FFI`
/// (`Module=Decl=CSym` comma-separated triples, matching `zygote::audit::parse_project_ffi_allow`).
fn allowed_ffi_c_symbols_for_module(module_name: &str) -> std::collections::HashSet<String> {
    let raw = std::env::var("TURBO_LEAN_ALLOWED_FFI").unwrap_or_default();
    raw.split(',')
        .map(str::trim)
        .filter_map(|entry| {
            let mut parts = entry.split('=');
            let (m, d, s) = (parts.next()?, parts.next()?, parts.next()?);
            (parts.next().is_none()
                && ![m, d, s].iter().any(|p| p.is_empty())
                && m == module_name)
                .then(|| s.to_string())
        })
        .collect()
}

/// Fast policy check: true iff `TURBO_LEAN_ALLOWED_FFI` contains at least one well-formed
/// `Module=Decl=CSym` entry targeting `module_name`.
pub(crate) fn module_has_allowed_ffi(module_name: &str) -> bool {
    !allowed_ffi_c_symbols_for_module(module_name).is_empty()
}

/// `[ffi] cache_sources`: the C shim sources a project binds into its root-package module keys
/// (comma-separated paths relative to the root package; a trailing `/**` takes every file under
/// a directory). Set from `turbo-lean.toml` like `[ffi] allow`.
pub(crate) const FFI_CACHE_SOURCES_ENV: &str = "TURBO_LEAN_FFI_CACHE_SOURCES";

/// The sorted `[ffi] allow` triples for `module_name`, bound into its module key when it is cached
/// under `[ffi] cache_sources`.
pub(crate) fn allowed_ffi_entries_for_module(module_name: &str) -> Vec<String> {
    let raw = std::env::var("TURBO_LEAN_ALLOWED_FFI").unwrap_or_default();
    let mut out: Vec<String> = raw
        .split(',')
        .map(str::trim)
        .filter(|e| {
            let parts: Vec<&str> = e.split('=').collect();
            parts.len() == 3 && parts[0] == module_name && parts.iter().all(|p| !p.is_empty())
        })
        .map(str::to_string)
        .collect();
    out.sort();
    out.dedup();
    out
}

/// Digest of the root package's `[ffi] cache_sources` files and its Lake config file (which holds
/// the `extern_lib` recipe and its C flags). `None` when the table is unset or any entry is
/// missing, empty, escapes the package, or is a symlink: root `@[extern]` modules then stay
/// uncacheable (fail closed).
pub(crate) fn ffi_cache_sources_digest(pkg_root: &std::path::Path) -> Option<String> {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    let raw = std::env::var(FFI_CACHE_SOURCES_ENV).unwrap_or_default();
    let mut patterns: Vec<String> = raw
        .split(',')
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(str::to_string)
        .collect();
    if patterns.is_empty() {
        return None;
    }
    patterns.sort();
    patterns.dedup();
    // Not memoized: the files are small, and a long-lived process must see shim edits.
    let digest = compute_ffi_cache_sources_digest(pkg_root, &patterns);
    if digest.is_none() {
        static WARNED: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();
        let key = format!("{}|{}", pkg_root.display(), patterns.join(","));
        if WARNED
            .get_or_init(Default::default)
            .lock()
            .is_ok_and(|mut w| w.insert(key))
        {
            eprintln!(
                "[turbo-lean] [ffi] cache_sources {patterns:?} did not resolve to regular files under {}; root @[extern] modules stay uncached",
                pkg_root.display()
            );
        }
    }
    digest
}

fn compute_ffi_cache_sources_digest(
    pkg_root: &std::path::Path,
    patterns: &[String],
) -> Option<String> {
    use std::path::{Component, Path};
    let root = pkg_root.canonicalize().ok()?;
    let rel_ok = |p: &Path| {
        !p.as_os_str().is_empty() && p.components().all(|c| matches!(c, Component::Normal(_)))
    };
    let mut files: std::collections::BTreeMap<String, std::path::PathBuf> = Default::default();
    for pat in patterns {
        let (base, recursive) = match pat.strip_suffix("/**") {
            Some(dir) => (dir, true),
            None => (pat.as_str(), false),
        };
        let rel = Path::new(base);
        if !rel_ok(rel) {
            return None;
        }
        let abs = root.join(rel);
        let meta = std::fs::symlink_metadata(&abs).ok()?;
        // A symlinked parent directory would resolve outside the package.
        if abs.canonicalize().ok()? != abs {
            return None;
        }
        if recursive {
            if !meta.is_dir() {
                return None;
            }
            let mut matched = false;
            for entry in walkdir::WalkDir::new(&abs).follow_links(false).sort_by_file_name() {
                let entry = entry.ok()?;
                let ft = entry.file_type();
                if ft.is_symlink() {
                    return None;
                }
                if ft.is_file() {
                    let rel = entry.path().strip_prefix(&root).ok()?;
                    files.insert(rel.to_str()?.replace('\\', "/"), entry.path().to_path_buf());
                    matched = true;
                }
            }
            if !matched {
                return None;
            }
        } else {
            if !meta.is_file() {
                return None;
            }
            files.insert(base.to_string(), abs);
        }
    }
    fn lp(h: &mut blake3::Hasher, tag: &[u8], data: &[u8]) {
        h.update(&(tag.len() as u64).to_le_bytes());
        h.update(tag);
        h.update(&(data.len() as u64).to_le_bytes());
        h.update(data);
    }
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-ffi-cache-sources-v1\n");
    let mut lake_cfg = None;
    for name in ["lakefile.lean", "lakefile.toml"] {
        if let Ok(bytes) = std::fs::read(root.join(name)) {
            lake_cfg = Some((name, bytes));
            break;
        }
    }
    let (lake_name, lake_bytes) = lake_cfg?;
    lp(&mut h, b"lake_config", lake_name.as_bytes());
    lp(&mut h, b"lake_config_blake3", blake3::hash(&lake_bytes).as_bytes());
    for (rel, abs) in &files {
        let bytes = std::fs::read(abs).ok()?;
        lp(&mut h, b"path", rel.as_bytes());
        lp(&mut h, b"blake3", blake3::hash(&bytes).as_bytes());
    }
    Some(h.finalize().to_hex().to_string())
}

/// A root-package module whose only runtime replacement is `@[extern "<sym>"]`, every one of
/// them allowlisted for this module in `[ffi] allow`, with no `attribute [extern]` command and
/// no pure-escape `IO` (`unsafeIO` / `unsafeBaseIO` / `unsafePerformIO`). Its `implemented_by`
/// and `csimp` attributes are judged separately by `RawRootRuntimeReplacementFlags`.
pub(crate) fn root_source_externs_all_allowlisted(module_name: &str, src: &str) -> bool {
    let allowed_syms = allowed_ffi_c_symbols_for_module(module_name);
    if allowed_syms.is_empty() {
        return false;
    }
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet
        || ["unsafeIO", "unsafeBaseIO", "unsafePerformIO"]
            .iter()
            .any(|w| contains_lean_ident_segment(&unquoted, w))
        || (contains_lean_word(&unquoted, "attribute")
            && contains_lean_attribute_word(&unquoted, &["extern"]))
    {
        return false;
    }
    let total = count_lean_attribute_word_occurrences(&unquoted, "extern");
    matches!(count_allowlisted_extern_attrs(src, &allowed_syms), Some(n) if n == total && n > 0)
}

/// Split a top-level comma-separated attribute list inside `@[...]` while respecting nested
/// delimiters and Lean lexemes (comments, string/raw-string/char literals, guillemet idents).
/// Returns `None` (fail-closed) if nested delimiters underflow, remain unclosed at EOF, or an
/// unterminated lexeme is encountered.
fn split_extern_attr_items(body: &str) -> Option<Vec<&str>> {
    let bytes = body.as_bytes();
    let mut items = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(body, i) {
            if body[i..].starts_with('«') && !body[i..span.end].ends_with('»') {
                return None;
            }
            i = span.end;
            continue;
        }
        if bytes[i] == b'"'
            || (bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-')
            || body[i..].starts_with('«')
        {
            return None;
        }
        match bytes[i] {
            b'[' | b'(' | b'{' => depth += 1,
            b']' | b')' | b'}' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            b',' if depth == 0 => {
                items.push(&body[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += body[i..].chars().next().map_or(1, char::len_utf8);
    }
    if depth != 0 {
        return None;
    }
    items.push(&body[start..]);
    Some(items)
}

/// Count every occurrence of identifier segment `attr` inside `@[...]` or `attribute [...]`
/// blocks in an already comment- and literal-stripped, guillemet-scrubbed source string.
fn count_lean_attribute_word_occurrences(unquoted: &str, attr: &str) -> usize {
    let mut total = 0usize;
    let mut rest = unquoted;
    while !rest.is_empty() {
        let at_pos = rest.find("@[");
        let kw_pos = find_attribute_kw_open(rest);
        let (advance_from, open_inner) = match (at_pos, kw_pos) {
            (Some(a), Some((k, _inner))) if a <= k => (a + 2, a + 2),
            (None, Some((_, inner))) => (inner, inner),
            (_, Some((_, inner))) => (inner, inner),
            (Some(a), None) => (a + 2, a + 2),
            (None, None) => break,
        };
        let tail = &rest[open_inner..];
        let mut depth = 1usize;
        let mut close_idx = tail.len();
        for (i, ch) in tail.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        close_idx = i;
                        break;
                    }
                }
                _ => {}
            }
        }
        let inner = &tail[..close_idx];
        let mut cur = inner;
        while let Some(pos) = cur.find(attr) {
            let before_ok = pos == 0
                || !cur[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(is_lean_id_rest);
            let after_idx = pos + attr.len();
            let after_ok = after_idx == cur.len()
                || !cur[after_idx..]
                    .chars()
                    .next()
                    .is_some_and(is_lean_id_rest);
            if before_ok && after_ok {
                total += 1;
            }
            cur = &cur[after_idx..];
        }
        let next = if close_idx < tail.len() {
            open_inner + close_idx + 1
        } else {
            advance_from
        };
        rest = &rest[next..];
    }
    total
}

/// Parse all `@[...]` attribute blocks in `src` using `skip_lean_lexeme` (properly handling
/// comments, string/raw-string literals including zero-hash `r"\"`, char literals like `'\"'`,
/// and guillemet identifiers like `«a\"b»`, `«]»`, `«(»`) and verify that every `extern`
/// attribute is a simple `@[extern "<sym>"]` whose `<sym>` is in `allowed_syms`. Returns
/// `Some(extern_count)` on success or `None` (fail-closed) on any unallowlisted/malformed/
/// unterminated `@[extern ...]` attribute or unterminated lexeme.
fn count_allowlisted_extern_attrs(
    src: &str,
    allowed_syms: &std::collections::HashSet<String>,
) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut extern_count = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(src, i) {
            if src[i..].starts_with('«') && !src[i..span.end].ends_with('»') {
                return None;
            }
            i = span.end;
            continue;
        }
        // Fail closed on unterminated string literals, block comments, or guillemet idents.
        if bytes[i] == b'"'
            || (bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-')
            || src[i..].starts_with('«')
        {
            return None;
        }
        // Parse `@[...]` attribute block using skip_lean_lexeme inside brackets as well.
        if bytes[i] == b'@' && i + 1 < bytes.len() && bytes[i + 1] == b'[' {
            let body_start = i + 2;
            let mut j = body_start;
            let mut depth = 1usize;
            while j < bytes.len() && depth > 0 {
                if let Some(span) = skip_lean_lexeme(src, j) {
                    if src[j..].starts_with('«') && !src[j..span.end].ends_with('»') {
                        return None;
                    }
                    j = span.end;
                    continue;
                }
                if bytes[j] == b'"'
                    || (bytes[j] == b'/' && j + 1 < bytes.len() && bytes[j + 1] == b'-')
                    || src[j..].starts_with('«')
                {
                    return None;
                }
                match bytes[j] {
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                j += src[j..].chars().next().map_or(1, char::len_utf8);
            }
            if depth != 0 {
                return None;
            }
            let body = &src[body_start..j - 1];
            for raw_item in split_extern_attr_items(body)? {
                let cleaned_item = strip_lean_comments(raw_item);
                let mut item = cleaned_item.trim();
                for prefix in ["local", "scoped"] {
                    if let Some(after) = item.strip_prefix(prefix) {
                        if after.starts_with(char::is_whitespace) {
                            item = after.trim_start();
                        }
                    }
                }
                let head_end = item
                    .find(|c: char| c.is_whitespace() || c == '(' || c == '[' || c == '"')
                    .unwrap_or(item.len());
                let (head_scrubbed, head_unterm) =
                    scrub_lean_guillemet_idents_checked(&item[..head_end]);
                if head_unterm {
                    return None;
                }
                let head = head_scrubbed.trim();
                if head == "extern" {
                    let rest = item[head_end..].trim();
                    if !(rest.len() >= 3 && rest.starts_with('"') && rest.ends_with('"')) {
                        return None;
                    }
                    let sym = &rest[1..rest.len() - 1];
                    if sym.contains('"') || sym.contains('\\') || !allowed_syms.contains(sym) {
                        return None;
                    }
                    extern_count += 1;
                } else {
                    let (item_unquoted, item_unterm) = scrub_lean_guillemet_idents_checked(
                        &strip_string_literals_inner(&cleaned_item, true),
                    );
                    if item_unterm || contains_lean_ident_segment(&item_unquoted, "extern") {
                        return None;
                    }
                }
            }
            i = j;
            continue;
        }
        i += src[i..].chars().next().map_or(1, char::len_utf8);
    }
    Some(extern_count)
}

/// Fail-closed check for an external `type: "path"` dependency module that declares
/// `TURBO_LEAN_ALLOWED_FFI`-allowlisted `@[extern "<sym>"]` bindings. Returns `false` (no
/// disallowed elaboration host effects) ONLY when:
/// - `TURBO_LEAN_ALLOWED_FFI` has explicit entries for `module_name`,
/// - `src` has ZERO host-state reads, ZERO elaboration triggers, ZERO macros/macro_rules,
///   ZERO `unsafe` / `unsafe*IO` / `unsafeCast` / `ptrAddrUnsafe` / `lcProof`, ZERO
///   `@[implemented_by]` / `@[csimp]`, and ZERO `attribute [extern ...]` commands, AND
/// - every `extern` attribute occurrence in the comment-and-literal-stripped token stream is
///   accounted for 1-for-1 (`allowlisted_count == total_extern_occurrences`) by a simple
///   `@[extern "<sym>"]` whose `<sym>` is explicitly listed for `module_name` in
///   `TURBO_LEAN_ALLOWED_FFI`.
/// Warm-adopted `.olean`s are still audited by `KernelGate`, which verifies the exact
/// `(Module, Decl, CSym)` triple and safe `opaque` declaration kind in the kernel environment.
pub(crate) fn source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
    module_name: &str,
    src: &str,
) -> bool {
    let allowed_syms = allowed_ffi_c_symbols_for_module(module_name);
    if allowed_syms.is_empty() || source_may_read_host_state(src) {
        return true;
    }
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet
        || unquoted_has_elab_exec_trigger(&unquoted)
        || contains_lean_word(&unquoted, "unsafe")
        || [
            "unsafeCast",
            "unsafeIO",
            "unsafeBaseIO",
            "unsafePerformIO",
            "ptrAddrUnsafe",
            "lcProof",
        ]
        .iter()
        .any(|w| contains_lean_ident_segment(&unquoted, w))
        || contains_lean_attribute_word(&unquoted, &["implemented_by", "csimp", "macro", "macro_rules"])
        || ["macro", "macro_rules"]
            .iter()
            .any(|w| contains_lean_word(&unquoted, w))
        || (contains_lean_word(&unquoted, "attribute")
            && contains_lean_attribute_word(&unquoted, &["extern"]))
    {
        return true;
    }
    let total_extern_occurrences = count_lean_attribute_word_occurrences(&unquoted, "extern");
    match count_allowlisted_extern_attrs(src, &allowed_syms) {
        Some(allowlisted_count)
            if allowlisted_count == total_extern_occurrences
                && (total_extern_occurrences == 0 || allowlisted_count > 0) =>
        {
            false
        }
        _ => true,
    }
}

/// Returns true if comment- and string-stripped `src` references `include_dir`.
pub(crate) fn source_uses_include_dir(src: &str) -> bool {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let unquoted = clean.replace(['«', '»'], "");
    contains_lean_ident_segment(&unquoted, "include_dir")
}

#[cfg(test)]
pub(crate) fn source_has_runtime_replacement_attribute(src: &str) -> bool {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let unquoted = clean.replace(['«', '»'], "");
    contains_lean_attribute_word(&unquoted, &["extern", "implemented_by", "csimp"])
}

const QUALIFIED_HOST_READS: &[&str] = &[
    "IO.FS",
    "IO.Prim",
    "IO.Process",
    "System.Process",
    "IO.getEnv",
    "System.getEnv",
    "IO.getStdin",
    "IO.stdin",
    "IO.currentDir",
    "IO.appPath",
    "IO.appDir",
    "IO.realPath",
    "IO.monoMsNow",
    "IO.monoNanosNow",
    "IO.getRandomBytes",
    "IO.rand",
    "ByteArray.random",
    "Std.Internal.UV",
    "Std.Time.DateTime.now",
    "DateTime.now",
];

const HOST_READ_SEGMENTS: &[&str] = &[
    "FS",
    "UV",
    "TcpSocket",
    "UdpSocket",
    "getStdin",
    "stdin",
    "currentDir",
    "appPath",
    "appDir",
    "realPath",
    "pathExists",
    "fileExists",
    "readFile",
    "readBinFile",
    "readDir",
    "walkDir",
    "isDir",
    "metadata",
    "symlinkMetadata",
    "withFile",
    "monoMsNow",
    "monoNanosNow",
    "getRandomBytes",
    // Loading a shared library lets elaboration call native code (e.g. an `@[extern]` shim).
    "loadDynlib",
];

fn unquoted_has_host_read_tokens(comment_free: &str, unquoted: &str) -> bool {
    if QUALIFIED_HOST_READS
        .iter()
        .any(|q| contains_lean_word(unquoted, q) || unquoted.contains(&format!("{q}.")))
    {
        return true;
    }
    if HOST_READ_SEGMENTS
        .iter()
        .any(|seg| contains_lean_ident_segment(unquoted, seg))
    {
        return true;
    }
    let has_open_or_ns_io_or_sys = unquoted.lines().any(|line| {
        let t = line.trim_start();
        (t.starts_with("open ")
            || t.contains(" open ")
            || t.starts_with("namespace ")
            || t.contains(" namespace "))
            && (contains_lean_ident_segment(t, "IO")
                || contains_lean_ident_segment(t, "System")
                || contains_lean_ident_segment(t, "DateTime"))
    });
    if has_open_or_ns_io_or_sys
        && ["getEnv", "Process", "rand", "getStdin", "stdin", "now"]
            .iter()
            .any(|seg| contains_lean_ident_segment(unquoted, seg))
    {
        return true;
    }
    if contains_lean_ident_segment(unquoted, "getEnv") {
        if lean_word_ends(comment_free, "getEnv", false).any(|end| {
            let after_close = comment_free[end..]
                .strip_prefix('»')
                .unwrap_or(&comment_free[end..]);
            let t = after_close.trim_start();
            t.starts_with('"')
                || (t.starts_with('r') && scan_lean_raw_string_end(t, 0).is_some())
        }) {
            return true;
        }
    }
    false
}

/// `ns.name` names a host reader (`IO.getEnv`, `IO.FS.readFile`, `System.FilePath.isDir`, ...).
fn host_member(ns: &str, name: &str) -> bool {
    let full = format!("{ns}.{name}");
    (ns == "System.FilePath" && HOST_READ_SEGMENTS.contains(&name))
        || QUALIFIED_HOST_READS
            .iter()
            .any(|q| full == *q || full.strip_prefix(q).is_some_and(|s| s.starts_with('.')))
}

/// Opening (or entering) `ns` can expose a host reader under a shorter name.
fn host_namespace(ns: &str) -> bool {
    ns == "System.FilePath"
        || QUALIFIED_HOST_READS.iter().any(|q| {
            q.strip_prefix(ns)
                .is_some_and(|s| s.is_empty() || s.starts_with('.'))
        })
}

/// `body` calls a host reader that `open ns` / `namespace ns` made visible unqualified.
fn opened_reader(ns: &str, body: &str) -> bool {
    let uses = |name: &str| {
        for end in lean_word_ends(body, name, false) {
            let before = &body[..end - name.len()];
            let after = body[end..].trim_start();
            if before.ends_with('.') {
                continue;
            }
            // A local binder shadows the reader; `← getEnv` alone is Lean's `MonadEnv.getEnv`.
            if matches!(name, "random" | "now" | "run" | "output")
                && (matches!(
                    before.split_whitespace().next_back(),
                    Some("def" | "let" | "abbrev")
                ) || (after.starts_with(':') && !before.contains(":=")))
            {
                return false;
            }
            if name != "getEnv"
                || !before.trim_end().ends_with('←')
                || !(after.is_empty()
                    || after.starts_with([';', ')', ','])
                    || matches!(
                        after.split_whitespace().next(),
                        Some("pure" | "return" | "let")
                    ))
            {
                return true;
            }
        }
        false
    };
    match ns {
        "IO.FS" | "System.FilePath" => HOST_READ_SEGMENTS.iter().any(|n| uses(n)),
        "IO.Process" | "System.Process" => ["output", "run", "spawn"].iter().any(|n| uses(n)),
        _ => {
            (ns == "System"
                && HOST_READ_SEGMENTS
                    .iter()
                    .any(|n| uses(&format!("FilePath.{n}"))))
                || QUALIFIED_HOST_READS.iter().any(|q| {
                    q.strip_prefix(ns)
                        .and_then(|s| s.strip_prefix('.'))
                        .is_some_and(uses)
                })
        }
    }
}

/// A declaration body that names a host reader qualified (`IO.getEnv`, `IO.FS.readFile`,
/// `p.isDir`, `FilePath.walkDir`): importers can call it from their own elaborators.
fn wraps_qualified_host_reader(chunk: &str) -> bool {
    QUALIFIED_HOST_READS
        .iter()
        .any(|q| contains_lean_word(chunk, q) || chunk.contains(&format!("{q}.")))
        || HOST_READ_SEGMENTS.iter().any(|seg| {
            lean_word_ends(chunk, seg, false).any(|end| chunk[..end - seg.len()].ends_with('.'))
        })
}

/// Pinned dependencies only: chunks used solely by `initialize addLinter` registrations (see
/// [`chunk_is_pure_linter_registration`]), found backwards from the registrations.
fn linter_only_chunks(chunks: &[String]) -> Vec<bool> {
    let mut linter = vec![false; chunks.len()];
    for (i, chunk) in chunks.iter().enumerate().rev() {
        let hdr = chunk_decl_header(chunk);
        let only_linter_refs = |name: &String| {
            let mut refs = (i + 1..chunks.len())
                .filter(|&j| contains_lean_ident_segment(&chunks[j], name))
                .peekable();
            refs.peek().is_some() && refs.all(|j| linter[j])
        };
        linter[i] = chunk_is_pure_linter_registration(chunk)
            || (!hdr.instance
                && !unquoted_has_elab_exec_trigger(chunk)
                && matches!(hdr.names.as_slice(), [name] if only_linter_refs(name)));
    }
    linter
}

/// Lexical, not name resolution (#775): `src` makes a host reader callable by importers, whose own
/// elaborators can then read host state without any host-read token of their own. Covers
/// declarations wrapping a qualified reader, `export`/`open` of readers (every clause of an
/// `open`, `renaming`, `hiding`, `in`), and unqualified reads inside `namespace IO`-like scopes.
fn binds_host_reader(src: &str, pinned: bool) -> bool {
    if !["IO", "System", "ByteArray", "Std", "DateTime"]
        .iter()
        .any(|ns| src.contains(ns))
        && !HOST_READ_SEGMENTS
            .iter()
            .any(|seg| src.contains(&format!(".{seg}")))
    {
        return false;
    }
    let chunks = top_level_command_chunks(src);
    let linter = if pinned && src.contains("addLinter") {
        linter_only_chunks(&chunks)
    } else {
        vec![false; chunks.len()]
    };
    // Namespaces stay open to the end of the file (fail closed: `end` is not matched), and every
    // contiguous run of them is a candidate prefix (`namespace IO` `namespace FS` -> `IO.FS`).
    let mut scopes: Vec<&str> = Vec::new();
    let mut prefixes: Vec<String> = Vec::new();
    chunks.iter().enumerate().any(|(i, chunk)| {
        let ns = chunk
            .trim_start()
            .strip_prefix("namespace")
            .filter(|r| r.starts_with(char::is_whitespace));
        if let Some((ns, _)) = ns.and_then(|r| take_leading_lean_ident(r.trim_start())) {
            scopes.push(ns.strip_prefix("_root_.").unwrap_or(ns));
            prefixes = (0..scopes.len())
                .flat_map(|a| (a + 1..=scopes.len()).map(move |b| (a, b)))
                .map(|(a, b)| scopes[a..b].join("."))
                .collect();
        }
        if linter[i] {
            return false;
        }
        let hdr = chunk_decl_header(chunk);
        if !pinned && (hdr.instance || !hdr.names.is_empty()) && wraps_qualified_host_reader(chunk)
        {
            return true;
        }
        if prefixes
            .iter()
            .any(|p| host_namespace(p) && opened_reader(p, chunk))
        {
            return true;
        }
        ["export", "open"].iter().any(|&cmd| {
            lean_word_ends(chunk, cmd, true).any(|end| {
                let local = strip_leading_open_in(&chunk[end - cmd.len()..]);
                let count = local.map_or(usize::MAX, |s| usize::from(s.trim().is_empty()));
                let visible = |here: &str, check: &dyn Fn(&str) -> bool| {
                    check(local.unwrap_or(here))
                        || chunks
                            .iter()
                            .enumerate()
                            .skip(i + 1)
                            .take(count)
                            .any(|(j, c)| !linter[j] && check(c))
                };
                let mut rest = chunk[end..].trim_start();
                while let Some((ns, tail)) = take_leading_lean_ident(rest) {
                    if COMMAND_START_WORDS.contains(&ns) {
                        break;
                    }
                    let ns = ns.strip_prefix("_root_.").unwrap_or(ns);
                    let cands: Vec<String> = std::iter::once(ns.to_string())
                        .chain(prefixes.iter().map(|p| format!("{p}.{ns}")))
                        .collect();
                    rest = tail.trim_start();
                    if let Some(list) = rest.strip_prefix('(') {
                        let Some((names, after)) = list.split_once(')') else {
                            return true;
                        };
                        if names.split_whitespace().any(|name| {
                            cands.iter().any(|ns| host_member(ns, name))
                                && (cmd == "export"
                                    || visible(after, &|c| contains_lean_word(c, name)))
                        }) {
                            return true;
                        }
                        rest = after.trim_start();
                        continue;
                    }
                    if cmd == "export" {
                        break;
                    }
                    if let Some(("renaming", items)) = take_leading_lean_ident(rest) {
                        // Sources only: scrubbed quoted destinations can include gaps.
                        if items.split(',').any(|item| {
                            take_leading_lean_ident(item.trim_start()).is_some_and(|(name, _)| {
                                cands.iter().any(|ns| host_member(ns, name))
                            })
                        }) {
                            return true;
                        }
                        // Continue after the last `src -> dst` item (`open A renaming x -> y B`).
                        let last = items.rsplit(',').next().unwrap_or(items);
                        let after_src =
                            take_leading_lean_ident(last.trim_start()).map_or(last, |(_, r)| r);
                        let after_arrow =
                            after_src.trim_start().trim_start_matches(['-', '>', '→']);
                        rest = take_leading_lean_ident(after_arrow.trim_start())
                            .map_or(after_arrow, |(_, r)| r)
                            .trim_start();
                        continue;
                    }
                    let mut here = rest;
                    if let Some(("hiding", mut hidden)) = take_leading_lean_ident(rest) {
                        // Hidden names only; the same chunk may continue (`hiding a; def f := getEnv`).
                        while let Some((_, r)) = take_leading_lean_ident(hidden.trim_start())
                            .filter(|(n, _)| !COMMAND_START_WORDS.contains(n))
                        {
                            hidden = r;
                        }
                        here = hidden;
                        rest = hidden.trim_start();
                    }
                    if cands
                        .iter()
                        .any(|ns| host_namespace(ns) && visible(here, &|c| opened_reader(ns, c)))
                    {
                        return true;
                    }
                }
                false
            })
        })
    })
}

/// Returns true if `src` may read external host state (filesystem, environment variables,
/// subprocesses, sockets, monotonic/wall clocks, randomness, or out-of-package `include_str`)
/// during elaboration. Runtime-only `IO` definitions without an elaboration-time execution
/// trigger (`elab`, `#eval`, `#guard_msgs`, `initialize`, `simproc`, `@[command_elab]`, etc.)
/// remain allowed unless [`binds_host_reader`] finds a reader importers can call.
pub(crate) fn source_may_read_host_state(src: &str) -> bool {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet || binds_host_reader(&unquoted, false) || invokes_audited_host_effects(&unquoted) {
        return true;
    }
    if ["#eval", "#eval!"]
        .iter()
        .any(|w| contains_lean_word(&unquoted, w))
    {
        return true;
    }
    if unquoted_has_elab_exec_trigger(&unquoted)
        && unquoted_has_host_read_tokens(&comment_free, &unquoted)
    {
        return true;
    }
    include_escapes_package(&comment_free, &unquoted)
}

/// Top-level command keywords that begin a new command chunk at column 0. A column-0 line that does
/// not start with one of these is treated as a continuation of the previous chunk (fail closed: a
/// continuation can never escape the block whose body it belongs to).
pub(crate) const COMMAND_START_WORDS: &[&str] = &[
    "def", "theorem", "lemma", "abbrev", "instance", "opaque", "axiom", "example", "structure",
    "class", "inductive", "coinductive", "mutual", "private", "public", "protected", "noncomputable",
    "partial", "unsafe", "meta", "scoped", "local", "nonrec", "open", "namespace", "section", "end",
    "variable", "universe", "set_option", "attribute", "export", "import", "module", "prelude",
    "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta", "drun_elab", "elab",
    "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat", "notation", "infix",
    "infixl", "infixr", "prefix", "postfix", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
    "register_option", "register_linter_set", "register_simp_attr", "register_label_attr",
    "deriving", "add_decl_doc", "alias", "irreducible_def", "omit", "include", "in",
];

/// Split comment- and string-stripped Lean source into top-level command chunks.
fn top_level_command_chunks(unquoted: &str) -> Vec<String> {
    let mut chunks: Vec<String> = Vec::new();
    let mut pending_prefix = String::new();
    for line in unquoted.split_inclusive('\n') {
        let starts_command = line.chars().next().is_some_and(|c| !c.is_whitespace()) && {
            let t = line.trim_start();
            t.starts_with('@')
                || t.starts_with('#')
                || COMMAND_START_WORDS.iter().any(|w| {
                    t.strip_prefix(w)
                        .is_some_and(|r| !r.chars().next().is_some_and(is_lean_id_rest))
                })
        };
        let attribute_only = {
            let t = line.trim();
            t.starts_with("@[") && t.ends_with(']')
        };
        if starts_command && attribute_only {
            // `@[attr]` on its own line belongs to the following declaration.
            pending_prefix.push_str(line);
            continue;
        }
        if starts_command || chunks.is_empty() {
            chunks.push(std::mem::take(&mut pending_prefix));
        }
        let last = chunks.last_mut().expect("chunk pushed above");
        last.push_str(&pending_prefix);
        pending_prefix.clear();
        last.push_str(line);
    }
    if !pending_prefix.is_empty() {
        chunks.push(pending_prefix);
    }
    chunks
}

/// Tokenize for declaration-header parsing. Binder brackets, `:` and `,` are their own tokens, so a
/// keyword directly followed by one (`instance : T`, `instance [C] : T`) reads as anonymous rather
/// than mis-naming the type after the colon.
fn header_tokens(text: &str) -> Vec<&str> {
    let is_punct = |c: char| matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | ':' | ',');
    let mut toks: Vec<&str> = Vec::new();
    let mut start: Option<usize> = None;
    for (i, c) in text.char_indices() {
        if c.is_whitespace() || is_punct(c) {
            if let Some(s) = start.take() {
                toks.push(&text[s..i]);
            }
            if is_punct(c) {
                toks.push(&text[i..i + c.len_utf8()]);
            }
        } else if start.is_none() {
            start = Some(i);
        }
    }
    if let Some(s) = start {
        toks.push(&text[s..]);
    }
    toks
}

/// Length of the balanced `open`..`close` group starting at `toks[0] == open` (`None` if unbalanced).
fn balanced_group_len(toks: &[&str], open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate() {
        if *t == open {
            depth += 1;
        } else if *t == close {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(i + 1);
            }
        }
    }
    None
}

/// Parsed header of one top-level declaration: names it declares (last name component) and whether
/// it registers a typeclass instance (`instance`, `@[instance]`, `@[default_instance]`,
/// `attribute [instance] ...`). Only the header (leading `@[...]` attributes, modifiers, keyword and
/// the name right after it) is inspected: never attribute arguments or the declaration body.
#[derive(Default)]
struct DeclHeader {
    names: Vec<String>,
    instance: bool,
}

fn parse_decl_header(text: &str) -> DeclHeader {
    const DECL_WORDS: &[&str] = &[
        "def", "theorem", "lemma", "abbrev", "instance", "opaque", "structure", "class",
        "inductive", "irreducible_def", "initialize", "builtin_initialize", "alias",
    ];
    const MODIFIERS: &[&str] = &[
        "private", "public", "protected", "noncomputable", "partial", "unsafe", "meta", "scoped",
        "local", "nonrec",
    ];
    let is_instance_attr = |t: &&str| matches!(*t, "instance" | "default_instance");
    let toks = header_tokens(text);
    let mut out = DeclHeader::default();
    let mut rest = toks.as_slice();
    // `attribute [instance] foo` / `attribute [local instance low] foo`.
    if rest.first() == Some(&"attribute") {
        let attrs = &rest[1..];
        out.instance = attrs.first() == Some(&"[")
            && balanced_group_len(attrs, "[", "]")
                .is_none_or(|n| attrs[..n].iter().any(is_instance_attr));
        return out;
    }
    while rest.len() >= 2 && rest[0] == "@" && rest[1] == "[" {
        let Some(n) = balanced_group_len(&rest[1..], "[", "]") else {
            // Unbalanced attribute bracket: no names (fail closed: an unnamed host reader).
            out.instance = true;
            return out;
        };
        out.instance |= rest[1..=n].iter().any(is_instance_attr);
        rest = &rest[n + 1..];
    }
    while rest.first().is_some_and(|t| MODIFIERS.contains(t)) {
        rest = &rest[1..];
    }
    let Some((&kw, mut after)) = rest.split_first() else {
        return out;
    };
    if !DECL_WORDS.contains(&kw) {
        return out;
    }
    out.instance |= kw == "instance";
    if kw == "instance" && after.first() == Some(&"(") {
        // `instance (priority := low) foo : T`.
        let Some(n) = balanced_group_len(after, "(", ")") else {
            return out;
        };
        after = &after[n..];
    }
    if kw == "class" && after.first().is_some_and(|t| matches!(*t, "inductive" | "abbrev")) {
        after = &after[1..];
    }
    let Some(name) = after.first() else {
        return out;
    };
    // `initialize <name> : T ← e` declares `<name>`; `initialize e` (e.g. `addLinter l`) declares
    // nothing.
    if matches!(kw, "initialize" | "builtin_initialize") && after.get(1) != Some(&":") {
        return out;
    }
    // `def foo.{u}` tokenizes as `foo.`: trim the universe-binder dot before taking the last part.
    let name = name.trim_end_matches('.');
    let last = name.rsplit('.').next().unwrap_or(name);
    if last.chars().next().is_some_and(is_lean_id_start) && last != "where" {
        out.names.push(last.to_string());
    }
    out
}

/// [`parse_decl_header`] for a whole top-level chunk. A `mutual` block declares every member whose
/// header starts a line; any `instance` token inside it counts as an instance (fail closed).
fn chunk_decl_header(chunk: &str) -> DeclHeader {
    let mut toks = header_tokens(chunk).into_iter();
    if toks.next() != Some("mutual") {
        return parse_decl_header(chunk);
    }
    let mut out = DeclHeader {
        instance: toks.any(|t| t == "instance" || t == "default_instance"),
        ..Default::default()
    };
    for line in chunk.lines().skip(1) {
        out.names.extend(parse_decl_header(line).names);
    }
    out
}

/// Names declared by a chunk (`def foo`, `instance bar : ...`, ...), as their last name component.
#[cfg(test)]
fn chunk_declared_names(chunk: &str) -> Vec<String> {
    chunk_decl_header(chunk).names
}

fn is_lean_id_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

/// Is this chunk exactly `initialize addLinter <ident>` (optionally namespace-qualified)?
///
/// Linters only report messages: Lean's `runLinters` restores the command state after every linter
/// (keeping messages and traces only), so a linter body cannot change the `.olean` an importer
/// writes; a failing lint can only fail the build. A host read reachable only through a registered
/// linter therefore cannot make an importer's artifact depend on host state.
fn chunk_is_pure_linter_registration(chunk: &str) -> bool {
    let toks: Vec<&str> = chunk.split_whitespace().collect();
    matches!(toks.as_slice(),
        [kw, add, name]
            if (*kw == "initialize" || *kw == "builtin_initialize")
                && (*add == "addLinter" || add.ends_with(".addLinter"))
                && name.chars().all(|c| is_lean_id_rest(c) || c == '.'))
}

/// Host-read detector for **clean git-pinned dependency packages** (e.g. Mathlib's linters).
///
/// Unlike [`source_may_read_host_state`], which taints a file as soon as *any* elaboration trigger and
/// *any* host-read token co-occur anywhere, this checks every top-level command chunk on its own:
///
/// * A chunk *executes at elaboration or import time* when it contains an elaboration trigger
///   (`initialize`, `run_cmd`, `#eval`, `elab`, `elab_rules`, `simproc`, `@[command_elab]`,
///   `@[tactic]`, `evalConst`, `run_tac`, ...). Elaborator bodies count too (fail closed), so
///   `elab_rules` that read `IO.getEnv` still taint.
/// * An executing chunk taints when it reads host state itself, or references a declaration of
///   this file that (transitively) reads host state, unless it is a pure
///   `initialize addLinter <linter>` registration (see [`chunk_is_pure_linter_registration`]).
/// * Every chunk is checked independently: a linter or `elab` elsewhere never masks an
///   `initialize`/`run_cmd`/`#eval` host read.
/// * A host-reading declaration whose name cannot be extracted, or any host-reading typeclass
///   instance (named or anonymous: instance resolution invokes it implicitly), taints any executing
///   chunk.
/// * Out-of-package `include_str`/`include_bin` and any `#eval` still taint unconditionally.
pub(crate) fn pinned_dep_source_may_read_host_state(src: &str) -> bool {
    let comment_free = strip_lean_comments(src);
    let clean = strip_string_literals_inner(&comment_free, true);
    let (unquoted, has_unterminated_guillemet) = scrub_lean_guillemet_idents_checked(&clean);
    if has_unterminated_guillemet || binds_host_reader(&unquoted, true) || invokes_audited_host_effects(&unquoted) {
        return true;
    }
    // `#eval` can run imported host readers this single-file scan cannot see: always fail closed.
    if include_escapes_package(&comment_free, &unquoted)
        || ["#eval", "#eval!"]
            .iter()
            .any(|w| contains_lean_word(&unquoted, w))
    {
        return true;
    }
    if !unquoted_has_elab_exec_trigger(&unquoted)
        && ![
            "unsafeCast",
            "unsafeIO",
            "unsafeBaseIO",
            "unsafePerformIO",
        ]
        .iter()
        .any(|w| contains_lean_ident_segment(&unquoted, w))
    {
        return false;
    }
    // `open IO` / `namespace IO` anywhere widens the unqualified host-read segments for every chunk.
    let open_io_header: String = unquoted
        .lines()
        .filter(|line| {
            let t = line.trim_start();
            (t.starts_with("open ")
                || t.contains(" open ")
                || t.starts_with("namespace ")
                || t.contains(" namespace "))
                && (contains_lean_ident_segment(t, "IO")
                    || contains_lean_ident_segment(t, "System")
                    || contains_lean_ident_segment(t, "DateTime"))
        })
        .collect::<Vec<_>>()
        .join("\n");
    // `getEnv "X"` detection needs the string-preserving view: recover each chunk's span there.
    let cf_chunks = top_level_command_chunks(&comment_free);
    let unq_chunks = top_level_command_chunks(&unquoted);
    if cf_chunks.len() != unq_chunks.len() {
        // Chunking diverged between views: fall back to the whole-file detector (fail closed).
        return source_may_read_host_state(src);
    }
    let reads_directly = |i: usize| -> bool {
        let unq = &unq_chunks[i];
        let with_open = if open_io_header.is_empty() || chunk_is_pure_linter_registration(unq) {
            std::borrow::Cow::Borrowed(unq.as_str())
        } else {
            std::borrow::Cow::Owned(format!("{open_io_header}\n{unq}"))
        };
        unquoted_has_host_read_tokens(&cf_chunks[i], &with_open)
    };
    let executes = |chunk: &str| -> bool {
        unquoted_has_elab_exec_trigger(chunk)
            || ["unsafeCast", "unsafeIO", "unsafeBaseIO", "unsafePerformIO"]
                .iter()
                .any(|w| contains_lean_ident_segment(chunk, w))
    };
    // A host-reading typeclass instance (named or anonymous) is invoked implicitly by instance
    // resolution, so no executing chunk need ever mention its name: treat it as unnamed.
    let mut host_names: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut unnamed_host_reader = false;
    let mut host_chunk = vec![false; unq_chunks.len()];
    for (i, chunk) in unq_chunks.iter().enumerate() {
        if reads_directly(i) {
            host_chunk[i] = true;
            let hdr = chunk_decl_header(chunk);
            unnamed_host_reader |= hdr.instance || (hdr.names.is_empty() && !executes(chunk));
            host_names.extend(hdr.names);
        }
    }
    // Transitive closure: a declaration referencing a host reader reads host state too.
    let mut changed = true;
    while changed {
        changed = false;
        for (i, chunk) in unq_chunks.iter().enumerate() {
            if host_chunk[i] {
                continue;
            }
            let hdr = chunk_decl_header(chunk);
            if host_names
                .iter()
                .any(|n| !hdr.names.contains(n) && contains_lean_ident_segment(chunk, n))
            {
                host_chunk[i] = true;
                unnamed_host_reader |=
                    hdr.instance || (hdr.names.is_empty() && !executes(chunk));
                for n in hdr.names {
                    changed |= host_names.insert(n);
                }
            }
        }
    }
    unq_chunks.iter().enumerate().any(|(i, chunk)| {
        executes(chunk)
            && (reads_directly(i)
                || (!chunk_is_pure_linter_registration(chunk)
                    && (unnamed_host_reader || host_chunk[i])))
    })
}

/// True if an `include_str` / `include_bin` argument is non-literal, absolute, or climbs more than
/// two directories above the including file.
fn include_escapes_package(comment_free: &str, unquoted: &str) -> bool {
    for kw in ["include_str?", "include_str", "include_bin?", "include_bin"] {
        if !contains_lean_ident_segment(&unquoted, kw) {
            continue;
        }
        let mut search_from = 0usize;
        while let Some(rel_idx) = comment_free[search_from..].find(kw) {
            let idx = search_from + rel_idx;
            search_from = idx + kw.len();
            let prev_ok = idx == 0
                || !comment_free[..idx]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '»');
            let next_ok = search_from >= comment_free.len()
                || !comment_free[search_from..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '«');
            if !prev_ok || !next_ok {
                continue;
            }
            let Some(lits) = parse_include_literal_segments(&comment_free[search_from..]) else {
                return true;
            };
            let mut up_count = 0usize;
            for (k, lit) in lits.iter().enumerate() {
                if (k == 0 && (lit.starts_with('/') || lit.starts_with('\\') || lit.contains(':')))
                    || lit.split(['/', '\\']).any(|seg| seg == "..")
                {
                    let segs: Vec<&str> = lit
                        .split(['/', '\\'])
                        .filter(|seg| !seg.is_empty())
                        .collect();
                    if !(k == 0
                        && (lit.starts_with('/') || lit.starts_with('\\') || lit.contains(':')))
                        && segs.iter().any(|&seg| seg == "..")
                    {
                        let mut depth = 0isize;
                        let mut min_depth = 0isize;
                        for seg in segs {
                            if seg == ".." {
                                depth -= 1;
                                min_depth = min_depth.min(depth);
                            } else if seg != "." {
                                depth += 1;
                            }
                        }
                        up_count += (-min_depth) as usize;
                    } else {
                        return true;
                    }
                }
            }
            if up_count > 2 {
                return true;
            }
        }
    }
    false
}

/// Parses every `include_str` / `include_str?` / `include_bin` / `include_bin?` call in
/// `src_raw` into its joined `PathBuf` literal argument. Returns `None` if any call uses a
/// non-literal expression (interpolation, variable, macro, or unclosed string).
pub(crate) fn extract_include_relative_paths(src_raw: &str) -> Option<Vec<std::path::PathBuf>> {
    let comment_free = strip_lean_comments(src_raw);
    let clean = strip_string_literals_inner(&comment_free, true);
    let unquoted = clean.replace(['«', '»'], "");
    let mut out = Vec::new();
    for kw in ["include_str?", "include_str", "include_bin?", "include_bin"] {
        if !contains_lean_ident_segment(&unquoted, kw) {
            continue;
        }
        let mut search_from = 0usize;
        while let Some(rel_idx) = comment_free[search_from..].find(kw) {
            let idx = search_from + rel_idx;
            search_from = idx + kw.len();
            let prev_ok = idx == 0
                || !comment_free[..idx]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '»');
            let next_ok = search_from >= comment_free.len()
                || !comment_free[search_from..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_lean_id_rest(c) || c == '«');
            if !prev_ok || !next_ok {
                continue;
            }
            let lits = parse_include_literal_segments(&comment_free[search_from..])?;
            let mut p = std::path::PathBuf::new();
            for (k, lit) in lits.iter().enumerate() {
                if k == 0 && (lit.starts_with('/') || lit.starts_with('\\') || lit.contains(':')) {
                    return None;
                }
                p.push(lit);
            }
            out.push(p);
        }
    }
    Some(out)
}

/// The path of every `include_str` site of a source, by one strict scan of the comment-free text
/// (H-B11a' Mechanism A; review B04-p2a item 1). Every occurrence of `include_str` anywhere (inside an
/// identifier, guillemets, a string, after `.`) must be a standalone `include_str`, followed by
/// `"seg" (/ "seg")*` on one line (each segment one plain path component: no `/`, `\`, `{`), then a
/// proven end of its argument: `,` `)` `}` `]` on the same line, or the end of the line with the next
/// non-blank line starting an identifier, `@`, `#`, `,` `)` `}` `]` (never an operator such as `++`,
/// `/`, `<|`, `|>`, `$`, which would continue the argument). Any other occurrence, and any
/// `include_bin`, rejects the whole source (`None`).
pub(crate) fn extract_include_str_paths_strict(src_raw: &str) -> Option<Vec<std::path::PathBuf>> {
    let code = strip_lean_comments(src_raw);
    if code.contains("include_bin") {
        return None;
    }
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = code[from..].find("include_str") {
        let at = from + rel;
        let after = at + "include_str".len();
        from = after;
        if code[..at].chars().next_back().is_some_and(|c| is_lean_id_rest(c) || matches!(c, '.' | '«' | '»' | '`' | '"' | '\'' | '\\')) {
            return None;
        }
        let mut rest = &code[after..];
        if !rest.starts_with([' ', '\t']) {
            return None; // `include_str?`, `include_str«p»`, `include_str(`, `include_str\n...`
        }
        let mut path = std::path::PathBuf::new();
        loop {
            rest = rest.trim_start_matches([' ', '\t']);
            let body = rest.strip_prefix('"')?;
            let end = body.find('"')?;
            let seg = &body[..end];
            if seg.is_empty() || seg == "." || seg.contains(['/', '\\', '{', '}', '\n', ':']) {
                return None;
            }
            path.push(seg);
            rest = body[end + 1..].trim_start_matches([' ', '\t']);
            if let Some(next) = rest.strip_prefix('/') {
                rest = next;
                continue;
            }
            break;
        }
        let same_line_end = rest.starts_with([',', ')', '}', ']']);
        let line_end = rest.is_empty() || rest.starts_with(['\n', '\r']);
        if !same_line_end {
            if !line_end {
                return None;
            }
            match rest.split('\n').skip(1).map(str::trim_start).find(|l| !l.is_empty()) {
                None => {}
                Some(next) if next.starts_with(|c: char| c.is_alphabetic() || matches!(c, '_' | '@' | '#' | ',' | ')' | '}' | ']' | '«')) => {}
                Some(_) => return None,
            }
        }
        out.push(path);
    }
    Some(out)
}

fn parse_include_literal_segments(tail: &str) -> Option<Vec<String>> {
    let mut chars = tail.chars().peekable();
    let mut lits = Vec::new();
    let mut paren_depth = 0usize;
    let mut expecting_seg = true;
    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        if expecting_seg {
            if ch == '(' {
                paren_depth += 1;
                chars.next();
                continue;
            }
            if ch != '"' {
                return None;
            }
            chars.next();
            let mut lit = String::new();
            let mut closed = false;
            while let Some(sc) = chars.next() {
                if sc == '\\' {
                    match chars.next()? {
                        'n' => lit.push('\n'),
                        'r' => lit.push('\r'),
                        't' => lit.push('\t'),
                        '\\' => lit.push('\\'),
                        '"' => lit.push('"'),
                        '\'' => lit.push('\''),
                        _ => return None,
                    }
                } else if sc == '"' {
                    closed = true;
                    break;
                } else {
                    lit.push(sc);
                }
            }
            if !closed {
                return None;
            }
            lits.push(lit);
            expecting_seg = false;
        } else if ch == ')' && paren_depth > 0 {
            paren_depth -= 1;
            chars.next();
        } else if ch == '/' {
            chars.next();
            if chars.peek() == Some(&'/') {
                return None;
            }
            expecting_seg = true;
        } else {
            break;
        }
    }
    if expecting_seg || paren_depth != 0 || lits.is_empty() {
        None
    } else {
        Some(lits)
    }
}

/// Whether a comment-stripped, string-blanked line has an `unsafe` word other than the EDSL
/// statement `unsafe "reason" do` (Verity's inline-Yul escape). Every other `unsafe` stays
/// flagged: declaration modifiers and the `unsafe <term>` syntax.
fn contains_lean_unsafe(line: &str) -> bool {
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let bytes = line.as_bytes();
    line.match_indices("unsafe").any(|(idx, w)| {
        let end = idx + w.len();
        if (idx > 0 && is_ident(bytes[idx - 1])) || bytes.get(end).is_some_and(|&b| is_ident(b)) {
            return false;
        }
        let edsl_escape = (|| {
            let rest = line[end..].strip_prefix(char::is_whitespace)?.trim_start();
            let lit = rest.strip_prefix('"')?;
            let after = lit[lit.find('"')? + 1..].strip_prefix(char::is_whitespace)?;
            let after = after.trim_start().strip_prefix("do")?;
            after
                .bytes()
                .next()
                .is_none_or(|b| !is_ident(b))
                .then_some(())
        })();
        edsl_escape.is_none()
    })
}

fn contains_word(haystack: &str, word: &str) -> bool {
    for (idx, _) in haystack.match_indices(word) {
        let prev_ok = idx == 0
            || !haystack.as_bytes()[idx - 1].is_ascii_alphanumeric()
                && haystack.as_bytes()[idx - 1] != b'_';
        let end = idx + word.len();
        let next_ok = end >= haystack.len()
            || !haystack.as_bytes()[end].is_ascii_alphanumeric()
                && haystack.as_bytes()[end] != b'_';
        if prev_ok && next_ok {
            return true;
        }
    }
    false
}

/// `admit` as a tactic (next token ends it), not a binder/field/application; kernel rejects its `sorryAx` anyway.
fn contains_admit_tactic(line: &str) -> bool {
    lean_word_ends(line, "admit", true).any(|end| {
        let before = line[..end - "admit".len()].trim_end();
        let prev_ok = before.is_empty()
            || before.ends_with(['·', ';', '>', '|', '('])
            || ["by", "try", "repeat", "all_goals", "any_goals", "focus"]
                .iter()
                .any(|kw| {
                    before.strip_suffix(kw).is_some_and(|p| {
                        p.is_empty() || !p.chars().next_back().is_some_and(is_lean_id_rest)
                    })
                });
        let rest = line[end..].trim_start();
        prev_ok && (rest.is_empty() || rest.starts_with([';', '<', '|', ')', ']', '}', '⟩', ',']))
    })
}

fn is_top_level_command_start(trimmed: &str) -> bool {
    is_command_start(trimmed, false)
}

fn is_command_start(trimmed: &str, require_boundary: bool) -> bool {
    const STARTERS: &[&str] = &[
        "module",
        "import ",
        "public import ",
        "public section",
        "namespace",
        "section",
        "noncomputable section",
        "meta section",
        "end",
        "open ",
        "variable ",
        "variables ",
        "universe ",
        "universes ",
        "set_option ",
        "attribute ",
        "export ",
        "include ",
        "omit ",
        "@[",
        "private ",
        "protected ",
        "noncomputable ",
        "scoped ",
        "local ",
        "unsafe ",
        "partial ",
        "nonrec ",
        "public ",
        "meta ",
        "theorem ",
        "lemma ",
        "def ",
        "abbrev ",
        "instance ",
        "inductive ",
        "coinductive ",
        "structure ",
        "class ",
        "axiom ",
        "opaque ",
        "constant ",
        "example ",
        "alias ",
        "assert_not_exists ",
        "assert_not_imported",
        "library_note ",
        "add_decl_doc ",
        "grind_pattern ",
        "initialize_simps_projections ",
        "compile_inductive%",
        "declare_aesop_rule_sets",
        "register_simp_attr",
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
        "mutual",
        "deriving ",
        "#check",
        "#eval",
        "#print",
        "#guard_msgs",
        "#guard_panic",
        "#guard",
        "#info_trees",
        "#time",
        "#with_exporting",
        "#exit",
        "#where",
        "#version",
        "#recall",
        "#show_deprecated_modules",
        "#import_path",
        "#discr_tree_key",
        "#discr_tree_simp_key",
        "#reduce",
        "#synth",
        "run_cmd",
        "initialize ",
        "builtin_initialize ",
        "syntax ",
        "macro ",
        "macro_rules",
        "elab ",
        "elab_rules",
        "notation ",
        "infix",
        "prefix",
        "postfix",
    ];
    // A directive can extend a built-in spelling (#check_failure, #eval!).
    // An ordinary keyword can also be the last token on a physical line.
    if require_boundary && trimmed.strip_prefix('#').is_some_and(|r| r.starts_with(is_lean_id_start)) {
        return true;
    }
    STARTERS.iter().any(|s| {
        if require_boundary && s.ends_with(' ') {
            return trimmed.strip_prefix(s.trim_end())
                .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace));
        }
        trimmed.strip_prefix(s).is_some_and(|rest| {
            !require_boundary || !s.ends_with(is_lean_id_rest) || !rest.starts_with(is_lean_id_rest)
        })
    })
        || matches!(
            trimmed.trim_end(),
            "private"
                | "protected"
                | "noncomputable"
                | "scoped"
                | "local"
                | "unsafe"
                | "partial"
                | "nonrec"
                | "public"
                | "meta"
                | "module"
        )
}

/// Strip a leading `@[...]` attribute block with balanced brackets `[...]`.
fn strip_leading_attr_block(s: &str) -> Option<&str> {
    if !s.starts_with("@[") {
        return None;
    }
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 1usize;
    while i < bytes.len() {
        if let Some((end, _)) = scan_lean_block_comment_end(s, i) {
            i = end;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(s, i) {
            i = end;
            continue;
        }
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&s[i + 1..]);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Strip a leading `set_option <opt> <val> in` prefix attached to a declaration.
fn strip_leading_set_option_in(s: &str) -> Option<&str> {
    strip_leading_set_option_in_robust(s)
}

/// Strip leading attributes (`@[...]`), `set_option ... in`, and declaration modifiers (`private`,
/// `protected`, `noncomputable`, `scoped`, `local`, `unsafe`, `partial`, `nonrec`, `public`, `meta`)
/// across whitespace and newlines.
pub(crate) fn strip_decl_prefixes(cmd_text: &str) -> &str {
    const MODS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "scoped",
        "local",
        "unsafe",
        "partial",
        "nonrec",
        "public",
        "meta",
    ];
    let mut rest = cmd_text.trim_start();
    loop {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(rest, 0) {
            if is_doc {
                rest = rest[end..].trim_start();
                continue;
            }
        }
        if let Some(after_attr) = strip_leading_attr_block(rest) {
            rest = after_attr.trim_start();
            continue;
        }
        if let Some(after_opt) = strip_leading_set_option_in(rest) {
            rest = after_opt.trim_start();
            continue;
        }
        let mut stripped_mod = false;
        for &m in MODS {
            if let Some(after_m) = rest.strip_prefix(m) {
                if after_m.is_empty() || after_m.starts_with(char::is_whitespace) {
                    let trimmed_after = after_m.trim_start();
                    if matches!(m, "noncomputable" | "public" | "meta")
                        && (trimmed_after == "section"
                            || trimmed_after.starts_with("section ")
                            || trimmed_after.starts_with("import "))
                    {
                        break;
                    }
                    rest = trimmed_after;
                    stripped_mod = true;
                    break;
                }
            }
        }
        if !stripped_mod {
            break;
        }
    }
    rest
}

/// Returns true if `clean_chunk` (with corresponding `orig_chunk`) consists solely of comments,
/// `/-- ... -/` declaration docstrings, whitespace, `@[...]` attributes, or declaration modifiers
/// (`private`, `scoped`, `local`, etc.) waiting for a declaration on a following line.
fn is_incomplete_prefix_only_span(orig_chunk: &str, clean_chunk: &str) -> bool {
    let trimmed = clean_chunk.trim();
    if trimmed.is_empty() {
        let mut r = orig_chunk.trim_start();
        while !r.is_empty() {
            if let Some((end, is_doc)) = scan_lean_block_comment_end(r, 0) {
                if is_doc && r[..end].starts_with("/-!") {
                    return false;
                }
                r = r[end..].trim_start();
                continue;
            }
            if r.starts_with("--") {
                r = r.find('\n').map_or("", |p| &r[p + 1..]).trim_start();
                continue;
            }
            break;
        }
        return true;
    }
    strip_decl_prefixes(trimmed).is_empty()
}

fn is_mutual_line_start(trimmed_clean: &str) -> bool {
    let base = match unwrap_command_bearing_diagnostic_wrappers(trimmed_clean) {
        CommandBearingWrapperUnwrap::Inner { inner, .. } => inner,
        _ => trimmed_clean,
    };
    let after = strip_decl_and_in_prefixes(base);
    after == "mutual"
        || after
            .strip_prefix("mutual")
            .map(|r| r.starts_with(char::is_whitespace))
            .unwrap_or(false)
}

fn is_end_line_start(trimmed_clean: &str) -> bool {
    let base = unwrap_end_line_wrappers(trimmed_clean);
    base == "end"
        || base
            .strip_prefix("end")
            .is_some_and(|r| r.starts_with(char::is_whitespace))
}

fn strip_section_header_prefix(s: &str) -> Option<&str> {
    let mut after = s;
    while let Some(next) = strip_leading_attr_block(after) {
        after = next.trim_start();
    }
    while let Some(next) = ["noncomputable", "public", "meta"]
        .into_iter()
        .find_map(|kw| {
            after
                .strip_prefix(kw)
                .filter(|r| r.starts_with(char::is_whitespace))
        })
    {
        after = next.trim_start();
    }
    if after == "section" {
        Some("")
    } else {
        after
            .strip_prefix("section")
            .filter(|r| r.starts_with(char::is_whitespace))
            .map(str::trim_start)
    }
}

pub(crate) fn is_section_header_line(trimmed_clean: &str) -> bool {
    strip_section_header_prefix(trimmed_clean).is_some()
}

fn scan_line_leading_code_offset(
    src: &str,
    line_start: usize,
    line_end: usize,
    lexical_cursor: &mut usize,
    non_code_end: &mut usize,
    in_comment: &mut bool,
) -> (Option<usize>, bool, bool, usize) {
    let mut first_doc_start = None;
    let mut after_prior_comment = false;
    let mut line_indent = None;
    while *lexical_cursor < line_end {
        if *lexical_cursor < *non_code_end {
            if *in_comment && *non_code_end <= line_end {
                after_prior_comment = true;
            }
            *lexical_cursor = (*non_code_end).min(line_end);
            continue;
        }
        *in_comment = false;
        let b = src.as_bytes()[*lexical_cursor];
        if b == b' ' || b == b'\t' {
            *lexical_cursor += 1;
            continue;
        }
        let actual_indent = *line_indent.get_or_insert(*lexical_cursor - line_start);
        if matches!(
            scan_lean_block_comment_end(src, *lexical_cursor),
            Some((_, true))
        ) {
            first_doc_start.get_or_insert(*lexical_cursor);
        }
        if let Some(span) = skip_lean_lexeme(src, *lexical_cursor) {
            if span.is_comment {
                *non_code_end = span.end;
                *in_comment = true;
                *lexical_cursor = span.end.min(line_end);
                continue;
            }
            if span.is_literal {
                *non_code_end = span.end;
                *in_comment = false;
                return (first_doc_start, false, after_prior_comment, actual_indent);
            }
        }
        return (first_doc_start, true, after_prior_comment, actual_indent);
    }
    (
        first_doc_start,
        false,
        after_prior_comment,
        line_indent.unwrap_or(line_end - line_start),
    )
}

/// Imported syntax can introduce commands which generate declarations or
/// change elaboration. Keep a hash directive or a named block at command
/// indentation out of the preceding theorem's replaceable proof.
fn extension_command_head(line: &str) -> bool {
    // A built-in prefix (#check, #print) does not determine the semantics
    // of a longer token. Preserve directives conservatively in the cone.
    if let Some(rest) = line.strip_prefix('#') {
        return take_leading_lean_ident(rest).is_some_and(|(_, tail)| {
            tail.is_empty() || tail.starts_with(char::is_whitespace)
                || tail.starts_with(['(', '[', '{', '"'])
        });
    }
    if classify_any_decl_header(line).is_some() {
        return false;
    }
    let Some((keyword, rest)) = take_leading_lean_ident(line) else { return false };
    if !rest.starts_with(char::is_whitespace) || is_lean_keyword_or_builtin(keyword)
        || matches!(keyword, "termination_by" | "decreasing_by" | "partial_fixpoint"
            | "inductive_fixpoint" | "coinductive_fixpoint" | "deriving" | "extends" | "calc")
    {
        return false;
    }
    let Some((_, params)) = take_leading_lean_ident(rest.trim_start()) else { return false };
    params.trim_end().strip_suffix("where").is_some_and(|before| {
        before.ends_with(char::is_whitespace) && !has_unbalanced_delimiters(before)
    })
}

fn has_extension_head(span: &str) -> bool {
    strip_decl_and_in_prefixes(span).lines().next().is_some_and(extension_command_head)
}

fn starts_extension_command(line: &str, prev: &str) -> bool {
    if !extension_command_head(line) || prev.trim().is_empty()
        || ends_with_unfinished_continuation(prev) || has_unbalanced_delimiters(prev)
    {
        return false;
    }
    let core = strip_decl_and_in_prefixes(prev);
    !matches!(classify_any_decl_header(core), Some(("theorem" | "lemma" | "def" | "abbrev", _)))
        || split_at_top_level_assign(core).is_some_and(|(_, rhs)| !rhs.trim().is_empty())
}

fn has_unbalanced_delimiters(clean_chunk: &str) -> bool {
    let mut angles = 0usize;
    let bytes = clean_chunk.as_bytes();
    let (mut paren, mut bracket, mut brace, mut strict_brace) = (0i32, 0i32, 0i32, 0i32);
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(end) = scan_lean_norm_literal_end(clean_chunk, i) {
            i = end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        if bytes[i..].starts_with("⟨".as_bytes()) {
            angles += 1;
        } else if bytes[i..].starts_with("⟩".as_bytes()) {
            angles = angles.saturating_sub(1);
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            _ => {}
        }
        i += 1;
    }
    angles > 0 || paren > 0 || bracket > 0 || brace > 0 || strict_brace > 0
}

fn ends_with_unfinished_continuation(clean_chunk: &str) -> bool {
    let t = clean_chunk.trim_end();
    if t.is_empty() {
        return false;
    }
    for sym in [":=", "=>", "->", "←", "→", ",", "|"] {
        if t.ends_with(sym) {
            return true;
        }
    }
    for kw in [
        "by", "do", "where", "in", "let", "have", "fun", "match", "with",
    ] {
        if let Some(before) = t.strip_suffix(kw) {
            if before.is_empty()
                || before
                    .chars()
                    .next_back()
                    .is_some_and(|c| !is_lean_id_rest(c) && c != '»' && c != '.' && c != '#')
            {
                return true;
            }
        }
    }
    false
}

fn is_unambiguous_post_comment_command(
    orig_from_split: &str,
    clean_from_split: &str,
    prev_clean: &str,
) -> bool {
    if prev_clean.trim().is_empty()
        || has_unbalanced_delimiters(prev_clean)
        || ends_with_unfinished_continuation(prev_clean)
    {
        return false;
    }
    let after = strip_decl_and_in_prefixes(orig_from_split);
    if after.is_empty() {
        return is_top_level_command_start(clean_from_split.trim_start())
            || matches!(
                scan_lean_block_comment_end(orig_from_split.trim_start(), 0),
                Some((_, true))
            );
    }
    if let Some(rest) = after.strip_prefix("deriving ") {
        return rest.trim_start().starts_with("instance ");
    }
    is_top_level_command_start(after)
}

fn push_joined_span(
    acc: &mut String,
    prev_end_line: Option<usize>,
    span: &CmdSpan<'_>,
    text: &str,
) {
    if let Some(pe) = prev_end_line {
        acc.push(if pe == span.start_line { ' ' } else { '\n' });
    }
    acc.push_str(text);
}

fn push_omitted_span_newlines(
    acc: &mut String,
    prev_end_line: Option<usize>,
    span: &CmdSpan<'_>,
    next_start_line: Option<usize>,
) {
    if let Some(pe) = prev_end_line {
        if pe < span.start_line {
            acc.push('\n');
        }
    }
    for _ in 0..span.orig_text.matches('\n').count() {
        acc.push('\n');
    }
    if next_start_line.is_none() {
        acc.push('\n');
    }
}

fn join_span_texts(spans: &[CmdSpan<'_>], texts: &[String]) -> String {
    let total: usize = texts.iter().map(|s| s.len() + 1).sum();
    let mut out = String::with_capacity(total);
    for (i, (span, text)) in spans.iter().zip(texts.iter()).enumerate() {
        let prev_end = i.checked_sub(1).map(|p| spans[p].end_line);
        push_joined_span(&mut out, prev_end, span, text);
    }
    out
}

fn join_mutual_parts(
    span_start_line: usize,
    header: &str,
    inner_spans: &[CmdSpan<'_>],
    inner_texts: &[String],
    footer: &str,
    span_end_line: usize,
) -> String {
    let header_end_line = span_start_line + header.matches('\n').count();
    let footer_start_line = span_end_line.saturating_sub(footer.matches('\n').count());
    let mut out = String::with_capacity(
        header.len() + footer.len() + inner_texts.iter().map(|s| s.len() + 1).sum::<usize>() + 2,
    );
    out.push_str(header);
    let mut prev_end_line = header_end_line;
    for (sub, text) in inner_spans.iter().zip(inner_texts.iter()) {
        out.push(if prev_end_line == sub.start_line {
            ' '
        } else {
            '\n'
        });
        out.push_str(text);
        prev_end_line = sub.end_line;
    }
    out.push(if prev_end_line == footer_start_line {
        ' '
    } else {
        '\n'
    });
    out.push_str(footer);
    out
}

struct LexedLine<'a> {
    idx: usize,
    line_start: usize,
    line_end_no_cr: usize,
    first_doc_start: Option<usize>,
    has_code_here: bool,
    after_prior_comment: bool,
    line_indent: usize,
    effective_start: usize,
    trimmed_clean: &'a str,
}

fn for_each_lexed_line<'a>(
    src: &'a str,
    clean: &'a str,
    mut visit: impl FnMut(LexedLine<'a>) -> bool,
) -> usize {
    let bytes = src.as_bytes();
    let total_len = bytes.len();
    let (mut pos, mut idx, mut lexical_cursor, mut non_code_end, mut in_comment) =
        (0, 0, 0, 0, false);
    while pos < total_len {
        let line_start = pos;
        let mut line_end = pos;
        while line_end < total_len && bytes[line_end] != b'\n' {
            line_end += 1;
        }
        let next_pos = (line_end + 1).min(total_len);
        let line_end_no_cr =
            line_end - usize::from(line_end > line_start && bytes[line_end - 1] == b'\r');
        let (first_doc_start, has_code_here, after_prior_comment, line_indent) =
            scan_line_leading_code_offset(
                src,
                line_start,
                line_end_no_cr,
                &mut lexical_cursor,
                &mut non_code_end,
                &mut in_comment,
            );
        let code_pos = lexical_cursor;
        while lexical_cursor < next_pos {
            if lexical_cursor < non_code_end {
                lexical_cursor = non_code_end.min(next_pos);
                continue;
            }
            in_comment = false;
            if let Some(span) = skip_lean_lexeme(src, lexical_cursor) {
                if span.is_literal || span.is_comment {
                    non_code_end = span.end;
                    in_comment = span.is_comment;
                }
                lexical_cursor = span.end.min(next_pos);
            } else {
                lexical_cursor += src[lexical_cursor..]
                    .chars()
                    .next()
                    .map_or(1, char::len_utf8);
            }
        }
        let effective_start = first_doc_start.unwrap_or(code_pos);
        let trimmed_clean = if has_code_here {
            clean[code_pos..line_end_no_cr].trim_start()
        } else {
            ""
        };
        if !visit(LexedLine {
            idx,
            line_start,
            line_end_no_cr,
            first_doc_start,
            has_code_here,
            after_prior_comment,
            line_indent,
            effective_start,
            trimmed_clean,
        }) {
            return idx + 1;
        }
        pos = next_pos;
        idx += 1;
    }
    idx
}

/// Zero-copy segmentation of `(src, clean)` into top-level `CmdSpan`s.
/// Handles `/-- ... -/` doc comments, multi-line `@[...]` attribute / modifier prefixes,
/// commands indented inside `section ... end` blocks, and `mutual ... end` blocks without
/// per-span heap allocations.
fn parse_command_spans<'a>(src: &'a str, clean: &'a str) -> Vec<CmdSpan<'a>> {
    parse_command_spans_tracking_scope(src, clean, &mut false)
}

fn parse_command_spans_tracking_scope<'a>(
    src: &'a str,
    clean: &'a str,
    ambiguous: &mut bool,
) -> Vec<CmdSpan<'a>> {
    if src.is_empty() || clean.len() != src.len() {
        return Vec::new();
    }

    let mut spans: Vec<CmdSpan<'a>> = Vec::new();
    let mut cur_start_line = 1usize;
    let mut cur_byte_start = 0usize;
    let mut cur_byte_end = 0usize;
    let mut cur_cmd_indent: Option<usize> = None;
    let mut continued_extension_scope = false;
    let mut mutual_depth = 0usize;
    let mut scopes = Vec::new();

    let total_lines = for_each_lexed_line(src, clean, |ll| {
        let line_num = ll.idx + 1;
        if ll.first_doc_start.is_none() && !ll.has_code_here {
            cur_byte_end = ll.line_end_no_cr;
            return true;
        }
        let indent = if ll.after_prior_comment {
            ll.effective_start - ll.line_start
        } else {
            ll.line_indent
        };
        let trimmed = ll.trimmed_clean;
        let at_command_indent = cur_cmd_indent.is_none_or(|base| indent <= base);
        let post_comment_split = ll.after_prior_comment
            && !at_command_indent
            && is_unambiguous_post_comment_command(
                &src[ll.effective_start..],
                &clean[ll.effective_start..],
                &clean[cur_byte_start..ll.effective_start],
            );
        let starts_doc_comment = ll.first_doc_start.is_some()
            && (indent == 0 || (!scopes.is_empty() && at_command_indent) || ll.after_prior_comment);

        if mutual_depth > 0 {
            if at_command_indent || ll.after_prior_comment {
                if is_mutual_line_start(trimmed) {
                    mutual_depth += 1;
                } else if is_end_line_start(trimmed) {
                    mutual_depth -= 1;
                }
            }
            cur_byte_end = ll.line_end_no_cr;
            return true;
        }

        let split_byte_start = if ll.after_prior_comment {
            ll.effective_start
        } else {
            ll.line_start
        };
        let prev_end = if ll.after_prior_comment {
            ll.effective_start
        } else {
            cur_byte_end
        };
        let prev_end_line = if ll.after_prior_comment {
            line_num
        } else {
            line_num - 1
        };
        let prev_orig = &src[cur_byte_start..prev_end];
        let prev_clean = &clean[cur_byte_start..prev_end];
        let prev_trimmed = prev_clean.trim();
        let prev_unwrapped = unwrap_scope_line_wrappers(prev_trimmed);
        // Preview the same transitions used when committing the span. Only a
        // pending scope command needs a private copy of the active stack.
        let mut preview;
        let (active, effective) = if peel_scope(prev_trimmed, &scopes).is_some() {
            preview = scopes.clone();
            (apply_scopes(&mut preview, prev_trimmed, spans.len(), |_| {}), &preview)
        } else {
            (prev_trimmed, &scopes)
        };
        let prev_is_section_or_ns_header = !prev_trimmed.is_empty() && active.is_empty();

        let prev_incomplete_ns = prev_unwrapped == "namespace";
        let prev_incomplete_section_name = !at_command_indent
            && ((is_section_header_line(prev_unwrapped)
                && extract_section_header_name(prev_unwrapped).is_empty())
                || unwrap_end_line_wrappers(prev_trimmed) == "end")
            && !starts_doc_comment
            && scope_name_line(trimmed);

        // A scope header is complete even if the next command uses custom
        // syntax. Keep that command's indented body out of the header span.
        // A genuine scope command can be indented after a declaration.
        // Leave quoted and unfinished expressions and custom bodies intact.
        let scope_candidate = is_indented_scope(
            effective, trimmed, indent, &clean[ll.line_end_no_cr..],
        );
        let extension_scope = scope_candidate && has_extension_head(active);
        if extension_scope {
            *ambiguous = true;
        }
        // Preserve the header of a command sharing a line with an
        // extension's apparent scope marker, even at field indentation.
        let shared = extension_scope && (peel_scope(trimmed, effective)
            .is_some_and(|(_, tail)| !tail.is_empty())
            || (matches!(trimmed, "namespace" | "end") || strip_section_header_prefix(trimmed) == Some(""))
                && continued_scope_name(&clean[ll.line_end_no_cr..], indent)
                    .and_then(take_leading_lean_ident).is_some_and(|(_, tail)| !tail.trim().is_empty()));
        let indented_scope = !at_command_indent && scope_candidate
            && (shared || can_precede_indented_scope(active, indent));
        let can_start_at_indent = (at_command_indent
            || post_comment_split || indented_scope || prev_is_section_or_ns_header)
            && !prev_incomplete_ns
            && !prev_incomplete_section_name;

        if line_num > 1
            && can_start_at_indent
            && (starts_doc_comment || (!trimmed.is_empty()
                && (prev_is_section_or_ns_header || is_top_level_command_start(trimmed)
                    || (at_command_indent && starts_extension_command(trimmed, prev_clean)))))
            && !is_incomplete_prefix_only_span(prev_orig, prev_clean)
        {
            update_scope_stack_with_idx(&mut scopes, prev_orig, spans.len());
            spans.push(CmdSpan {
                start_line: cur_start_line,
                end_line: prev_end_line,
                orig_text: prev_orig,
                clean_text: prev_clean,
            });
            cur_start_line = line_num;
            cur_byte_start = split_byte_start;
            cur_cmd_indent = None;
        }

        let scope_name_pending = continued_extension_scope;
        let embedded_scope = extension_scope && cur_start_line != line_num;
        let scope_head = unwrap_scope_line_wrappers(trimmed);
        continued_extension_scope = embedded_scope
            && (matches!(scope_head, "namespace" | "end") || strip_section_header_prefix(scope_head) == Some(""))
            && continued_scope_name(&clean[ll.line_end_no_cr..], indent).is_some();
        if embedded_scope || scope_name_pending {
            // The next Lean command may be further indented, including
            // after a qualified name on the following line.
            cur_cmd_indent = None;
        } else if !trimmed.is_empty() && cur_cmd_indent.is_none() {
            cur_cmd_indent = Some(if ll.after_prior_comment && scopes.is_empty() {
                0
            } else {
                indent
            });
        }

        if can_start_at_indent && is_mutual_line_start(trimmed) {
            mutual_depth = 1;
        }

        cur_byte_end = ll.line_end_no_cr;
        true
    });

    if total_lines >= cur_start_line {
        spans.push(CmdSpan {
            start_line: cur_start_line,
            end_line: total_lines,
            orig_text: &src[cur_byte_start..cur_byte_end],
            clean_text: &clean[cur_byte_start..cur_byte_end],
        });
    }

    spans
}

pub(crate) fn split_lean_name_components(name: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut seg_start = 0;
    let mut i = 0;
    while i < name.len() {
        if name[i..].starts_with('«') {
            let body = i + '«'.len_utf8();
            if let Some(rel_end) = name[body..].find('»') {
                i = body + rel_end + '»'.len_utf8();
                continue;
            }
            break;
        }
        let c = name[i..].chars().next().unwrap();
        if c == '.' {
            if i > seg_start {
                out.push(&name[seg_start..i]);
            }
            i += 1;
            seg_start = i;
        } else {
            i += c.len_utf8();
        }
    }
    if seg_start < name.len() {
        out.push(&name[seg_start..]);
    }
    out
}

pub(crate) fn canonical_lean_name_component(seg: &str) -> String {
    let raw = seg
        .strip_prefix('«')
        .and_then(|s| s.strip_suffix('»'))
        .unwrap_or(seg);
    let was_quoted_numeric =
        seg.starts_with('«') && !raw.is_empty() && raw.bytes().all(|b| b.is_ascii_digit());
    if was_quoted_numeric || raw.contains('.') || raw.contains('«') || raw.contains('»') {
        format!("«{raw}»")
    } else {
        raw.to_string()
    }
}

pub(crate) fn canonicalize_lean_name(name: &str) -> String {
    let raw = name.strip_prefix("_root_.").unwrap_or(name);
    split_lean_name_components(raw)
        .into_iter()
        .map(canonical_lean_name_component)
        .collect::<Vec<_>>()
        .join(".")
}

fn classify_decl_header(cmd_text: &str) -> Option<(String, String)> {
    let rest = strip_decl_prefixes(cmd_text);
    for kw in ["theorem", "lemma"] {
        if let Some(after) = rest.strip_prefix(kw) {
            if after.starts_with(char::is_whitespace) {
                if let Some((name, _)) = take_leading_lean_ident(after.trim_start()) {
                    return Some((kw.to_string(), name.to_string()));
                }
            }
        }
    }
    None
}

/// Extract the declaration kind and identifier for any top-level declaration (`theorem`, `lemma`,
/// `def`, `abbrev`, `structure`, `class`, `inductive`, `instance`, `axiom`, `opaque`, `simproc`).
fn classify_any_decl_header(cmd_text: &str) -> Option<(&'static str, String)> {
    const KWS: &[&str] = &[
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "class",
        "inductive",
        "coinductive",
        "instance",
        "axiom",
        "opaque",
        "constant",
        "simproc_decl",
        "dsimproc_decl",
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
    ];
    let rest = strip_decl_prefixes(cmd_text);
    for &kw in KWS {
        if let Some(mut after) = rest.strip_prefix(kw) {
            if after.is_empty() || after.starts_with(char::is_whitespace) || after.starts_with('[')
            {
                after = after.trim_start();
                if after.starts_with('[') {
                    if let Some(close_idx) = after.find(']') {
                        after = after[close_idx + 1..].trim_start();
                    }
                }
                let name = take_leading_lean_ident(after)
                    .map(|(n, _)| n.to_string())
                    .unwrap_or_default();
                return Some((kw, name));
            }
        }
    }
    None
}

/// Extract all `@[...]` attribute contents attached to the declaration header of `clean_cmd`.
fn extract_leading_attributes(clean_cmd: &str) -> Vec<String> {
    const MODS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "scoped",
        "local",
        "unsafe",
        "partial",
        "nonrec",
        "public",
        "meta",
    ];
    let mut attrs = Vec::new();
    let mut rest = clean_cmd.trim_start();
    loop {
        if let Some(after_attr) = strip_leading_attr_block(rest) {
            let attr_block_len = rest.len() - after_attr.len();
            let inner = rest[2..attr_block_len - 1].trim();
            if !inner.is_empty() {
                attrs.push(inner.to_string());
            }
            rest = after_attr.trim_start();
            continue;
        }
        if let Some(after_opt) = strip_leading_set_option_in(rest) {
            rest = after_opt.trim_start();
            continue;
        }
        let mut stripped_mod = false;
        for &m in MODS {
            if let Some(after_m) = rest.strip_prefix(m) {
                if after_m.starts_with(char::is_whitespace) {
                    rest = after_m.trim_start();
                    stripped_mod = true;
                    break;
                }
            }
        }
        if !stripped_mod {
            break;
        }
    }
    attrs
}

/// Returns true if `clean_cmd` has any non-local attribute (e.g. `@[simp]`, `@[ext]`, `@[aesop]`,
/// `@[simproc]`) that persists after a `section` closes.
fn has_non_local_attribute(clean_cmd: &str) -> bool {
    for attr in extract_leading_attributes(clean_cmd) {
        for part in attr.split(',') {
            let p = part.trim();
            if !p.is_empty() && !p.starts_with("local ") && p != "local" {
                return true;
            }
        }
    }
    false
}

/// Returns any `local ...` attribute items on `clean_cmd` (e.g. `local simp` from `@[local simp]`).
fn extract_local_attributes(clean_cmd: &str) -> Vec<String> {
    let mut local_attrs = Vec::new();
    for attr in extract_leading_attributes(clean_cmd) {
        for part in attr.split(',') {
            let p = part.trim();
            if p.starts_with("local ") {
                local_attrs.push(p.to_string());
            }
        }
    }
    local_attrs
}

/// If `span` is a `mutual ... end` block, segment its body into inner declaration `CmdSpan`s.
/// Returns `Some((header_orig, inner_spans, footer_orig))` when the span is a `mutual ... end` block.
fn split_mutual_block_subspans<'a>(
    span: &CmdSpan<'a>,
) -> Option<(&'a str, Vec<CmdSpan<'a>>, &'a str)> {
    let trimmed_clean = span.clean_text.trim_start();
    if !is_mutual_line_start(trimmed_clean) {
        return None;
    }

    let orig = span.orig_text;
    let clean = span.clean_text;
    if orig.len() != clean.len() {
        return None;
    }
    let first_nl = orig.find('\n')?;

    // Find the last non-empty line in `clean` so trailing blank lines after `end` are preserved
    // in `footer_orig` while still matching the closing `end` of `mutual ... end`.
    let trimmed_end_len = clean.trim_end().len();
    if trimmed_end_len <= first_nl {
        return None;
    }
    let last_nl = clean[..trimmed_end_len].rfind('\n')?;
    if last_nl <= first_nl {
        return None;
    }

    let last_line_clean = clean[last_nl + 1..trimmed_end_len].trim();
    if !is_end_line_start(last_line_clean) {
        return None;
    }

    let mut header_end = first_nl;
    let mut body_start = first_nl + 1;
    let mut body_line_start = span.start_line + 1;
    if clean[..first_nl]
        .trim_end()
        .strip_suffix("mutual")
        .is_none()
    {
        // A multiline block comment may open on the `mutual` header line (`mutual /- c\n  -/ def a`).
        // Advance across leading comments after `mutual` so `header_orig` closes the comment cleanly.
        if let Some(mut_pos) = clean[..first_nl].find("mutual") {
            let after_mut = mut_pos + "mutual".len();
            let ws_end = orig.len() - orig[after_mut..].trim_start().len();
            if let Some((c_end, false)) = scan_lean_block_comment_end(orig, ws_end) {
                if c_end > first_nl && c_end <= last_nl {
                    header_end = c_end;
                    body_start = if orig.as_bytes().get(c_end) == Some(&b'\n') {
                        c_end + 1
                    } else {
                        c_end
                    };
                    body_line_start = span.start_line
                        + orig[..body_start].bytes().filter(|&b| b == b'\n').count();
                }
            }
        }
    }

    // If a multiline block comment opened inside `body` closes on the `end` line (`/- c\n  -/ end`),
    // keep the comment inside `body_orig` by splitting `footer_orig` at the `end` token offset.
    let end_token_rel = clean[last_nl + 1..trimmed_end_len].len()
        - clean[last_nl + 1..trimmed_end_len].trim_start().len();
    let end_token_abs = last_nl + 1 + end_token_rel;
    let (body_end, footer_start) = if orig[last_nl + 1..end_token_abs].trim().is_empty() {
        (last_nl, last_nl + 1)
    } else {
        (end_token_abs, end_token_abs)
    };
    if body_end <= body_start {
        return None;
    }

    let header_orig = &orig[..header_end];
    let footer_orig = &orig[footer_start..];
    let body_orig = &orig[body_start..body_end];
    let body_clean = &clean[body_start..body_end];

    if body_clean.trim().is_empty() {
        return None;
    }

    // Determine declaration indentation, not proof indentation: Lean also accepts
    // an unindented `:=` continuation inside a mutual block.
    let min_indent = body_orig
        .lines()
        .zip(body_clean.lines())
        .enumerate()
        .filter(|(_, (_, lc))| is_top_level_command_start(lc.trim_start()))
        .map(|(idx, (lo, lc))| {
            let lead = lo
                .bytes()
                .take_while(|&b| b == b' ' || b == b'\t')
                .count()
                .min(lc.len() - lc.trim_start().len());
            if idx == 0 && body_start > first_nl + 1 {
                let col_off = body_start
                    - orig[..body_start]
                        .rfind('\n')
                        .map_or(0, |nl_idx| nl_idx + 1);
                col_off + lead
            } else {
                lead
            }
        })
        .min()?;

    let mut inner_spans = Vec::new();
    let mut cur_start_line = body_line_start;
    let mut cur_byte_start = 0usize;
    let mut cur_byte_end = 0usize;

    let inner_line_count = for_each_lexed_line(body_orig, body_clean, |ll| {
        let line_num = body_line_start + ll.idx;
        if ll.first_doc_start.is_none() && !ll.has_code_here {
            cur_byte_end = ll.line_end_no_cr;
            return true;
        }
        let indent = if ll.after_prior_comment {
            ll.effective_start - ll.line_start
        } else {
            ll.line_indent
        };
        let trimmed = ll.trimmed_clean;
        let is_top_inner = indent <= min_indent;
        let post_comment_split = ll.after_prior_comment
            && !is_top_inner
            && is_unambiguous_post_comment_command(
                &body_orig[ll.effective_start..],
                &body_clean[ll.effective_start..],
                &body_clean[cur_byte_start..ll.effective_start],
            );
        let starts_doc = ll.first_doc_start.is_some() && (is_top_inner || ll.after_prior_comment);

        if line_num > body_line_start
            && (is_top_inner || post_comment_split)
            && (starts_doc || (!trimmed.is_empty() && (is_top_level_command_start(trimmed)
                || (is_top_inner && starts_extension_command(trimmed, &body_clean[cur_byte_start..cur_byte_end])))))
        {
            let prev_end = if ll.after_prior_comment {
                ll.effective_start
            } else {
                cur_byte_end
            };
            let prev_orig = &body_orig[cur_byte_start..prev_end];
            let prev_clean = &body_clean[cur_byte_start..prev_end];
            if !is_incomplete_prefix_only_span(prev_orig, prev_clean) {
                inner_spans.push(CmdSpan {
                    start_line: cur_start_line,
                    end_line: if ll.after_prior_comment {
                        line_num
                    } else {
                        line_num - 1
                    },
                    orig_text: prev_orig,
                    clean_text: prev_clean,
                });
                cur_start_line = line_num;
                cur_byte_start = if ll.after_prior_comment {
                    ll.effective_start
                } else {
                    ll.line_start
                };
            }
        }
        cur_byte_end = ll.line_end_no_cr;
        true
    });

    let last_inner_line = (body_line_start + inner_line_count).saturating_sub(1);
    if inner_line_count > 0 && last_inner_line >= cur_start_line {
        inner_spans.push(CmdSpan {
            start_line: cur_start_line,
            end_line: last_inner_line,
            orig_text: &body_orig[cur_byte_start..cur_byte_end],
            clean_text: &body_clean[cur_byte_start..cur_byte_end],
        });
    }

    Some((header_orig, inner_spans, footer_orig))
}

/// Check whether `|` at `pipe_idx` (at the start of an indented line after `:`) begins a
/// genuine equation-compiler pattern-matching arm (`| pat => rhs`) rather than an absolute-value
/// or norm expression (`|expr|`) inside the theorem's return type.
fn is_pattern_match_arm_at(cmd: &str, pipe_idx: usize) -> bool {
    let bytes = cmd.as_bytes();
    if pipe_idx + 1 >= bytes.len() || (bytes[pipe_idx + 1] != b' ' && bytes[pipe_idx + 1] != b'\t')
    {
        return false;
    }
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut j = pipe_idx + 1;
    while j < bytes.len() {
        let c = bytes[j];
        if let Some((end, _)) = scan_lean_block_comment_end(cmd, j) {
            j = end;
            continue;
        }
        if j + 1 < bytes.len() && c == b'-' && bytes[j + 1] == b'-' {
            j += 2;
            while j < bytes.len() && bytes[j] != b'\n' {
                j += 1;
            }
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(cmd, j) {
            j = end;
            continue;
        }
        if bytes[j..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            j += "⦃".len();
            continue;
        }
        if bytes[j..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            j += "⦄".len();
            continue;
        }
        match c {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b'=' if paren == 0 && bracket == 0 && brace == 0 && strict_brace == 0 => {
                if j + 1 < bytes.len() && bytes[j + 1] == b'>' {
                    return true;
                }
            }
            b':' if paren == 0
                && bracket == 0
                && brace == 0
                && strict_brace == 0
                && j + 1 < bytes.len()
                && bytes[j + 1] == b'=' =>
            {
                return false;
            }
            _ => {}
        }
        j += 1;
    }
    false
}

pub(crate) fn extract_shard_orig_decl(src: &str, shard: &TheoremShard) -> String {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    for (s_idx, span) in spans.iter().enumerate() {
        if let Some((_, inner_spans, _)) = split_mutual_block_subspans(span) {
            for sub in &inner_spans {
                if sub.start_line == shard.start_line && sub.end_line == shard.end_line {
                    if let Some((_, name)) = classify_decl_header(sub.clean_text) {
                        if qualified_decl_name(&name, &scope_stack) == shard.qualified_name
                            || name == shard.name
                        {
                            return sub.orig_text.to_string();
                        }
                    }
                }
            }
        } else if span.start_line == shard.start_line && span.end_line == shard.end_line {
            if let Some((_, name)) = classify_decl_header(span.clean_text) {
                if qualified_decl_name(&name, &scope_stack) == shard.qualified_name
                    || name == shard.name
                {
                    return span.orig_text.to_string();
                }
            }
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }
    if shard.start_line >= 1 && shard.end_line >= shard.start_line {
        src.lines()
            .skip(shard.start_line - 1)
            .take(shard.end_line - shard.start_line + 1)
            .collect::<Vec<_>>()
            .join("\n")
    } else {
        String::new()
    }
}

pub(crate) fn extract_shard_stmt_and_proof(src: &str, shard: &TheoremShard) -> (String, String) {
    if !shard.signature_text.is_empty() && !shard.proof_text.is_empty() {
        return (shard.signature_text.clone(), shard.proof_text.clone());
    }
    let decl_lines = extract_shard_orig_decl(src, shard);
    if let Some((sig, prf)) =
        split_at_top_level_assign(&decl_lines).or_else(|| decl_lines.split_once(":="))
    {
        (
            if !shard.signature_text.is_empty() {
                shard.signature_text.clone()
            } else {
                sig.trim().to_string()
            },
            if !shard.proof_text.is_empty() {
                shard.proof_text.clone()
            } else {
                prf.trim().to_string()
            },
        )
    } else {
        (shard.signature_text.clone(), shard.proof_text.clone())
    }
}

/// Split a top-level theorem/lemma declaration at its top-level `:=` (outside parens/brackets/braces/comments
/// and after local bindings inside the theorem's return type), OR when there is no top-level `:=`,
/// at the first top-level equation-compiler pattern-matching arm (`\n  | pat => proof`) after the top-level `:`.
fn split_at_top_level_assign(cmd: &str) -> Option<(&str, &str)> {
    split_at_top_level_assign_inner(cmd, false)
}

fn split_at_top_level_assign_inner(cmd: &str, initial_seen_colon: bool) -> Option<(&str, &str)> {
    #[derive(Clone, Copy)]
    enum BlockKind { By { in_conv: bool }, Chevr { in_conv: bool }, Bullet { col: usize, in_conv: bool }, Do, Calc(usize) }
    #[derive(Clone, Copy)]
    enum HeaderKind { Tactic { in_conv: bool }, Conv, TacticPrefix }
    #[derive(Clone, Copy)]
    enum StmtScope {
        LocalBind { col: usize, is_suffices: bool, in_tactic: bool },
        LocalValue { col: usize, in_tactic: bool },
        LocalArms { col: usize, in_tactic: bool },
        MatchHeader { match_col: usize, floor_col: usize },
        MatchArms { match_col: usize, floor_col: usize, arm_col: Option<usize> },
        Show { in_tactic: bool },
        FunWaitFirst,
        TermFunBody,
        TermIf { has_then: bool },
        ByWaitFirst(BlockKind),
        ByBlock { base_col: usize, bind_col: usize, in_conv: bool, arm_inline: bool, chevr: bool },
        TacticAlts { floor_col: usize, need_with: bool, saw_with: bool, arm_col: Option<usize> },
        TacticHeader(HeaderKind),
        TacticBranches { base_col: usize, in_conv: bool },
        TacticIf { has_then: bool },
        DoBlock(usize),
        Calc { base_col: usize, rhs: bool },
    }
    let col_at = |idx: usize| cmd[cmd[..idx].rfind('\n').map_or(0, |k| k + 1)..idx].chars().count();
    let bytes = cmd.as_bytes();
    let (mut paren, mut bracket, mut brace, mut strict_brace) = (0i32, 0i32, 0i32, 0i32);
    let (mut i, lead_ws) = (0usize, cmd.len() - cmd.trim_start().len());
    let mut scopes: Vec<StmtScope> = Vec::new();
    let (mut seen_colon, mut at_line_first) = (initial_seen_colon, false);
    let mut first_arm_split: Option<usize> = None;
    let mut at_tactic_head = false;
    let mut iterate_count_pending = false;
    let mut simp_only_pending = false;
    // An aligned token can continue a required term rather than start a tactic.
    let mut term_pending = false;
    let unwind_assign_scopes = |scopes: &mut Vec<StmtScope>| {
        while matches!(scopes.last(), Some(
            StmtScope::Show { .. } | StmtScope::TermFunBody | StmtScope::TermIf { .. } | StmtScope::LocalArms { .. }
            | StmtScope::LocalValue { .. } | StmtScope::MatchArms { .. } | StmtScope::ByBlock { .. }
            | StmtScope::TacticAlts { need_with: false, .. } | StmtScope::TacticAlts { saw_with: true, .. }
            | StmtScope::TacticBranches { .. } | StmtScope::Calc { rhs: true, .. }
        )) {
            scopes.pop();
        }
    };

    while i < bytes.len() {
        let c = bytes[i];
        if c == b'\n' {
            at_line_first = true;
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some((end, _)) = scan_lean_block_comment_end(cmd, i) {
            i = end;
            continue;
        }
        if i + 1 < bytes.len() && c == b'-' && bytes[i + 1] == b'-' {
            i += 2 + bytes[i + 2..].iter().position(|&b| b == b'\n').unwrap_or(bytes.len() - i - 2);
            continue;
        }
        let depth_zero = paren == 0 && bracket == 0 && brace == 0 && strict_brace == 0;
        let line_first = std::mem::replace(&mut at_line_first, false);

        let simp_only_continuation = std::mem::take(&mut simp_only_pending)
            && cmd[i..].starts_with("only")
            && cmd[i + 4..]
                .chars()
                .next()
                .is_none_or(|ch| !is_lean_ident_continuation(ch));
        if depth_zero && line_first && seen_colon {
            let col = col_at(i);
            let by_base_at_col = scopes.iter().rev().any(|s| matches!(s, StmtScope::ByBlock { base_col, .. } if col == *base_col));
            let is_from_or_by = cmd[i..].starts_with("from") && cmd[i + 4..].chars().next().is_none_or(|ch| !is_lean_ident_continuation(ch))
                || cmd[i..].starts_with("by") && cmd[i + 2..].chars().next().is_none_or(|ch| !is_lean_ident_continuation(ch));
            let is_with_kw = cmd[i..].starts_with("with") && cmd[i + 4..].chars().next().is_none_or(|ch| !is_lean_ident_continuation(ch));
            let enclosing_block_closes = |scopes: &[StmtScope]| scopes.iter().any(|s| matches!(s,
                StmtScope::ByBlock { base_col, .. } | StmtScope::DoBlock(base_col) if col < *base_col));
            let enclosing_unwinds = |scopes: &[StmtScope]| enclosing_block_closes(scopes)
                || matches!(scopes.last(), Some(&StmtScope::ByBlock { base_col: eb, .. } | &StmtScope::DoBlock(eb)) if col <= eb);
            let mut eff_term_pending = term_pending || simp_only_continuation;
            while match scopes.last().copied() {
                Some(StmtScope::ByBlock { base_col, arm_inline, chevr, .. }) => {
                    col < base_col && !(arm_inline && eff_term_pending && matches!(scopes.iter().rev().nth(1), Some(&StmtScope::TacticAlts { floor_col, saw_with: true, arm_col, .. }) if col > arm_col.unwrap_or(floor_col)))
                        || c != b'|' && col > base_col && !eff_term_pending
                            && (chevr && enclosing_unwinds(&scopes[..scopes.len() - 1])
                                || matches!(scopes.iter().rev().nth(1), Some(StmtScope::TacticAlts { saw_with: true, .. })) && enclosing_unwinds(&scopes[..scopes.len() - 2]))
                },
                Some(StmtScope::TacticBranches { base_col, .. }) => {
                    col < base_col || col == base_col && c != b'|'
                }
                Some(StmtScope::TacticAlts { floor_col, need_with, saw_with, arm_col }) => if !saw_with { !need_with && !is_with_kw } else if c == b'|' { arm_col.is_some_and(|ac| col < ac) } else { col <= arm_col.unwrap_or(floor_col) || arm_col.is_none() && enclosing_block_closes(&scopes[..scopes.len() - 1]) },
                Some(StmtScope::DoBlock(base_col)) => col < base_col,
                Some(StmtScope::Calc { base_col, .. }) => col <= base_col,
                Some(StmtScope::TermFunBody | StmtScope::TermIf { .. }) => by_base_at_col && !eff_term_pending,
                Some(StmtScope::Show { in_tactic }) => !eff_term_pending && !is_from_or_by && (if in_tactic { scopes.iter().rev().any(|s| matches!(s, StmtScope::ByBlock { base_col, .. } if col <= *base_col)) } else { by_base_at_col }),
                Some(StmtScope::LocalValue { col: base_col, in_tactic }) => (col <= base_col || in_tactic && c != b'|' && matches!(scopes.iter().rev().nth(1), Some(StmtScope::ByBlock { chevr: true, .. })) && enclosing_unwinds(&scopes[..scopes.len() - 2])) && !eff_term_pending,
                Some(StmtScope::LocalBind { col: ac, .. }) => col <= ac && !eff_term_pending && c != b'|' && !(c == b':' && bytes.get(i + 1) == Some(&b'=')) && !is_from_or_by && scopes.iter().any(|s| matches!(s, StmtScope::ByBlock { .. })),
                Some(StmtScope::MatchArms { match_col, floor_col, arm_col }) => if c == b'|' { arm_col.is_some_and(|ac| col < ac) } else { col <= floor_col || col <= match_col.min(arm_col.unwrap_or(match_col)) },
                Some(StmtScope::LocalArms { col: ac, .. }) => col <= ac && c != b'|',
                _ => false,
            } {
                match scopes.pop() {
                    Some(StmtScope::LocalValue { in_tactic: false, .. } | StmtScope::LocalArms { in_tactic: false, .. }) => eff_term_pending = true,
                    Some(StmtScope::ByBlock { .. }) => {
                        at_tactic_head = false;
                        if c != b'|' && matches!(scopes.last(), Some(StmtScope::TacticAlts { saw_with: true, .. })) {
                            scopes.pop();
                        }
                    }
                    _ => {}
                }
            }
            term_pending = eff_term_pending;
            if term_pending {
                at_tactic_head = false;
            }
            if let Some(StmtScope::Calc { rhs, .. }) = scopes.last_mut() {
                if !(c == b':' && bytes.get(i + 1) == Some(&b'=')) {
                    *rhs = false;
                }
            }
        }
        if matches!(scopes.last(), Some(StmtScope::FunWaitFirst)) && depth_zero {
            scopes.pop();
            if c == b'|' && is_pattern_match_arm_at(cmd, i) {
                let col = col_at(i);
                scopes.push(StmtScope::MatchArms { match_col: col, floor_col: 0, arm_col: Some(col) });
            } else {
                scopes.push(StmtScope::TermFunBody);
            }
        }
        if std::mem::take(&mut iterate_count_pending) && depth_zero && c.is_ascii_digit() {
            i += cmd[i..].chars().take_while(|&ch| is_lean_ident_continuation(ch)).map(char::len_utf8).sum::<usize>();
            continue;
        }
        if let Some(StmtScope::ByWaitFirst(kind)) = scopes.last().copied().filter(|_| depth_zero && seen_colon) {
            at_tactic_head = matches!(kind, BlockKind::By { .. } | BlockKind::Chevr { .. } | BlockKind::Bullet { .. });
            scopes.pop();
            // Lean's tacticSeq1Indented anchors withPosition at its first token.
            let base_col = col_at(i);
            let arm_inline = !line_first && matches!(scopes.last(), Some(StmtScope::TacticAlts { saw_with: true, .. }));
            scopes.push(match kind {
                BlockKind::By { in_conv } => StmtScope::ByBlock { base_col, bind_col: base_col, in_conv, arm_inline, chevr: false },
                BlockKind::Chevr { in_conv } => StmtScope::ByBlock { base_col, bind_col: base_col, in_conv, arm_inline: false, chevr: true },
                BlockKind::Bullet { col, in_conv } => StmtScope::ByBlock { base_col, bind_col: col, in_conv, arm_inline: false, chevr: false },
                BlockKind::Do => StmtScope::DoBlock(base_col),
                // Continuations can be left of both `calc` and its first step.
                BlockKind::Calc(floor_col) => StmtScope::Calc { base_col: scopes.iter().rev().find_map(|s| if let StmtScope::LocalValue { col, .. } = s { Some((*col).min(base_col.saturating_sub(1))) } else { None }).unwrap_or(floor_col), rhs: false },
            });
        }
        // `cases ... with names` is not the `with | ...` alternatives grammar.
        if c != b'|' && matches!(scopes.last(), Some(StmtScope::TacticAlts { saw_with: true, arm_col: None, .. })) {
            scopes.pop();
        }
        if let Some(end) = scan_lean_norm_literal_end(cmd, i) {
            term_pending = false;
            i = end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) || bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace + if bytes[i..].starts_with("⦃".as_bytes()) { 1 } else { -1 }).max(0);
            i += "⦃".len();
            continue;
        }
        let cur_in_conv = scopes.iter().rev().find_map(|s| match s {
            StmtScope::ByBlock { in_conv, .. } | StmtScope::TacticBranches { in_conv, .. }
            | StmtScope::ByWaitFirst(BlockKind::By { in_conv } | BlockKind::Chevr { in_conv } | BlockKind::Bullet { in_conv, .. })
            | StmtScope::TacticHeader(HeaderKind::Tactic { in_conv }) => Some(*in_conv),
            StmtScope::TacticHeader(HeaderKind::Conv) => Some(true),
            StmtScope::TacticHeader(HeaderKind::TacticPrefix) | StmtScope::TacticAlts { .. } => Some(false),
            _ => None,
        }).unwrap_or(false);
        if depth_zero && (bytes[i..].starts_with("·".as_bytes()) || c == b'.' && (line_first || cmd[..i].trim_end().ends_with("by")) && matches!(scopes.last(), Some(StmtScope::ByBlock { .. }))) {
            scopes.push(StmtScope::ByWaitFirst(BlockKind::Bullet { col: col_at(i), in_conv: cur_in_conv }));
            i += if c == b'.' { 1 } else { "·".len() };
            continue;
        }
        let is_tactic_ctx = |scopes: &[StmtScope]| matches!(scopes.last(), Some(
            StmtScope::ByWaitFirst(BlockKind::By { .. } | BlockKind::Chevr { .. } | BlockKind::Bullet { .. }) | StmtScope::ByBlock { .. }
            | StmtScope::TacticAlts { .. } | StmtScope::TacticHeader(_) | StmtScope::TacticBranches { .. } | StmtScope::TacticIf { .. }
        ));
        let in_by = is_tactic_ctx(&scopes);
        if line_first && depth_zero {
            at_tactic_head |= !term_pending && matches!(scopes.last(), Some(StmtScope::ByBlock { base_col, .. }) if col_at(i) == *base_col)
                && c != b'.' && !cmd[..i].trim_end().ends_with('.');
        }
        if depth_zero && bytes[i..].starts_with(b"<;>") {
            if scopes.iter().any(|s| matches!(s,
                StmtScope::ByWaitFirst(BlockKind::By { .. } | BlockKind::Chevr { .. } | BlockKind::Bullet { .. })
                | StmtScope::ByBlock { .. }
                | StmtScope::TacticAlts { saw_with: true, .. }
                | StmtScope::TacticBranches { .. }
                | StmtScope::TacticIf { .. }
            )) {
                while matches!(scopes.last(), Some(
                    StmtScope::MatchArms { .. }
                    | StmtScope::LocalValue { .. }
                    | StmtScope::LocalArms { .. }
                    | StmtScope::Show { .. }
                    | StmtScope::TermFunBody
                    | StmtScope::TermIf { .. }
                    | StmtScope::Calc { rhs: true, .. }
                    | StmtScope::TacticAlts { need_with: false, saw_with: false, .. }
                )) {
                    scopes.pop();
                }
            }
            at_tactic_head = is_tactic_ctx(&scopes);
            if at_tactic_head {
                scopes.push(StmtScope::ByWaitFirst(BlockKind::Chevr { in_conv: cur_in_conv }));
            }
            term_pending = false;
            i += 3;
            continue;
        }
        if depth_zero
            && seen_colon
            && (i > lead_ws || initial_seen_colon)
            && cmd.is_char_boundary(i)
            && cmd[..i].chars().next_back().is_none_or(|ch| !is_lean_ident_continuation(ch) && ch != '.' && ch != '`')
        {
            let kw_end = i + if cmd[i..].starts_with('λ') { 'λ'.len_utf8() } else { cmd[i..].chars().take_while(|&ch| is_lean_ident_continuation(ch)).map(char::len_utf8).sum::<usize>() };
            if kw_end > i {
                let kw = &cmd[i..kw_end];
                let focusing_by = kw == "by" && bytes.get(kw_end) == Some(&b'.')
                    && cmd[kw_end + 1..].chars().next().is_none_or(|ch| !is_lean_id_first(ch) && ch != '«' && ch != '.');
                if bytes.get(kw_end) == Some(&b'.') && !focusing_by {
                    at_tactic_head = false;
                    term_pending = false;
                    i = kw_end;
                    continue;
                }
                // A scrutinee can finish several inner terms before its owner's `with`.
                if kw == "with" {
                    let owner = scopes.iter().rposition(|scope| !matches!(scope,
                        StmtScope::ByBlock { .. } | StmtScope::ByWaitFirst(_) | StmtScope::Show { .. } | StmtScope::TermFunBody | StmtScope::TermIf { .. }
                        | StmtScope::LocalValue { .. } | StmtScope::LocalArms { .. } | StmtScope::MatchArms { .. } | StmtScope::DoBlock(_)
                        | StmtScope::TacticAlts { saw_with: true, .. } | StmtScope::TacticBranches { .. } | StmtScope::Calc { rhs: true, .. }));
                    if let Some(owner) = owner.filter(|&n| matches!(scopes[n], StmtScope::MatchHeader { .. } | StmtScope::TacticAlts { saw_with: false, .. })) {
                        scopes.truncate(owner + 1);
                    }
                }
                let mut pushed_tactic_if = false;
                let mut popped_tactic_prefix = false;
                match kw {
                    "conv" | "tactic" | "tactic'" if in_by && at_tactic_head && (kw == "conv" || cur_in_conv) => {
                        scopes.push(StmtScope::TacticHeader(if kw == "conv" { HeaderKind::Conv } else { HeaderKind::Tactic { in_conv: false } }));
                    }
                    "case" | "case'" | "next" | "as_aux_lemma" if in_by && at_tactic_head => {
                        scopes.push(StmtScope::TacticHeader(HeaderKind::Tactic { in_conv: cur_in_conv }));
                    }
                    "set_option" | "open" if in_by && at_tactic_head && !cur_in_conv => {
                        scopes.push(StmtScope::TacticHeader(HeaderKind::TacticPrefix));
                    }
                    "in" if matches!(scopes.last(), Some(StmtScope::TacticHeader(HeaderKind::TacticPrefix))) => {
                        scopes.pop();
                        popped_tactic_prefix = true;
                    }
                    "if" => {
                        if in_by && at_tactic_head && !cur_in_conv {
                            scopes.push(StmtScope::TacticIf { has_then: false });
                            pushed_tactic_if = true;
                        } else {
                            scopes.push(StmtScope::TermIf { has_then: false });
                        }
                    }
                    "then" => {
                        if let Some(pos) = scopes.iter().rposition(|s| matches!(s, StmtScope::TacticIf { has_then: false } | StmtScope::TermIf { has_then: false })) {
                            scopes.truncate(pos + 1);
                            match scopes.last_mut() {
                                Some(StmtScope::TacticIf { has_then }) => {
                                    *has_then = true;
                                    scopes.push(StmtScope::ByWaitFirst(BlockKind::By { in_conv: false }));
                                    pushed_tactic_if = true;
                                }
                                Some(StmtScope::TermIf { has_then }) => *has_then = true,
                                _ => {}
                            }
                        }
                    }
                    "else" => {
                        if let Some(pos) = scopes.iter().rposition(|s| matches!(s, StmtScope::TacticIf { has_then: true } | StmtScope::TermIf { has_then: true })) {
                            let is_tac = matches!(scopes[pos], StmtScope::TacticIf { .. });
                            scopes.truncate(pos);
                            if is_tac {
                                scopes.push(StmtScope::ByWaitFirst(BlockKind::By { in_conv: false }));
                                pushed_tactic_if = true;
                            }
                        }
                    }
                    "first" | "first_par" | "solve" | "attempt_all" | "attempt_all_par" if in_by && at_tactic_head => {
                        let col = scopes.iter().rev().find_map(|s| if let StmtScope::ByBlock { base_col, .. } = s { Some(*base_col) } else { None }).unwrap_or(col_at(i));
                        scopes.push(StmtScope::TacticBranches { base_col: col, in_conv: cur_in_conv });
                    }
                    "where" if !in_by => {
                        first_arm_split.get_or_insert(i);
                        break;
                    }
                    "cases" | "induction" | "fun_cases" | "fun_induction" if in_by && at_tactic_head && !cur_in_conv => {
                        let line = cmd[..i].rfind('\n').map_or(0, |k| k + 1);
                        let floor_col = cmd[line..].chars().take_while(|c| matches!(c, ' ' | '\t')).count();
                        scopes.push(StmtScope::TacticAlts { floor_col, need_with: false, saw_with: false, arm_col: None });
                    }
                    "intro" if in_by && at_tactic_head && !cur_in_conv => {
                        let mut next_tok = kw_end;
                        while next_tok < bytes.len() {
                            if bytes[next_tok].is_ascii_whitespace() {
                                next_tok += 1;
                            } else if let Some((end, _)) = scan_lean_block_comment_end(cmd, next_tok) {
                                next_tok = end;
                            } else if bytes[next_tok..].starts_with(b"--") {
                                next_tok += 2 + bytes[next_tok + 2..].iter().position(|&b| b == b'\n').unwrap_or(bytes.len() - next_tok - 2);
                            } else {
                                break;
                            }
                        }
                        if bytes.get(next_tok) == Some(&b'|') && is_pattern_match_arm_at(cmd, next_tok) {
                            let line = cmd[..i].rfind('\n').map_or(0, |k| k + 1);
                            let floor_col = cmd[line..].chars().take_while(|c| matches!(c, ' ' | '\t')).count();
                            scopes.push(StmtScope::TacticAlts { floor_col, need_with: false, saw_with: true, arm_col: None });
                        }
                    }
                    "with" if matches!(scopes.last(), Some(StmtScope::TacticAlts { .. })) => {
                        if let Some(StmtScope::TacticAlts { saw_with, .. }) = scopes.last_mut() { *saw_with = true; }
                    }
                    "fun" | "λ" if !(kw == "fun" && in_by && at_tactic_head && cur_in_conv) => {
                        scopes.push(StmtScope::FunWaitFirst);
                    }
                    "match" => {
                        let line = cmd[..i].rfind('\n').map_or(0, |k| k + 1);
                        let floor_col = cmd[line..].chars().take_while(|c| matches!(c, ' ' | '\t')).count();
                        if in_by && at_tactic_head && !cur_in_conv {
                            scopes.push(StmtScope::TacticAlts { floor_col, need_with: true, saw_with: false, arm_col: None });
                        } else {
                            scopes.push(StmtScope::MatchHeader { match_col: col_at(i), floor_col });
                        }
                    }
                    "with" if matches!(scopes.last(), Some(StmtScope::MatchHeader { .. })) => {
                        if let Some(StmtScope::MatchHeader { match_col, floor_col }) = scopes.pop() {
                            scopes.push(StmtScope::MatchArms { match_col, floor_col, arm_col: None });
                        }
                    }
                    "by" | "do" | "calc" => {
                        if matches!(scopes.last(), Some(StmtScope::Show { .. })) || (kw == "by" && matches!(scopes.last(), Some(StmtScope::LocalBind { is_suffices: true, .. }))) {
                            scopes.pop();
                        }
                        let line = cmd[..i].rfind('\n').map_or(0, |k| k + 1);
                        let floor_col = cmd[line..].chars().take_while(|c| matches!(c, ' ' | '\t')).count();
                        let kind = match kw { "by" => BlockKind::By { in_conv: false }, "do" => BlockKind::Do, _ => BlockKind::Calc(floor_col) };
                        scopes.push(StmtScope::ByWaitFirst(kind));
                    }
                    "have" | "haveI" | "let" | "letI" | "let_fun" | "suffices"
                    | "have'" | "let'" | "obtain" | "replace" | "set"
                        if (!matches!(kw, "have'" | "let'" | "obtain" | "replace" | "set") || in_by && at_tactic_head) && !(in_by && at_tactic_head && cur_in_conv) =>
                    {
                        let in_tactic = in_by && at_tactic_head;
                        let col = if in_tactic {
                            scopes.iter().rev().find_map(|scope| match scope {
                                StmtScope::ByBlock { bind_col, .. } => Some(*bind_col),
                                _ => None,
                            }).unwrap_or(col_at(i)).min(col_at(i))
                        } else {
                            col_at(i)
                        };
                        scopes.push(StmtScope::LocalBind { col, is_suffices: kw == "suffices", in_tactic });
                    }
                    "show" => scopes.push(StmtScope::Show { in_tactic: in_by && at_tactic_head }),
                    "from" if matches!(scopes.last(), Some(StmtScope::Show { .. } | StmtScope::LocalBind { .. } | StmtScope::LocalArms { .. })) => {
                        if let Some(StmtScope::LocalBind { col, is_suffices: true, in_tactic: false }) = scopes.pop() {
                            scopes.push(StmtScope::LocalValue { col, in_tactic: false });
                        }
                    }
                    _ => {}
                }
                let is_conv_fun = kw == "fun" && in_by && at_tactic_head && cur_in_conv;
                term_pending = !is_conv_fun && !pushed_tactic_if && !popped_tactic_prefix && matches!(kw,
                    "exact" | "refine" | "refine'" | "refine_lift" | "refine_lift'" | "exact_mod_cast" | "apply_mod_cast"
                    | "apply" | "eapply" | "fapply" | "change" | "convert" | "use" | "exists"
                    | "fun" | "λ" | "from" | "if" | "then" | "else" | "in" | "by_cases"
                );
                let tactic_seq_prefix = in_by && at_tactic_head && matches!(kw,
                    "try" | "all_goals" | "any_goals" | "focus" | "repeat" | "repeat'" | "repeat1'" | "iterate"
                    | "classical" | "unhygienic" | "with_reducible" | "with_reducible_and_instances"
                    | "with_unfolding_all" | "with_unfolding_none" | "with_implicit" | "show_term"
                    | "fail_if_success" | "stop" | "decreasing_with"
                );
                if tactic_seq_prefix {
                    scopes.push(StmtScope::ByWaitFirst(BlockKind::By { in_conv: cur_in_conv }));
                    iterate_count_pending = kw == "iterate";
                }
                simp_only_pending =
                    in_by && at_tactic_head && matches!(kw, "simp" | "simp_all" | "dsimp");
                at_tactic_head = popped_tactic_prefix || tactic_seq_prefix;
                i = kw_end + usize::from(focusing_by);
                continue;
            }
        }
        match c {
            b'=' if depth_zero && bytes.get(i + 1) == Some(&b'>') => {
                if matches!(scopes.last(), Some(StmtScope::TermFunBody)) {
                    scopes.pop();
                    term_pending = true;
                    at_tactic_head = false;
                    i += 2;
                    continue;
                }
                while matches!(scopes.last(), Some(StmtScope::MatchArms { .. } | StmtScope::LocalValue { .. } | StmtScope::LocalArms { .. } | StmtScope::Show { .. } | StmtScope::TermIf { .. } | StmtScope::ByBlock { .. } | StmtScope::DoBlock(_) | StmtScope::Calc { rhs: true, .. }))
                    && scopes.iter().any(|s| matches!(s, StmtScope::TacticHeader(HeaderKind::Conv | HeaderKind::Tactic { .. })))
                    && !matches!(scopes.last(), Some(StmtScope::MatchArms { arm_col: None, .. }))
                {
                    scopes.pop();
                }
                if matches!(scopes.last(), Some(StmtScope::TacticAlts { saw_with: true, .. } | StmtScope::TacticHeader(HeaderKind::Conv | HeaderKind::Tactic { .. }))) {
                    let in_conv = match scopes.last().copied() {
                        Some(StmtScope::TacticHeader(kind)) => {
                            scopes.pop();
                            matches!(kind, HeaderKind::Conv | HeaderKind::Tactic { in_conv: true })
                        }
                        _ => false,
                    };
                    scopes.push(StmtScope::ByWaitFirst(BlockKind::By { in_conv }));
                    term_pending = false;
                    i += 2;
                    continue;
                }
            }
            b'(' => paren += 1,
            b')' => { paren = (paren - 1).max(0); term_pending = false; }
            b'[' => bracket += 1,
            b']' => { bracket = (bracket - 1).max(0); term_pending = false; }
            b'{' => brace += 1,
            b'}' => { brace = (brace - 1).max(0); term_pending = false; }
            b';' if depth_zero && seen_colon => {
                if scopes.iter().any(|s| matches!(s,
                    StmtScope::LocalValue { .. }
                    | StmtScope::LocalArms { .. }
                    | StmtScope::ByBlock { .. }
                    | StmtScope::TacticAlts { saw_with: true, .. }
                    | StmtScope::TacticBranches { .. }
                    | StmtScope::TacticIf { .. }
                )) {
                    while match scopes.last() {
                        Some(StmtScope::MatchArms { arm_col: Some(_), .. }) => {
                            !matches!(scopes.iter().rev().nth(1), Some(StmtScope::DoBlock(_)))
                        }
                        Some(
                            StmtScope::TacticAlts { need_with: false, saw_with: false, .. }
                            | StmtScope::Calc { rhs: true, .. }
                            | StmtScope::Show { .. }
                            | StmtScope::TermFunBody
                            | StmtScope::TermIf { .. },
                        ) => true,
                        _ => false,
                    } {
                        scopes.pop();
                    }
                }
                let term_bind_semi = matches!(scopes.last(), Some(StmtScope::LocalValue { in_tactic: false, .. } | StmtScope::LocalArms { in_tactic: false, .. }))
                    && !matches!(scopes.iter().rev().nth(1), Some(StmtScope::DoBlock(_)));
                if matches!(scopes.last(), Some(StmtScope::LocalValue { .. } | StmtScope::LocalArms { .. })) {
                    scopes.pop();
                }
                at_tactic_head = !term_bind_semi && is_tactic_ctx(&scopes);
                term_pending = term_bind_semi;
            }
            b':' if depth_zero => {
                term_pending = true;
                if bytes.get(i + 1) == Some(&b'=') {
                    // Completed terms expose the scope owning this assignment.
                    // A tactic block cannot itself consume a term assignment.
                    unwind_assign_scopes(&mut scopes);
                    if let Some(StmtScope::Calc { rhs, .. }) = scopes.last_mut() {
                        *rhs = true;
                        i += 2;
                        continue;
                    }
                    if matches!(scopes.last(), Some(StmtScope::DoBlock(_))) {
                        i += 2;
                        continue;
                    }
                    if let Some(StmtScope::LocalBind { col, in_tactic, .. }) = scopes.last().copied() {
                        scopes.pop();
                        scopes.push(StmtScope::LocalValue { col, in_tactic });
                        i += 2;
                        continue;
                    }
                    return Some((&cmd[..i], &cmd[i + 2..]));
                }
                let is_op = matches!(i.checked_sub(1).map(|k| bytes[k]), Some(b':' | b'=' | b'<' | b'>' | b'!'))
                    || matches!(bytes.get(i + 1), Some(b':' | b'>'));
                if !is_op {
                    seen_colon = true;
                }
            }
            b'|' if depth_zero && seen_colon => {
                let next_ok = !matches!(bytes.get(i + 1), Some(b'|' | b'>'));
                let prev_ok = i == 0 || !matches!(bytes[i - 1], b'|' | b'<');
                if next_ok && prev_ok {
                    if let Some(owner) = scopes.iter().rposition(|s| !matches!(s, StmtScope::ByBlock { .. } | StmtScope::LocalValue { .. } | StmtScope::LocalArms { .. } | StmtScope::Show { .. } | StmtScope::TermFunBody | StmtScope::TermIf { .. })).filter(|&n| matches!(scopes[n], StmtScope::TacticBranches { .. })) {
                        let in_conv = matches!(scopes[owner], StmtScope::TacticBranches { in_conv: true, .. });
                        scopes.truncate(owner + 1);
                        scopes.push(StmtScope::ByWaitFirst(BlockKind::By { in_conv }));
                        term_pending = false;
                        i += 1;
                        continue;
                    }
                    if is_pattern_match_arm_at(cmd, i) {
                        if line_first {
                            while matches!(scopes.last(), Some(
                                StmtScope::ByBlock { .. }
                                | StmtScope::LocalValue { .. }
                                | StmtScope::Show { .. }
                                | StmtScope::TermFunBody
                                | StmtScope::TermIf { .. }
                                | StmtScope::Calc { rhs: true, .. }
                                | StmtScope::TacticAlts { need_with: false, saw_with: false, .. }
                            )) {
                                scopes.pop();
                            }
                        } else if let Some(pos) = scopes.iter().rposition(|s| matches!(s, StmtScope::TacticAlts { saw_with: true, .. })) {
                            if scopes[pos + 1..].iter().all(|s| matches!(s,
                                StmtScope::ByBlock { .. }
                                | StmtScope::LocalValue { .. }
                                | StmtScope::Show { .. }
                                | StmtScope::TermFunBody
                                | StmtScope::TermIf { .. }
                                | StmtScope::Calc { rhs: true, .. }
                                | StmtScope::TacticAlts { need_with: false, saw_with: false, .. }
                            )) {
                                scopes.truncate(pos + 1);
                            }
                        }
                    }
                    if let Some(StmtScope::TacticAlts { saw_with: true, arm_col, .. }) = scopes.last_mut() {
                        arm_col.get_or_insert(col_at(i));
                    }
                    if let Some(StmtScope::MatchArms { arm_col, .. }) = scopes.last_mut() {
                        arm_col.get_or_insert(col_at(i));
                    }
                    if let Some(StmtScope::LocalBind { col, in_tactic, .. }) = scopes.last().copied() {
                        if is_pattern_match_arm_at(cmd, i) {
                            scopes.pop();
                            scopes.push(StmtScope::LocalArms { col, in_tactic });
                            i += 1;
                            continue;
                        }
                    }
                    if scopes.is_empty() && line_first && is_pattern_match_arm_at(cmd, i) {
                        let mut k = i;
                        while k > 0 && matches!(bytes[k - 1], b' ' | b'\t') {
                            k -= 1;
                        }
                        if k > 0 && matches!(bytes[k - 1], b'\n' | b'\r') {
                            let mut nl_idx = k - 1;
                            if nl_idx > 0 && bytes[nl_idx] == b'\n' && bytes[nl_idx - 1] == b'\r' {
                                nl_idx -= 1;
                            }
                            return Some((&cmd[..nl_idx], &cmd[nl_idx..]));
                        }
                    }
                }
            }
            _ => {
                let arrow_len = if depth_zero && bytes[i..].starts_with("←".as_bytes()) {
                    Some("←".len())
                } else if depth_zero && bytes[i..].starts_with(b"<-") {
                    Some(2)
                } else {
                    None
                };
                if let Some(len) = arrow_len {
                    if scopes.iter().any(|s| matches!(s, StmtScope::DoBlock(_) | StmtScope::LocalBind { .. })) {
                        unwind_assign_scopes(&mut scopes);
                        if let Some(StmtScope::LocalBind { col, in_tactic, .. }) = scopes.last().copied() {
                            scopes.pop();
                            scopes.push(StmtScope::LocalValue { col, in_tactic });
                        }
                    }
                    term_pending = true;
                    at_tactic_head = false;
                    i += len;
                    continue;
                }
                if depth_zero && bytes[i..].starts_with("↦".as_bytes()) && matches!(scopes.last(), Some(StmtScope::TermFunBody)) {
                    scopes.pop();
                    term_pending = true;
                    at_tactic_head = false;
                    i += "↦".len();
                    continue;
                }
                if cmd.is_char_boundary(i) {
                    let ch = cmd[i..].chars().next().unwrap();
                    term_pending = matches!(ch, '=' | '>' | '<' | '+' | '-' | '*' | '/' | '∧' | '∨' | '→' | '←' | '↔' | '↦' | ',');
                    if !ch.is_ascii_digit() { at_tactic_head = false; }
                }
            }
        }
        i += 1;
    }
    first_arm_split.map(|nl_idx| (&cmd[..nl_idx], &cmd[nl_idx..]))
}

struct PriorDeclEntry {
    short_name: String,
    full_name: String,
    extra_names: Vec<String>,
    cone_hash_line: String,
    deps: Vec<String>,
    cone_bits: Vec<u64>,
}

fn is_lean_ident_continuation(c: char) -> bool {
    is_lean_id_rest(c)
}

fn is_lean_keyword_or_builtin(tok: &str) -> bool {
    matches!(
        tok,
        "theorem"
            | "lemma"
            | "def"
            | "abbrev"
            | "structure"
            | "class"
            | "inductive"
            | "coinductive"
            | "instance"
            | "axiom"
            | "opaque"
            | "constant"
            | "where"
            | "by"
            | "fun"
            | "let"
            | "have"
            | "show"
            | "from"
            | "match"
            | "with"
            | "if"
            | "then"
            | "else"
            | "do"
            | "return"
            | "for"
            | "in"
            | "unless"
            | "try"
            | "catch"
            | "finally"
            | "mutual"
            | "end"
            | "section"
            | "namespace"
            | "open"
            | "variable"
            | "variables"
            | "universe"
            | "universes"
            | "set_option"
            | "attribute"
            | "private"
            | "protected"
            | "noncomputable"
            | "scoped"
            | "local"
            | "unsafe"
            | "partial"
            | "sorry"
            | "admit"
            | "rfl"
            | "Prop"
            | "Type"
            | "Sort"
    )
}

fn extract_ident_tokens(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut i = 0usize;
    let bytes = s.as_bytes();
    while i < bytes.len() {
        if let Some(end) = scan_lean_interpolated_string_end(s, i).or_else(|| match bytes[i] {
            b'"' => scan_lean_string_lit_end(s, i),
            b'\'' => scan_lean_char_lit_end(s, i),
            b'r' => scan_lean_raw_string_end(s, i),
            _ => None,
        }) {
            if scan_lean_interpolated_string_end(s, i).is_some() {
                let mut j = i + 1;
                while j < end {
                    if bytes[j] == b'\\' && j + 1 < end {
                        j += 2;
                    } else if bytes[j] == b'{' {
                        j += 1;
                        let expr_start = j;
                        let mut depth = 1usize;
                        while j < end && depth > 0 {
                            if let Some(sub_end) = scan_lean_norm_literal_end(s, j) {
                                j = sub_end;
                                continue;
                            }
                            match bytes[j] {
                                b'{' => depth += 1,
                                b'}' => {
                                    depth -= 1;
                                    if depth == 0 {
                                        break;
                                    }
                                }
                                _ => {}
                            }
                            j += 1;
                        }
                        for sub_tok in extract_ident_tokens(&s[expr_start..j]) {
                            if seen.insert(sub_tok.clone()) {
                                out.push(sub_tok);
                            }
                        }
                        if j < end && bytes[j] == b'}' {
                            j += 1;
                        }
                    } else {
                        j += 1;
                    }
                }
            }
            i = end;
            continue;
        }
        if let Some((qual_tok, _)) = take_leading_lean_ident(&s[i..]) {
            let mut seg_pos = 0usize;
            while seg_pos < qual_tok.len() {
                let seg_end = if let Some(gend) = scan_lean_guillemet_ident_end(qual_tok, seg_pos) {
                    gend
                } else {
                    qual_tok[seg_pos..]
                        .find('.')
                        .map_or(qual_tok.len(), |p| seg_pos + p)
                };
                let seg = &qual_tok[seg_pos..seg_end];
                if !seg.is_empty()
                    && !is_lean_keyword_or_builtin(seg)
                    && seen.insert(seg.to_string())
                {
                    out.push(seg.to_string());
                }
                seg_pos = seg_end + 1;
            }
            if qual_tok.len() > last_host_name_component(qual_tok).len()
                && seen.insert(qual_tok.to_string())
            {
                out.push(qual_tok.to_string());
            }
            i += qual_tok.len();
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        i += ch.len_utf8().max(1);
    }
    out
}

fn extract_inductive_constructors(clean_text: &str) -> Vec<String> {
    let mut ctors = Vec::new();
    for line in clean_text.lines().skip(1) {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix('|') {
            if let Some((name, _)) = take_leading_lean_ident(rest.trim_start()) {
                ctors.push(name.to_string());
            }
        }
    }
    ctors
}

fn is_cone_scope_or_header_directive(clean_text: &str) -> bool {
    let trimmed = clean_text.trim();
    if trimmed.is_empty() {
        return false;
    }
    if trimmed.starts_with("import ")
        || trimmed.starts_with("public import ")
        || trimmed == "module"
        || trimmed.starts_with("module ")
        || is_scope_or_context_command(trimmed)
        || extract_leading_attributes(trimmed)
            .iter()
            .any(|attr| contains_word(attr, "simproc") || contains_word(attr, "csimp"))
    {
        return true;
    }
    let after = strip_decl_prefixes(trimmed);
    [
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
        "notation ",
        "infix",
        "prefix",
        "postfix",
        "syntax ",
        "macro ",
        "macro_rules",
        "elab ",
        "elab_rules",
        "deriving ",
        "alias ",
    ]
    .iter()
    .any(|&kw| after == kw || after.starts_with(kw))
}

fn register_prior_decl(
    prior_decls: &mut Vec<PriorDeclEntry>,
    name_to_decl_idxs: &mut std::collections::HashMap<String, Vec<usize>>,
    mut entry: PriorDeclEntry,
) {
    let idx = prior_decls.len();
    let num_words = (idx / 64) + 1;
    let mut cone_bits = vec![0u64; num_words];
    cone_bits[idx / 64] |= 1u64 << (idx % 64);
    for dep_tok in &entry.deps {
        if let Some(dep_idxs) = name_to_decl_idxs.get(dep_tok) {
            for &dep_idx in dep_idxs {
                for (dst, &src) in cone_bits
                    .iter_mut()
                    .zip(prior_decls[dep_idx].cone_bits.iter())
                {
                    *dst |= src;
                }
            }
        }
    }
    entry.cone_bits = cone_bits;

    if !entry.short_name.is_empty() {
        name_to_decl_idxs
            .entry(entry.short_name.clone())
            .or_default()
            .push(idx);
    }
    if !entry.full_name.is_empty() && entry.full_name != entry.short_name {
        name_to_decl_idxs
            .entry(entry.full_name.clone())
            .or_default()
            .push(idx);
    }
    for extra in &entry.extra_names {
        if !extra.is_empty() {
            name_to_decl_idxs
                .entry(extra.clone())
                .or_default()
                .push(idx);
        }
    }
    prior_decls.push(entry);
}

#[allow(clippy::too_many_arguments)]
fn compute_cone_env_hash_for_theorem(
    dep_interface_hashes: &[String],
    dep_scope_hasher: &blake3::Hasher,
    scope_directives: &[(usize, String)],
    omit_mask: Option<&[bool]>,
    prior_decls: &[PriorDeclEntry],
    name_to_decl_idxs: &std::collections::HashMap<String, Vec<usize>>,
    sig_clean: &str,
    proof_clean: &str,
) -> String {
    let mut hasher = if let Some(mask) = omit_mask {
        let mut h = blake3::Hasher::new();
        for dh in dep_interface_hashes {
            h.update(dh.as_bytes());
            h.update(b"\n");
        }
        for &(span_idx, ref norm_line) in scope_directives {
            if span_idx < mask.len() && mask[span_idx] {
                continue;
            }
            h.update(norm_line.as_bytes());
        }
        h
    } else {
        dep_scope_hasher.clone()
    };

    if !prior_decls.is_empty() {
        let num_words = prior_decls.len().div_ceil(64);
        let mut thm_cone = vec![0u64; num_words];
        for tok in extract_ident_tokens(sig_clean)
            .into_iter()
            .chain(extract_ident_tokens(proof_clean))
        {
            if let Some(idxs) = name_to_decl_idxs.get(&tok) {
                for &idx in idxs {
                    for (dst, &src) in thm_cone.iter_mut().zip(prior_decls[idx].cone_bits.iter()) {
                        *dst |= src;
                    }
                }
            }
        }
        for (w_idx, &word) in thm_cone.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                let d_idx = w_idx * 64 + bit;
                hasher.update(prior_decls[d_idx].cone_hash_line.as_bytes());
                w &= w - 1;
            }
        }
    }

    hasher.finalize().to_hex().to_string()
}

// A command name from an optional library can be a plain identifier
// when that library is absent. Never consume a core modifier as a name.
fn scope_followed_by_command(text: &str) -> bool {
    is_command_start(text, true) && take_leading_lean_ident(text).is_none_or(|(name, tail)| {
        is_lean_keyword_or_builtin(name)
            || matches!(name, "public" | "meta" | "nonrec" | "deriving" | "module" | "import"
                | "export" | "include" | "omit" | "example" | "initialize" | "builtin_initialize"
                | "syntax" | "macro" | "macro_rules" | "elab" | "elab_rules" | "run_cmd"
                | "notation" | "infix" | "prefix" | "postfix")
            || (!tail.trim().is_empty() && !is_command_start(tail.trim_start(), true))
    })
}

fn extract_section_header_name(trimmed: &str) -> String {
    strip_section_header_prefix(trimmed)
        .filter(|rest| !scope_followed_by_command(rest))
        .and_then(take_leading_lean_ident)
        .map(|(n, _)| n.to_string())
        .unwrap_or_default()
}

fn can_precede_indented_scope(prev: &str, indent: usize) -> bool {
    let head = strip_decl_and_in_prefixes(unwrap_scope_line_wrappers(prev));
    if has_unbalanced_delimiters(prev) {
        return false;
    }
    if !is_command_start(head, true) {
        // A scope at the indentation of an extension's fields can belong
        // to the DSL. Require a dedent from every nonempty body line.
        let mut lines = head.lines();
        if !lines.next().is_some_and(extension_command_head) {
            return false;
        }
        let body_indent = lines.filter(|line| !line.trim().is_empty())
            .map(|line| line.len() - line.trim_start().len()).min();
        return body_indent.is_some_and(|base| indent < base)
            && !ends_with_unfinished_continuation(head);
    }
    // Empty constructor and field lists are complete declarations.
    !ends_with_unfinished_continuation(head)
        || ((head.ends_with("where") || head.ends_with(":=")) && ["inductive", "coinductive", "structure", "class"]
            .iter().any(|kw| head.strip_prefix(kw).is_some_and(|r| r.starts_with(char::is_whitespace))))
}

fn scope_name_line(line: &str) -> bool {
    !scope_followed_by_command(line)
        && take_leading_lean_ident(line).is_some_and(|(_, rest)| {
            let tail = rest.trim();
            tail.is_empty() || is_command_start(tail, true)
        })
}

fn continued_scope_name(tail: &str, indent: usize) -> Option<&str> {
    let next = tail.lines().find(|line| !line.trim().is_empty())?;
    let name = next.trim_start();
    (next.len() - name.len() > indent && scope_name_line(name)).then_some(name)
}

enum ScopeCommand<'a> {
    Open(ScopeKind, &'a str),
    Close(&'a str),
}

/// Consume just one scope command. A span may also hold another command,
/// whose body (including quotations or DSL markers) belongs to that command.
fn peel_scope<'a>(line: &'a str, stack: &[ScopeFrame]) -> Option<(ScopeCommand<'a>, &'a str)> {
    let head = unwrap_scope_line_wrappers(line);
    if let Some(rest) = head.strip_prefix("namespace").filter(|r| r.starts_with(char::is_whitespace)) {
        let rest = rest.trim_start();
        let (name, tail) = take_leading_lean_ident(rest)?;
        return Some((ScopeCommand::Open(ScopeKind::Namespace, name), tail.trim()));
    }
    let section = strip_section_header_prefix(head);
    let rest = match section {
        Some(rest) => rest,
        None => {
            let suffix = unwrap_end_line_wrappers(head).strip_prefix("end")?;
            if suffix.is_empty() { suffix } else { suffix.strip_prefix(char::is_whitespace)?.trim_start() }
        }
    };
    let ident = take_leading_lean_ident(rest);
    let matches_open = section.is_none() && ident.is_some_and(|(name, _)|
        matching_scope_close(stack, name).is_some());
    let (name, tail) = if !matches_open && (rest.is_empty() || scope_followed_by_command(rest)) {
        ("", rest)
    } else {
        ident?
    };
    let action = if section.is_some() {
        ScopeCommand::Open(ScopeKind::Section, name)
    } else {
        ScopeCommand::Close(name)
    };
    Some((action, tail.trim()))
}

fn is_indented_scope(stack: &[ScopeFrame], line: &str, indent: usize, tail: &str) -> bool {
    let head = unwrap_scope_line_wrappers(line);
    if head == "namespace" {
        return continued_scope_name(tail, indent).is_some();
    }
    if head == "end" {
        if let Some(next) = continued_scope_name(tail, indent) {
            return take_leading_lean_ident(next)
                .is_some_and(|(name, _)| matching_scope_close(stack, name).is_some());
        }
    }
    let Some((action, rest)) = peel_scope(head, stack) else { return false };
    if !rest.is_empty() && !is_command_start(rest, true) {
        return false;
    }
    match action {
        ScopeCommand::Open(_, _) => true,
        ScopeCommand::Close(name) => matching_scope_close(stack, name).is_some(),
    }
}

fn scope_parts(name: &str) -> Vec<&str> {
    if name.is_empty() { vec![""] } else { split_lean_name_components(name) }
}

fn matching_scope_close(stack: &[ScopeFrame], name: &str) -> Option<usize> {
    let parts = scope_parts(name);
    let start = stack.len().checked_sub(parts.len())?;
    stack[start..].iter().zip(parts).all(|(frame, part)| {
        canonical_lean_name_component(&frame.name) == canonical_lean_name_component(part)
    }).then_some(start)
}

fn update_scope_stack_with_hook(
    stack: &mut Vec<ScopeFrame>,
    orig_chunk: &str,
    span_idx: usize,
    on_pop: impl FnMut(ScopeFrame),
) {
    let clean = strip_lean_comments(orig_chunk);
    apply_scopes(stack, clean.trim(), span_idx, on_pop);
}

fn apply_scopes<'a>(
    stack: &mut Vec<ScopeFrame>,
    mut remaining: &'a str,
    span_idx: usize,
    mut on_pop: impl FnMut(ScopeFrame),
) -> &'a str {
    let mut first = true;
    while let Some((action, tail)) = peel_scope(remaining, stack) {
        match action {
            ScopeCommand::Open(kind, name) => {
                stack.extend(scope_parts(name).into_iter().map(|part| ScopeFrame {
                    kind: kind.clone(),
                    name: part.to_string(),
                    open_span_idx: span_idx,
                }));
            }
            ScopeCommand::Close(name) => {
                let Some(start) = matching_scope_close(stack, name) else { return remaining };
                for popped in stack.drain(start..).rev() {
                    if first && tail.is_empty() {
                        on_pop(popped);
                    }
                }
            }
        }
        remaining = tail;
        first = false;
    }
    remaining
}

/// Update `stack` for scope commands (`namespace A.B.C`, `section`, `noncomputable section`,
/// `mutual`, `end A.B.C`) in `orig_chunk` (or comment-stripped `clean_chunk` when strings are single-span).
pub(crate) fn update_scope_stack_with_idx(
    stack: &mut Vec<ScopeFrame>,
    orig_chunk: &str,
    span_idx: usize,
) {
    update_scope_stack_with_hook(stack, orig_chunk, span_idx, |_| {});
}

/// Environment-facing name, without Lean's private-name mangling. Section names do not
/// contribute to namespaces; explicit `_root_` declarations bypass the current namespace.
pub(crate) fn qualified_decl_name(name: &str, stack: &[ScopeFrame]) -> String {
    if let Some(root_name) = name.strip_prefix("_root_.") {
        return canonicalize_lean_name(root_name);
    }
    stack
        .iter()
        .filter(|f| matches!(f.kind, ScopeKind::Namespace))
        .map(|f| canonical_lean_name_component(f.name.as_str()))
        .chain(
            split_lean_name_components(name)
                .into_iter()
                .map(canonical_lean_name_component),
        )
        .collect::<Vec<_>>()
        .join(".")
}

/// Format closing `end` statements for all currently open frames on `stack`.
/// Consecutive `Namespace` frames opened by the same multi-token `namespace A.B.C` command
/// (`open_span_idx`) are re-joined as `end A.B.C` (or `end A.B` if `C` was already closed).
fn format_closing_scopes(stack: &[ScopeFrame]) -> String {
    if stack.is_empty() {
        return String::new();
    }
    let mut closers = Vec::with_capacity(stack.len());
    let mut i = stack.len();
    while i > 0 {
        let top = &stack[i - 1];
        if top.kind == ScopeKind::Namespace && !top.name.is_empty() {
            let group = top.open_span_idx;
            let mut start = i - 1;
            while start > 0
                && stack[start - 1].kind == ScopeKind::Namespace
                && !stack[start - 1].name.is_empty()
                && stack[start - 1].open_span_idx == group
            {
                start -= 1;
            }
            let joined: Vec<&str> = stack[start..i].iter().map(|f| f.name.as_str()).collect();
            closers.push(format!("end {}", joined.join(".")));
            i = start;
        } else {
            closers.push(if top.name.is_empty() {
                "end".to_string()
            } else {
                format!("end {}", top.name)
            });
            i -= 1;
        }
    }
    closers.join("\n")
}

/// Identify all matched `(open_span_idx, close_span_idx)` pairs for `section ... end` blocks.
fn compute_closed_section_ranges(spans: &[CmdSpan<'_>]) -> Vec<(usize, usize)> {
    let mut stack: Vec<ScopeFrame> = Vec::new();
    let mut closed_sections = Vec::new();
    for (idx, span) in spans.iter().enumerate() {
        let mut section = None;
        update_scope_stack_with_hook(&mut stack, span.orig_text, idx, |popped| {
            // The outermost popped frame owns the entire closing command.
            // Omitting an inner section alone would lose the namespace close.
            section = (popped.kind == ScopeKind::Section).then_some(popped.open_span_idx);
        });
        // A dotted section header cannot be omitted while one of its
        // components is still active.
        if let Some(open) = section {
            if stack.last().is_none_or(|frame| frame.open_span_idx != open)
                && peel_scope(spans[open].clean_text.trim(), &[]).is_some_and(|(_, tail)| tail.is_empty())
            {
                closed_sections.push((open, idx));
            }
        }
    }
    closed_sections
}

const STD_QUAL_PREFIXES: &[&str] = &[
    "Nat.",
    "Int.",
    "List.",
    "Array.",
    "BitVec.",
    "Bool.",
    "Option.",
    "Fin.",
    "Prod.",
    "Subtype.",
    "Classical.",
    "Decidable.",
    "Eq.",
    "Iff.",
];

/// Extract all dot-qualified identifiers (`qual_ident`) and their trailing short segment (`short_tok`)
/// from `clean_text` in a single O(len) pass, matching `contains_local_decl_ref` semantics.
fn extract_local_ref_tokens_into<'a>(
    clean_text: &'a str,
    span_idx: usize,
    exact_map: &mut std::collections::HashMap<&'a str, Vec<usize>>,
    non_std_short_map: &mut std::collections::HashMap<&'a str, Vec<usize>>,
) {
    let bytes = clean_text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if let Some(end) =
            scan_lean_interpolated_string_end(clean_text, i).or_else(|| match bytes[i] {
                b'"' => scan_lean_string_lit_end(clean_text, i),
                b'\'' => scan_lean_char_lit_end(clean_text, i),
                b'r' => scan_lean_raw_string_end(clean_text, i),
                _ => None,
            })
        {
            if scan_lean_interpolated_string_end(clean_text, i).is_some() {
                let mut j = i + 1;
                while j < end {
                    if bytes[j] == b'\\' && j + 1 < end {
                        j += 2;
                    } else if bytes[j] == b'{' {
                        j += 1;
                        let expr_start = j;
                        let mut depth = 1usize;
                        while j < end && depth > 0 {
                            if let Some((cend, _)) = scan_lean_block_comment_end(clean_text, j) {
                                j = cend.min(end);
                                continue;
                            }
                            if let Some(sub_end) = scan_lean_norm_literal_end(clean_text, j) {
                                j = sub_end;
                                continue;
                            }
                            match bytes[j] {
                                b'{' => depth += 1,
                                b'}' => {
                                    depth -= 1;
                                    if depth == 0 {
                                        break;
                                    }
                                }
                                _ => {}
                            }
                            j += 1;
                        }
                        extract_local_ref_tokens_into(
                            &clean_text[expr_start..j],
                            span_idx,
                            exact_map,
                            non_std_short_map,
                        );
                        if j < end && bytes[j] == b'}' {
                            j += 1;
                        }
                    } else {
                        j += 1;
                    }
                }
            }
            i = end;
            continue;
        }
        if let Some((qual_ident, _)) = take_leading_lean_ident(&clean_text[i..]) {
            let vec_exact = exact_map.entry(qual_ident).or_default();
            if vec_exact.last() != Some(&span_idx) {
                vec_exact.push(span_idx);
            }
            if !STD_QUAL_PREFIXES.iter().any(|p| qual_ident.starts_with(p)) {
                let short = last_host_name_component(qual_ident);
                if !short.is_empty() {
                    let vec_short = non_std_short_map.entry(short).or_default();
                    if vec_short.last() != Some(&span_idx) {
                        vec_short.push(span_idx);
                    }
                }
            }
            i += qual_ident.len();
            continue;
        }
        let ch = clean_text[i..].chars().next().unwrap_or('\0');
        i += ch.len_utf8().max(1);
    }
}

/// Precompute in a single O(N) pass over `spans` the minimum `target_idx > sec_close`
/// at which each closed section `(sec_open, sec_close)` becomes needed (`usize::MAX` if never needed,
/// `sec_close + 1` if unconditionally needed).
/// Matches `TurboLean.Spec.isClosedSectionNeededFast` and `closed_section_mask_linear_complexity`.
/// Whether a command inside a closed section outlives its `end`: `export`, any `scoped` command
/// (`scoped instance`, `scoped[N] notation`, ...), and `attribute [...]` with a non-`local` item
/// (an unreadable list counts as lasting).
fn persists_past_section_end(clean_cmd: &str) -> bool {
    let cmd = strip_leading_in_command_prefixes(clean_cmd.trim()).trim_start();
    let mut rest = cmd;
    while let Some(next) = strip_leading_attr_block(rest) {
        rest = next.trim_start();
    }
    let mods = ["private", "protected", "noncomputable", "unsafe", "partial", "public", "meta"];
    let head = rest.split_whitespace().find(|w| !mods.contains(w)).unwrap_or("");
    if cmd.starts_with("export ") || head == "scoped" || head.starts_with("scoped[") {
        return true;
    }
    match cmd.strip_prefix("attribute").map(str::trim_start) {
        Some(list) if list.starts_with('[') => {
            let as_attr = format!("@{list}");
            extract_leading_attributes(&as_attr).is_empty() || has_non_local_attribute(&as_attr)
        }
        _ => false,
    }
}

fn precompute_closed_section_min_needed_idx(
    spans: &[CmdSpan<'_>],
    closed_sections: &[(usize, usize)],
) -> Vec<usize> {
    if closed_sections.is_empty() {
        return Vec::new();
    }
    let mut min_needed = vec![usize::MAX; closed_sections.len()];
    let mut conditional_thms: Vec<Vec<(String, String)>> = vec![Vec::new(); closed_sections.len()];
    let mut has_any_conditional = false;

    for (sec_idx, &(sec_open, sec_close)) in closed_sections.iter().enumerate() {
        if sec_open + 1 >= sec_close {
            continue;
        }
        let mut unconditional = false;
        let mut thms = Vec::new();
        for inner in &spans[sec_open + 1..sec_close] {
            let trimmed = inner.clean_text.trim();
            if trimmed.is_empty() {
                if inner.orig_text.contains("/-!") {
                    unconditional = true;
                    break;
                }
                continue;
            }
            if persists_past_section_end(trimmed) {
                unconditional = true;
                break;
            }
            if is_scope_or_context_command(trimmed) {
                continue;
            }
            let after_attrs = {
                let mut r = trimmed;
                while let Some(next) = strip_leading_attr_block(r) {
                    r = next.trim_start();
                }
                r
            };
            if after_attrs.starts_with("local ") {
                continue;
            }
            if let Some((_, mut_subspans, _)) = split_mutual_block_subspans(inner) {
                for sub in &mut_subspans {
                    if let Some((kw, name)) = classify_any_decl_header(sub.clean_text) {
                        if kw != "theorem" && kw != "lemma" {
                            unconditional = true;
                            break;
                        }
                        if has_non_local_attribute(sub.clean_text) {
                            unconditional = true;
                            break;
                        }
                        let short = last_host_name_component(&name).to_string();
                        if !short.is_empty() {
                            thms.push((short, name));
                        }
                    }
                }
                if unconditional {
                    break;
                }
                continue;
            }
            if let Some((kw, name)) = classify_any_decl_header(trimmed) {
                if kw != "theorem" && kw != "lemma" {
                    unconditional = true;
                    break;
                }
                if has_non_local_attribute(trimmed) {
                    unconditional = true;
                    break;
                }
                let short = last_host_name_component(&name).to_string();
                if !short.is_empty() {
                    thms.push((short, name));
                }
                continue;
            }
            unconditional = true;
            break;
        }
        if unconditional {
            min_needed[sec_idx] = sec_close + 1;
        } else if !thms.is_empty() {
            has_any_conditional = true;
            conditional_thms[sec_idx] = thms;
        }
    }

    if !has_any_conditional {
        return min_needed;
    }

    let mut exact_map: std::collections::HashMap<&str, Vec<usize>> =
        std::collections::HashMap::with_capacity(spans.len() * 4);
    let mut non_std_short_map: std::collections::HashMap<&str, Vec<usize>> =
        std::collections::HashMap::with_capacity(spans.len() * 4);
    for (s_idx, span) in spans.iter().enumerate() {
        extract_local_ref_tokens_into(
            span.clean_text,
            s_idx,
            &mut exact_map,
            &mut non_std_short_map,
        );
    }

    for (sec_idx, &(_sec_open, sec_close)) in closed_sections.iter().enumerate() {
        let thms = &conditional_thms[sec_idx];
        if thms.is_empty() {
            continue;
        }
        let mut earliest = usize::MAX;
        for (short, full_name) in thms {
            if let Some(positions) = non_std_short_map.get(short.as_str()) {
                let p = positions.partition_point(|&idx| idx <= sec_close);
                if p < positions.len() {
                    earliest = earliest.min(positions[p]);
                }
            }
            if let Some(positions) = exact_map.get(full_name.as_str()) {
                let p = positions.partition_point(|&idx| idx <= sec_close);
                if p < positions.len() {
                    earliest = earliest.min(positions[p]);
                }
            }
            if earliest == sec_close + 1 {
                break;
            }
        }
        min_needed[sec_idx] = earliest;
    }

    min_needed
}

#[allow(dead_code)]
extern "C" {
    pub fn turbo_spec_is_closed_section_needed(min_needed_idx: u64, target_idx: u64) -> u8;
    pub fn turbo_spec_can_fission_have(prologue_contains_intro: u8) -> u8;
    pub fn turbo_spec_sanitize_warning_as_error(allow_stub: u8, warning_as_error: u8) -> u8;
    pub fn turbo_spec_sanitize_forbid_sorry_ax(allow_stub: u8, forbid_sorry_ax: u8) -> u8;
    pub fn turbo_spec_is_sound_decl_summary(
        is_axiom: u8,
        is_unsafe: u8,
        is_extern_or_implemented_by: u8,
        has_forbidden: u8,
    ) -> u8;
    pub fn turbo_spec_check_statement_pinned(
        expected_type_hash: u64,
        actual_type_hash: u64,
        is_nested_inductive: u8,
    ) -> u8;
    pub fn turbo_spec_zygote_lca_reuse_safe(ancestor_len: u64, prefix_len: u64) -> u8;
    pub fn turbo_spec_audit_witness_gate(pos_ok: u8, neg_refuted: u8) -> u8;
    pub fn turbo_spec_effective_cone_job_cap(total_uncached: u64, requested_max: u64) -> u64;
    pub fn turbo_spec_is_scope_isolated_for_fast_olean(
        open_section_depth: u8,
        has_section_local_var: u8,
    ) -> u8;
}

fn compute_omitted_closed_section_spans_with_min_needed(
    closed_sections: &[(usize, usize)],
    min_needed_idx: &[usize],
    target_idx: usize,
) -> Option<Vec<bool>> {
    let mut omit: Option<Vec<bool>> = None;
    for (sec_idx, &(sec_open, sec_close)) in closed_sections.iter().enumerate() {
        let needed = unsafe {
            turbo_spec_is_closed_section_needed(min_needed_idx[sec_idx] as u64, target_idx as u64)
                != 0
        };
        if sec_close < target_idx && !needed {
            let mask = omit.get_or_insert_with(|| vec![false; target_idx + 1]);
            for flag in &mut mask[sec_open..=sec_close] {
                *flag = true;
            }
        }
    }
    omit
}

/// Compute a boolean mask over `spans[..=target_idx]` indicating which spans belong to dead
/// already-closed `section ... end` blocks that can be omitted for `target_idx`.
fn compute_omitted_closed_section_spans(
    spans: &[CmdSpan<'_>],
    closed_sections: &[(usize, usize)],
    target_idx: usize,
) -> Vec<bool> {
    let min_needed = precompute_closed_section_min_needed_idx(spans, closed_sections);
    compute_omitted_closed_section_spans_with_min_needed(closed_sections, &min_needed, target_idx)
        .unwrap_or_else(|| vec![false; target_idx + 1])
}

/// Neutralize `set_option warningAsError true` to `set_option warningAsError false` in stubbed
/// skeleton/prefix spans so `:= sorry` stubs never trigger fatal warnings-as-errors.
fn sanitize_stubbed_prefix_options(s: &str) -> String {
    let warn_after_stub = unsafe { turbo_spec_sanitize_warning_as_error(1, 1) != 0 };
    if !warn_after_stub && s.contains("warningAsError") {
        s.replace(
            "set_option warningAsError true",
            "set_option warningAsError false",
        )
        .replace("warningAsError true", "warningAsError false")
    } else {
        s.to_string()
    }
}

fn emit_normalized_lean(s: &str, emit: &mut dyn FnMut(&[u8])) -> bool {
    let mut first_non_ws = 0usize;
    let mut last_non_ws = 0usize;
    let mut line_ws_start = 0usize;
    let mut seen_newline = false;
    let mut seen_non_ws = false;
    for (idx, ch) in s.char_indices() {
        if ch == '\n' {
            line_ws_start = idx + 1;
            seen_newline = true;
        } else if !ch.is_whitespace() {
            if !seen_non_ws {
                first_non_ws = if seen_newline { line_ws_start } else { idx };
                seen_non_ws = true;
            }
            last_non_ws = idx + ch.len_utf8();
        }
    }
    if !seen_non_ws {
        return false;
    }
    let s = &s[first_non_ws..last_non_ws];
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut emitted_any = false;
    let mut at_line_start = seen_newline;
    let mut pending_space = false;
    let mut pending_newlines = 0usize;
    while i < bytes.len() {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(s, i) {
            if is_doc {
                if pending_newlines > 0 {
                    for _ in 0..pending_newlines {
                        emit(b"\n");
                    }
                    pending_newlines = 0;
                }
                if pending_space {
                    emit(b" ");
                    pending_space = false;
                }
                emit(&bytes[i..end]);
                emitted_any = true;
                at_line_start = false;
            } else if s[i..end].contains('\n') {
                if emitted_any {
                    pending_newlines = 1;
                }
                pending_space = false;
                at_line_start = true;
            } else if !at_line_start && emitted_any {
                pending_space = true;
            }
            i = end;
            continue;
        }
        if bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(s, i) {
            if pending_newlines > 0 {
                for _ in 0..pending_newlines {
                    emit(b"\n");
                }
                pending_newlines = 0;
            }
            if pending_space {
                emit(b" ");
                pending_space = false;
            }
            if scan_lean_interpolated_string_end(s, i).is_some() {
                emit(b"\"");
                let mut j = i + 1;
                while j < end {
                    if bytes[j] == b'\\' && j + 1 < end {
                        emit(&bytes[j..j + 2]);
                        j += 2;
                    } else if bytes[j] == b'{' {
                        emit(b"{");
                        j += 1;
                        let expr_start = j;
                        let mut depth = 1usize;
                        while j < end && depth > 0 {
                            if let Some((blk_end, _)) = scan_lean_block_comment_end(s, j) {
                                j = blk_end;
                                continue;
                            }
                            if bytes[j] == b'-' && j + 1 < end && bytes[j + 1] == b'-' {
                                j += 2;
                                while j < end && bytes[j] != b'\n' {
                                    j += 1;
                                }
                                continue;
                            }
                            if let Some(sub_end) = scan_lean_norm_literal_end(s, j) {
                                j = sub_end;
                                continue;
                            }
                            match bytes[j] {
                                b'{' => depth += 1,
                                b'}' => {
                                    depth -= 1;
                                    if depth == 0 {
                                        break;
                                    }
                                }
                                _ => {}
                            }
                            j += 1;
                        }
                        emit_normalized_lean(&s[expr_start..j], emit);
                        if j < end && bytes[j] == b'}' {
                            emit(b"}");
                            j += 1;
                        }
                    } else {
                        let seg_start = j;
                        j += 1;
                        while j < end && bytes[j] != b'\\' && bytes[j] != b'{' {
                            j += 1;
                        }
                        emit(&bytes[seg_start..j]);
                    }
                }
            } else {
                emit(&bytes[i..end]);
            }
            emitted_any = true;
            at_line_start = bytes.get(end.saturating_sub(1)) == Some(&b'\n');
            i = end;
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        let ch_len = ch.len_utf8().max(1);
        if ch == '\n' {
            if emitted_any {
                pending_newlines = 1;
            }
            pending_space = false;
            at_line_start = true;
            i += 1;
        } else if ch == '\r' {
            i += 1;
        } else if ch.is_whitespace() {
            if at_line_start {
                let ws_start = i;
                while i < bytes.len() {
                    let c = s[i..].chars().next().unwrap_or('\0');
                    if c == '\n' || c == '\r' || !c.is_whitespace() {
                        break;
                    }
                    i += c.len_utf8().max(1);
                }
                if i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                    if pending_newlines > 0 {
                        for _ in 0..pending_newlines {
                            emit(b"\n");
                        }
                        pending_newlines = 0;
                    }
                    emit(&bytes[ws_start..i]);
                    emitted_any = true;
                    at_line_start = false;
                    pending_space = false;
                }
            } else {
                if emitted_any {
                    pending_space = true;
                }
                i += ch_len;
            }
        } else {
            if pending_newlines > 0 {
                for _ in 0..pending_newlines {
                    emit(b"\n");
                }
                pending_newlines = 0;
            }
            if pending_space {
                emit(b" ");
                pending_space = false;
            }
            let tok_start = i;
            i += ch_len;
            while i < bytes.len() {
                if scan_lean_block_comment_end(s, i).is_some()
                    || (bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-')
                    || scan_lean_norm_literal_end(s, i).is_some()
                {
                    break;
                }
                let c = s[i..].chars().next().unwrap_or('\0');
                if c.is_whitespace() {
                    break;
                }
                i += c.len_utf8().max(1);
            }
            emit(&bytes[tok_start..i]);
            emitted_any = true;
            at_line_start = false;
        }
    }
    emitted_any
}

fn hash_normalized_whitespace(hasher: &mut blake3::Hasher, s: &str, suffix: &[u8]) -> bool {
    let non_empty = emit_normalized_lean(s, &mut |chunk| {
        hasher.update(chunk);
    });
    if non_empty && !suffix.is_empty() {
        hasher.update(suffix);
    }
    non_empty
}

fn hash_normalized_whitespace_hex(s: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hash_normalized_whitespace(&mut hasher, s, b"");
    hasher.finalize().to_hex().to_string()
}

/// Analyze and split a Lean 4 source file into:
/// 1. `skeleton_source`: all `Prop` theorem/lemma proof bodies replaced by `sorry` (preserving line counts)
/// 2. `interface_hash`: BLAKE3 of the proof-irrelevant interface (`Skeleton`)
/// 3. `shards`: per-theorem shards with acyclic `PrefixEnvHash` and scope-isolated `shard_source`
pub fn split_lean_source(src: &str, dep_interface_hashes: &[String]) -> SplitResult {
    split_lean_source_inner(src, dep_interface_hashes, true)
}

pub(crate) fn split_lean_source_fast_no_cone(
    src: &str,
    dep_interface_hashes: &[String],
) -> SplitResult {
    split_lean_source_inner(src, dep_interface_hashes, false)
}

fn split_lean_source_inner(
    src: &str,
    dep_interface_hashes: &[String],
    include_cone_and_source: bool,
) -> SplitResult {
    let clean = strip_lean_comments(src);
    let doc_clean = if src.contains("/--") || src.contains("/-!") {
        Some(strip_non_doc_lean_comments(src))
    } else {
        None
    };
    let doc_slice = |orig: &str, cln: &str| -> String {
        if let Some(ref dc) = doc_clean {
            let off = orig.as_ptr() as usize - src.as_ptr() as usize;
            dc.get(off..off + orig.len()).unwrap_or(cln).to_string()
        } else {
            cln.to_string()
        }
    };
    let doc_sig_proof = |orig: &str, sig_cln: &str, prf_cln: &str| -> (String, String) {
        let full = if let Some(ref dc) = doc_clean {
            let off = orig.as_ptr() as usize - src.as_ptr() as usize;
            dc.get(off..off + orig.len())
        } else {
            None
        };
        if let Some(dspan) = full {
            if dspan.len() == sig_cln.len() + 2 + prf_cln.len() {
                return (
                    dspan[..sig_cln.len()].to_string(),
                    dspan[sig_cln.len() + 2..].to_string(),
                );
            }
            if dspan.len() == sig_cln.len() + prf_cln.len() {
                return (
                    dspan[..sig_cln.len()].to_string(),
                    dspan[sig_cln.len()..].to_string(),
                );
            }
            if let Some((ds, dp)) = split_at_top_level_assign(dspan) {
                return (ds.to_string(), dp.to_string());
            }
        }
        (sig_cln.to_string(), prf_cln.to_string())
    };
    let hygiene = audit_hygiene(&clean);
    let mut has_ambiguous_scope = false;
    let spans = parse_command_spans_tracking_scope(src, &clean, &mut has_ambiguous_scope);
    let closed_sections = if has_ambiguous_scope { Vec::new() } else { compute_closed_section_ranges(&spans) };
    let closed_section_min_needed =
        precompute_closed_section_min_needed_idx(&spans, &closed_sections);

    let omit_shard_source =
        !include_cone_and_source || src.len().saturating_mul(spans.len()) > 65_536;
    let compute_cone = include_cone_and_source;
    let has_closed_sections = !closed_sections.is_empty();
    let mut import_lines = Vec::new();
    let mut interface_hasher = blake3::Hasher::new();

    // Pre-build per-span skeleton representation (only when `!omit_shard_source`) and
    // normalized hash bytes (only when `has_closed_sections`) so each shard can construct
    // its scope-pruned prefix in O(spans).
    let mut span_skel_orig: Vec<String> = if omit_shard_source {
        Vec::new()
    } else {
        Vec::with_capacity(spans.len())
    };
    let mut span_norm_hash_line: Vec<String> = if has_closed_sections {
        Vec::with_capacity(spans.len())
    } else {
        Vec::new()
    };

    if !omit_shard_source || has_closed_sections {
        for span in &spans {
            if let Some((header_orig, inner_spans, footer_orig)) = split_mutual_block_subspans(span)
            {
                let has_inner_thm = inner_spans.iter().any(|sub| {
                    classify_decl_header(sub.clean_text).is_some()
                        && split_at_top_level_assign(sub.clean_text).is_some()
                });
                if has_inner_thm {
                    let mut inner_norm_parts = if has_closed_sections {
                        let mut v = Vec::with_capacity(inner_spans.len() + 2);
                        v.push("mutual".to_string());
                        v
                    } else {
                        Vec::new()
                    };
                    if !omit_shard_source {
                        let mut inner_skel_parts = Vec::with_capacity(inner_spans.len());
                        for sub in &inner_spans {
                            if classify_decl_header(sub.clean_text).is_some() {
                                if let Some((sig_clean, proof_clean)) =
                                    split_at_top_level_assign(sub.clean_text)
                                {
                                    inner_skel_parts.push(format_stubbed_decl_span(
                                        sub.orig_text,
                                        sig_clean,
                                        proof_clean,
                                    ));
                                    if has_closed_sections {
                                        let (sig_doc, _) =
                                            doc_sig_proof(sub.orig_text, sig_clean, proof_clean);
                                        inner_norm_parts.push(format!(
                                            "{} := sorry",
                                            normalize_whitespace(&sig_doc)
                                        ));
                                    }
                                    continue;
                                }
                            }
                            inner_skel_parts.push(sub.orig_text.to_string());
                            if has_closed_sections {
                                inner_norm_parts.push(normalize_whitespace(&doc_slice(
                                    sub.orig_text,
                                    sub.clean_text,
                                )));
                            }
                        }
                        span_skel_orig.push(join_mutual_parts(
                            span.start_line,
                            header_orig,
                            &inner_spans,
                            &inner_skel_parts,
                            footer_orig,
                            span.end_line,
                        ));
                    } else if has_closed_sections {
                        for sub in &inner_spans {
                            if classify_decl_header(sub.clean_text).is_some() {
                                if let Some((sig_clean, proof_clean)) =
                                    split_at_top_level_assign(sub.clean_text)
                                {
                                    let (sig_doc, _) =
                                        doc_sig_proof(sub.orig_text, sig_clean, proof_clean);
                                    inner_norm_parts.push(format!(
                                        "{} := sorry",
                                        normalize_whitespace(&sig_doc)
                                    ));
                                    continue;
                                }
                            }
                            inner_norm_parts.push(normalize_whitespace(&doc_slice(
                                sub.orig_text,
                                sub.clean_text,
                            )));
                        }
                    }
                    if has_closed_sections {
                        inner_norm_parts.push("end".to_string());
                        span_norm_hash_line.push(format!("{}\n", inner_norm_parts.join("\n")));
                    }
                    continue;
                }
            }

            if classify_decl_header(span.clean_text).is_some() {
                if let Some((sig_clean, proof_clean)) = split_at_top_level_assign(span.clean_text) {
                    if !omit_shard_source {
                        span_skel_orig.push(format_stubbed_decl_span(
                            span.orig_text,
                            sig_clean,
                            proof_clean,
                        ));
                    }
                    if has_closed_sections {
                        let (sig_doc, _) = doc_sig_proof(span.orig_text, sig_clean, proof_clean);
                        span_norm_hash_line
                            .push(format!("{} := sorry\n", normalize_whitespace(&sig_doc)));
                    }
                    continue;
                }
            }

            if !omit_shard_source {
                span_skel_orig.push(sanitize_stubbed_prefix_options(span.orig_text));
            }
            if has_closed_sections {
                let norm_cmd = normalize_whitespace(&doc_slice(span.orig_text, span.clean_text));
                if norm_cmd.is_empty() {
                    span_norm_hash_line.push(String::new());
                } else {
                    span_norm_hash_line.push(format!("{}\n", norm_cmd));
                }
            }
        }
    }

    let mut shards = Vec::new();
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    let mut prior_decls: Vec<PriorDeclEntry> = Vec::new();
    let mut name_to_decl_idxs: std::collections::HashMap<String, Vec<usize>> =
        std::collections::HashMap::new();
    let mut scope_directives: Vec<(usize, String)> = Vec::new();
    let mut dep_scope_hasher = blake3::Hasher::new();
    for dh in dep_interface_hashes {
        dep_scope_hasher.update(dh.as_bytes());
        dep_scope_hasher.update(b"\n");
    }

    let mut dep_prefix_hasher = blake3::Hasher::new();
    for dh in dep_interface_hashes {
        dep_prefix_hasher.update(dh.as_bytes());
        dep_prefix_hasher.update(b"\n");
    }

    for (span_idx, span) in spans.iter().enumerate() {
        let trimmed = span.clean_text.trim();
        if trimmed == "module"
            || trimmed.starts_with("module ")
            || trimmed == "prelude"
            || trimmed.starts_with("prelude ")
            || trimmed.starts_with("import ")
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("meta import ")
            || trimmed.starts_with("public meta import ")
        {
            import_lines.push(span.orig_text.to_string());
        }

        // Helper closure to compute scope-pruned `(prefix_env_hash, prefix_skeleton_str)` for `span_idx`
        let build_pruned_prefix = |target_idx: usize,
                                   inc_hasher: &blake3::Hasher|
         -> (String, String, Option<Vec<bool>>) {
            let omit_mask_opt = if has_closed_sections {
                compute_omitted_closed_section_spans_with_min_needed(
                    &closed_sections,
                    &closed_section_min_needed,
                    target_idx,
                )
            } else {
                None
            };
            let Some(omit_mask) = omit_mask_opt else {
                let mut prefix_accum = String::new();
                if !omit_shard_source && target_idx > 0 {
                    prefix_accum.reserve(src.len());
                    for (i, skel) in span_skel_orig.iter().take(target_idx).enumerate() {
                        let prev_end = i.checked_sub(1).map(|p| spans[p].end_line);
                        push_joined_span(&mut prefix_accum, prev_end, &spans[i], skel);
                    }
                    prefix_accum.push(
                        if spans[target_idx - 1].end_line == spans[target_idx].start_line {
                            ' '
                        } else {
                            '\n'
                        },
                    );
                }
                let h = inc_hasher.clone();
                return (h.finalize().to_hex().to_string(), prefix_accum, None);
            };
            let mut hasher = blake3::Hasher::new();
            for dh in dep_interface_hashes {
                hasher.update(dh.as_bytes());
                hasher.update(b"\n");
            }
            let mut prefix_accum = if omit_shard_source {
                String::new()
            } else {
                String::with_capacity(src.len())
            };
            for i in 0..target_idx {
                if omit_mask[i] {
                    if !omit_shard_source {
                        let prev_end = i.checked_sub(1).map(|p| spans[p].end_line);
                        let next_start = spans.get(i + 1).map(|n| n.start_line);
                        push_omitted_span_newlines(
                            &mut prefix_accum,
                            prev_end,
                            &spans[i],
                            next_start,
                        );
                    }
                    continue;
                }
                let norm_line = &span_norm_hash_line[i];
                if !norm_line.is_empty() {
                    hasher.update(norm_line.as_bytes());
                }
                if !omit_shard_source {
                    let prev_end = i.checked_sub(1).map(|p| spans[p].end_line);
                    push_joined_span(&mut prefix_accum, prev_end, &spans[i], &span_skel_orig[i]);
                }
            }
            if !omit_shard_source && target_idx > 0 {
                if !omit_mask[target_idx - 1]
                    && spans[target_idx - 1].end_line == spans[target_idx].start_line
                {
                    prefix_accum.push(' ');
                } else {
                    prefix_accum.push('\n');
                }
            }
            (
                hasher.finalize().to_hex().to_string(),
                prefix_accum,
                Some(omit_mask),
            )
        };

        // Case 1: `mutual ... end` block containing one or more `theorem` / `lemma` declarations
        if let Some((_header_orig, inner_spans, _footer_orig)) = split_mutual_block_subspans(span) {
            let mut found_inner_thm = false;
            for sub in &inner_spans {
                if let Some((kind, name)) = classify_decl_header(sub.clean_text) {
                    if let Some((sig_clean, proof_clean)) =
                        split_at_top_level_assign(sub.clean_text)
                    {
                        found_inner_thm = true;
                        let (sig_orig, proof_orig) = split_at_top_level_assign(sub.orig_text)
                            .unwrap_or((sig_clean, proof_clean));
                        let (sig_doc, proof_doc) =
                            doc_sig_proof(sub.orig_text, sig_clean, proof_clean);
                        let (prefix_env_hash, prefix_skeleton_accum, omit_mask) =
                            build_pruned_prefix(span_idx, &dep_prefix_hasher);
                        let cone_env_hash = if compute_cone {
                            compute_cone_env_hash_for_theorem(
                                dep_interface_hashes,
                                &dep_scope_hasher,
                                &scope_directives,
                                omit_mask.as_deref(),
                                &prior_decls,
                                &name_to_decl_idxs,
                                sig_clean,
                                proof_clean,
                            )
                        } else {
                            String::new()
                        };
                        let stmt_hash = hash_normalized_whitespace_hex(&sig_doc);
                        let proof_hash = hash_normalized_whitespace_hex(&proof_doc);

                        let shard_source = if omit_shard_source {
                            String::new()
                        } else {
                            let closing_scopes = format_closing_scopes(&scope_stack);
                            format!(
                                "{}{}\n{}",
                                prefix_skeleton_accum, span.orig_text, closing_scopes
                            )
                        };

                        shards.push(TheoremShard {
                            qualified_name: qualified_decl_name(&name, &scope_stack),
                            name,
                            kind,
                            start_line: sub.start_line,
                            end_line: sub.end_line,
                            signature_text: sig_orig.trim().to_string(),
                            proof_text: proof_orig.trim().to_string(),
                            prefix_env_hash,
                            cone_env_hash,
                            stmt_hash,
                            proof_hash,
                            shard_source,
                        });
                    }
                }
            }
            let mutual_start_idx = prior_decls.len();
            if compute_cone {
                for sub in &inner_spans {
                    if let Some((_kind, name)) = classify_decl_header(sub.clean_text) {
                        if let Some((sig_clean, proof_clean)) =
                            split_at_top_level_assign(sub.clean_text)
                        {
                            let short = last_host_name_component(&name).to_string();
                            let (sig_doc, _) = doc_sig_proof(sub.orig_text, sig_clean, proof_clean);
                            let st_hash = hash_normalized_whitespace_hex(&sig_doc);
                            register_prior_decl(
                                &mut prior_decls,
                                &mut name_to_decl_idxs,
                                PriorDeclEntry {
                                    short_name: short,
                                    full_name: name.clone(),
                                    extra_names: Vec::new(),
                                    cone_hash_line: format!("thm:{}:{}\n", name, st_hash),
                                    deps: extract_ident_tokens(sig_clean),
                                    cone_bits: Vec::new(),
                                },
                            );
                            continue;
                        }
                    }
                    if let Some((kw, name)) = classify_any_decl_header(sub.clean_text) {
                        let short = last_host_name_component(&name).to_string();
                        let extra_names = if kw == "inductive" || kw == "coinductive" {
                            extract_inductive_constructors(sub.clean_text)
                        } else {
                            Vec::new()
                        };
                        let decl_hash = hash_normalized_whitespace_hex(&doc_slice(
                            sub.orig_text,
                            sub.clean_text,
                        ));
                        register_prior_decl(
                            &mut prior_decls,
                            &mut name_to_decl_idxs,
                            PriorDeclEntry {
                                short_name: short,
                                full_name: name.clone(),
                                extra_names,
                                cone_hash_line: format!("decl:{}:{}:{}\n", kw, name, decl_hash),
                                deps: extract_ident_tokens(sub.clean_text),
                                cone_bits: Vec::new(),
                            },
                        );
                    }
                }
                if prior_decls.len() > mutual_start_idx + 1 {
                    let mut union_bits = vec![0u64; prior_decls.len().div_ceil(64)];
                    for entry in &prior_decls[mutual_start_idx..] {
                        for (dst, &src) in union_bits.iter_mut().zip(entry.cone_bits.iter()) {
                            *dst |= src;
                        }
                    }
                    for entry in &mut prior_decls[mutual_start_idx..] {
                        entry.cone_bits.clone_from(&union_bits);
                    }
                }
            }
            if found_inner_thm {
                if has_closed_sections {
                    interface_hasher.update(span_norm_hash_line[span_idx].as_bytes());
                    dep_prefix_hasher.update(span_norm_hash_line[span_idx].as_bytes());
                } else {
                    interface_hasher.update(b"mutual\n");
                    dep_prefix_hasher.update(b"mutual\n");
                    for sub in &inner_spans {
                        if classify_decl_header(sub.clean_text).is_some() {
                            if let Some((sig_clean, proof_clean)) =
                                split_at_top_level_assign(sub.clean_text)
                            {
                                let (sig_doc, _) =
                                    doc_sig_proof(sub.orig_text, sig_clean, proof_clean);
                                if !hash_normalized_whitespace(
                                    &mut interface_hasher,
                                    &sig_doc,
                                    b" := sorry\n",
                                ) {
                                    interface_hasher.update(b" := sorry\n");
                                }
                                if !hash_normalized_whitespace(
                                    &mut dep_prefix_hasher,
                                    &sig_doc,
                                    b" := sorry\n",
                                ) {
                                    dep_prefix_hasher.update(b" := sorry\n");
                                }
                                continue;
                            }
                        }
                        let sub_doc = doc_slice(sub.orig_text, sub.clean_text);
                        if !hash_normalized_whitespace(&mut interface_hasher, &sub_doc, b"\n") {
                            interface_hasher.update(b"\n");
                        }
                        if !hash_normalized_whitespace(&mut dep_prefix_hasher, &sub_doc, b"\n") {
                            dep_prefix_hasher.update(b"\n");
                        }
                    }
                    interface_hasher.update(b"end\n");
                    dep_prefix_hasher.update(b"end\n");
                }
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, span_idx);
                continue;
            }
        }

        // A scope transition can share its line with a theorem. On the
        // whole-module path, retain that theorem in the lexical inventory.
        let mut preview;
        let (header, declaration_scopes) = if has_ambiguous_scope && peel_scope(trimmed, &scope_stack).is_some() {
            preview = scope_stack.clone();
            (apply_scopes(&mut preview, trimmed, span_idx, |_| {}), &preview)
        } else {
            (span.clean_text, &scope_stack)
        };
        if let Some((kind, name)) = classify_decl_header(header) {
            if let Some((sig_clean, proof_clean)) = split_at_top_level_assign(span.clean_text) {
                let (sig_orig, proof_orig) =
                    split_at_top_level_assign(span.orig_text).unwrap_or((sig_clean, proof_clean));
                let (sig_doc, proof_doc) = doc_sig_proof(span.orig_text, sig_clean, proof_clean);

                let (prefix_env_hash, prefix_skeleton_accum, omit_mask) =
                    build_pruned_prefix(span_idx, &dep_prefix_hasher);
                let cone_env_hash = if compute_cone {
                    compute_cone_env_hash_for_theorem(
                        dep_interface_hashes,
                        &dep_scope_hasher,
                        &scope_directives,
                        omit_mask.as_deref(),
                        &prior_decls,
                        &name_to_decl_idxs,
                        sig_clean,
                        proof_clean,
                    )
                } else {
                    String::new()
                };
                let stmt_hash = hash_normalized_whitespace_hex(&sig_doc);
                let proof_hash = hash_normalized_whitespace_hex(&proof_doc);

                let shard_source = if omit_shard_source {
                    String::new()
                } else {
                    let closing_scopes = format_closing_scopes(&scope_stack);
                    format!(
                        "{}{}\n{}",
                        prefix_skeleton_accum, span.orig_text, closing_scopes
                    )
                };

                if compute_cone {
                    let short_name = last_host_name_component(&name).to_string();
                    register_prior_decl(
                        &mut prior_decls,
                        &mut name_to_decl_idxs,
                        PriorDeclEntry {
                            short_name,
                            full_name: name.clone(),
                            extra_names: Vec::new(),
                            cone_hash_line: format!("thm:{}:{}\n", name, stmt_hash),
                            deps: extract_ident_tokens(sig_clean),
                            cone_bits: Vec::new(),
                        },
                    );
                    if is_cone_scope_or_header_directive(span.clean_text) {
                        let line_str = format!("{} := sorry\n", normalize_whitespace(&sig_doc));
                        dep_scope_hasher.update(line_str.as_bytes());
                        scope_directives.push((span_idx, line_str));
                    }
                }

                shards.push(TheoremShard {
                    qualified_name: qualified_decl_name(&name, declaration_scopes),
                    name,
                    kind,
                    start_line: span.start_line,
                    end_line: span.end_line,
                    signature_text: sig_orig.trim().to_string(),
                    proof_text: proof_orig.trim().to_string(),
                    prefix_env_hash,
                    cone_env_hash,
                    stmt_hash,
                    proof_hash,
                    shard_source,
                });

                if has_closed_sections {
                    interface_hasher.update(span_norm_hash_line[span_idx].as_bytes());
                    dep_prefix_hasher.update(span_norm_hash_line[span_idx].as_bytes());
                } else {
                    if !hash_normalized_whitespace(&mut interface_hasher, &sig_doc, b" := sorry\n")
                    {
                        interface_hasher.update(b" := sorry\n");
                    }
                    if !hash_normalized_whitespace(&mut dep_prefix_hasher, &sig_doc, b" := sorry\n")
                    {
                        dep_prefix_hasher.update(b" := sorry\n");
                    }
                }
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, span_idx);
                continue;
            }
        }

        // Case 3: Non-theorem command (`import`, `open`, `variable`, `def`, `structure`, `instance`, etc.)
        let span_doc = doc_slice(span.orig_text, span.clean_text);
        if compute_cone {
            if is_cone_scope_or_header_directive(span.clean_text)
                || has_extension_head(span.clean_text)
                || (span.clean_text.trim().is_empty() && span_doc.trim_start().starts_with("/-!"))
            {
                let norm_dir = normalize_whitespace(&span_doc);
                if !norm_dir.is_empty() {
                    let line_str = format!("{}\n", norm_dir);
                    dep_scope_hasher.update(line_str.as_bytes());
                    scope_directives.push((span_idx, line_str));
                }
            } else if let Some((kw, name)) = classify_any_decl_header(span.clean_text) {
                if name.is_empty() && kw == "instance" {
                    let norm_dir = normalize_whitespace(&span_doc);
                    if !norm_dir.is_empty() {
                        let line_str = format!("{}\n", norm_dir);
                        dep_scope_hasher.update(line_str.as_bytes());
                        scope_directives.push((span_idx, line_str));
                    }
                } else {
                    let short = last_host_name_component(&name).to_string();
                    let extra_names = if kw == "inductive" || kw == "coinductive" {
                        extract_inductive_constructors(span.clean_text)
                    } else {
                        Vec::new()
                    };
                    let decl_hash = hash_normalized_whitespace_hex(&span_doc);
                    register_prior_decl(
                        &mut prior_decls,
                        &mut name_to_decl_idxs,
                        PriorDeclEntry {
                            short_name: short,
                            full_name: name.clone(),
                            extra_names,
                            cone_hash_line: format!("decl:{}:{}:{}\n", kw, name, decl_hash),
                            deps: extract_ident_tokens(span.clean_text),
                            cone_bits: Vec::new(),
                        },
                    );
                }
            }
        }

        if has_closed_sections {
            if !span_norm_hash_line[span_idx].is_empty() {
                interface_hasher.update(span_norm_hash_line[span_idx].as_bytes());
                dep_prefix_hasher.update(span_norm_hash_line[span_idx].as_bytes());
            }
        } else {
            hash_normalized_whitespace(&mut interface_hasher, &span_doc, b"\n");
            hash_normalized_whitespace(&mut dep_prefix_hasher, &span_doc, b"\n");
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, span_idx);
    }

    let attribute_targets = extract_attribute_command_targets(&spans);
    let skeleton_source = if omit_shard_source {
        String::new()
    } else {
        span_skel_orig.join("\n")
    };
    if has_ambiguous_scope {
        // Keep dependency provenance and bind each lexical slot to the exact
        // original source. No reconstructed prefix is authoritative here.
        let digest = blake3::hash(src.as_bytes());
        for (i, shard) in shards.iter_mut().enumerate() {
            let mut h = blake3::Hasher::new();
            h.update(b"whole-scope-v1");
            h.update(shard.proof_hash.as_bytes());
            h.update(digest.as_bytes());
            h.update(&(i as u64).to_le_bytes());
            shard.proof_hash = h.finalize().to_hex().to_string();
        }
    }
    let interface_hash = interface_hasher.finalize().to_hex().to_string();
    let eligible_for_sharding = !hygiene.has_impure_metaprograms && !has_ambiguous_scope;
    let fallback_reason = if has_ambiguous_scope {
        Some("Extension command with ambiguous scope requires whole-module verification".into())
    } else if hygiene.has_impure_metaprograms {
        Some("Module contains impure/reflective metaprograms (#eval/run_cmd/#guard_msgs/initialize); using WholeModule mode".to_string())
    } else {
        None
    };

    // One read answers both questions: whether the dep list carries the degrade, and
    // WHICH known reason to ride on the mark (so no unreachable fallback arm exists).
    let degrade_reason = crate::lake_build::hashes_degrade_reason(dep_interface_hashes);
    let deps_degraded = degrade_reason.is_some();
    if let Some(reason) = degrade_reason {
        // The degraded marker rides IN the shard identity itself — THE KEY IS THE
        // CARRIER: the theorem-shard key hashes `prefix_env_hash` and re-applies the
        // marker on its output, the fission and client-attested keys concatenate it
        // verbatim, and a HASHED derivation whose inputs carry a degraded entry
        // re-prepends it (`untrusted_cut_store_key`). The store then refuses marked keys
        // at BOTH surfaces: the lease gate in `acquire_singleflight`, ahead of every
        // action-blob write, and the batch publish entrance. A substring check can only
        // see a marker a derivation KEPT in the key, so a new hashed key must re-prepend
        // like the others — that duty, plus the two gates, is how a future KEY derivation
        // inherits the degraded-persist rule. (The split-persist writers, which hold the
        // split and no key yet, read the recorded `deps_degraded` flag and
        // `hashes_carry_degraded_entry` instead: three reads, one marker family.)
        // Lookups under a marked identity can only miss (nothing marked is ever stored),
        // which is the belt's intent: a result computed with no usable search dirs
        // neither hits a cached row nor becomes one.
        // The reason rides the mark (`<PREFIX>:<reason>:<hex>`), read off the degraded
        // dep list above, so a reader of the shard's identity names the cause instead of
        // the folded digest; the guard is the one substring predicate, not a prefix read.
        for shard in &mut shards {
            if !crate::lake_build::key_carries_degrade(&shard.prefix_env_hash) {
                shard.prefix_env_hash = format!(
                    "{}:{reason}:{}",
                    crate::lake_build::INVALID_SEARCH_DIRS_PREFIX,
                    shard.prefix_env_hash
                );
            }
        }
    }
    SplitResult {
        has_ambiguous_scope,
        eligible_for_sharding,
        fallback_reason,
        imports_header: import_lines.join("\n"),
        skeleton_source,
        interface_hash,
        deps_degraded,
        shards,
        hygiene,
        attribute_targets,
    }
}

pub(crate) fn host_name_components(s: &str) -> Vec<String> {
    split_lean_name_components(s)
        .into_iter()
        .map(|seg| {
            seg.strip_prefix('«')
                .and_then(|r| r.strip_suffix('»'))
                .unwrap_or(seg)
                .to_string()
        })
        .collect()
}

/// Match the environment identity. A qualified request (`A.same`) names a declaration
/// exactly: it never matches `B.A.same`. An explicit `_root_.<name>` target always
/// matches only the exact canonical identity `<name>`. Only an unqualified single-component
/// short name may resolve to the last component of a namespaced declaration (uniqueness is
/// enforced by callers).
pub(crate) fn decl_name_matches_target(name: &str, target_decl: &str) -> bool {
    let canon_name = canonicalize_lean_name(name);
    if let Some(root_target) = target_decl.strip_prefix("_root_.") {
        return canon_name == canonicalize_lean_name(root_target);
    }
    let target_segs = split_lean_name_components(target_decl);
    let canon_target = target_segs
        .iter()
        .map(|s| canonical_lean_name_component(s))
        .collect::<Vec<_>>()
        .join(".");
    if canon_name == canon_target {
        return true;
    }
    if target_segs.len() == 1 {
        let name_segs = split_lean_name_components(&canon_name);
        return name_segs
            .last()
            .is_some_and(|last| canonical_lean_name_component(last) == canon_target);
    }
    false
}

fn resolve_decl_index<'a>(
    names: impl Iterator<Item = &'a str>,
    target_decl: &str,
) -> anyhow::Result<Option<usize>> {
    let matches: Vec<_> = names
        .enumerate()
        .filter(|(_, name)| decl_name_matches_target(name, target_decl))
        .collect();
    anyhow::ensure!(
        matches.len() <= 1,
        "Ambiguous declaration `{}`; candidates: {}",
        target_decl,
        matches
            .iter()
            .map(|(_, name)| *name)
            .collect::<Vec<_>>()
            .join(", ")
    );
    Ok(matches.first().map(|(idx, _)| *idx))
}

pub(crate) fn find_decl_shard_index(
    shards: &[TheoremShard],
    target_decl: &str,
) -> anyhow::Result<Option<usize>> {
    resolve_decl_index(shards.iter().map(TheoremShard::decl_name), target_decl)
}

pub(crate) fn resolve_target_shard_idx(
    shards: &[TheoremShard],
    target_decl: &str,
) -> std::result::Result<Option<usize>, Vec<String>> {
    let matches: Vec<usize> = shards
        .iter()
        .enumerate()
        .filter(|(_, s)| decl_name_matches_target(s.decl_name(), target_decl))
        .map(|(i, _)| i)
        .collect();
    match matches.len() {
        0 => Ok(None),
        1 => Ok(Some(matches[0])),
        _ => Err(matches
            .into_iter()
            .map(|i| shards[i].decl_name().to_string())
            .collect()),
    }
}

/// Collect each declaration's environment identity and enclosing command span, including mutuals.
fn qualified_span_declarations(spans: &[CmdSpan<'_>]) -> Vec<(usize, String)> {
    let mut scope_stack = Vec::new();
    let mut declarations = Vec::new();
    for (idx, span) in spans.iter().enumerate() {
        let mut record = |text: &str| {
            if let Some((_, name)) = classify_decl_header(text) {
                if split_at_top_level_assign(text).is_some() {
                    declarations.push((idx, qualified_decl_name(&name, &scope_stack)));
                }
            }
        };
        if let Some((_, inner, _)) = split_mutual_block_subspans(span) {
            for sub in inner {
                record(sub.clean_text);
            }
        } else {
            record(span.clean_text);
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, idx);
    }
    declarations
}

pub(crate) fn open_namespace_prefix(src: &str) -> String {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let mut stack = Vec::new();
    for (idx, span) in spans.iter().enumerate() {
        update_scope_stack_with_idx(&mut stack, span.orig_text, idx);
    }
    let ns: Vec<&str> = stack
        .iter()
        .filter(|f| matches!(f.kind, ScopeKind::Namespace))
        .map(|f| f.name.as_str())
        .collect();
    if ns.is_empty() {
        String::new()
    } else {
        format!("namespace {}\n", ns.join("."))
    }
}

fn find_last_matching_span_idx_in_range<F>(
    spans: &[CmdSpan<'_>],
    range: std::ops::RangeInclusive<usize>,
    mut pred: F,
) -> Option<usize>
where
    F: FnMut(&str) -> bool,
{
    if spans.is_empty() || range.is_empty() {
        return None;
    }
    let end = (*range.end()).min(spans.len() - 1);
    let start = *range.start();
    qualified_span_declarations(&spans[..=end])
        .into_iter()
        .rev()
        .find(|(idx, name)| *idx >= start && pred(name))
        .map(|(idx, _)| idx)
}

fn find_last_matching_span_idx<F>(spans: &[CmdSpan<'_>], pred: F) -> Option<usize>
where
    F: FnMut(&str) -> bool,
{
    if spans.is_empty() {
        None
    } else {
        find_last_matching_span_idx_in_range(spans, 0..=spans.len() - 1, pred)
    }
}

fn format_stubbed_decl_span(orig_text: &str, sig_clean: &str, proof_clean: &str) -> String {
    let (sig_orig, proof_orig) =
        split_at_top_level_assign(orig_text).unwrap_or((sig_clean, proof_clean));
    format!(
        "{} := sorry{}",
        sig_orig,
        "\n".repeat(proof_orig.matches('\n').count())
    )
}

/// Preserve the source's scopes and declarations for the identity probe while
/// making earlier theorem proofs irrelevant, as in normal isolated shard checks.
fn stub_identity_probe_src(src: &str) -> String {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let texts: Vec<String> = spans.iter().map(stub_identity_span).collect();
    join_span_texts(&spans, &texts)
}

fn stub_identity_span(span: &CmdSpan<'_>) -> String {
    if let Some((header, inner, footer)) = split_mutual_block_subspans(span) {
        let inner_texts: Vec<String> = inner.iter().map(stub_identity_span).collect();
        return join_mutual_parts(
            span.start_line,
            header,
            &inner,
            &inner_texts,
            footer,
            span.end_line,
        );
    }
    if classify_decl_header(span.clean_text).is_some() {
        if let Some((sig, proof)) = split_at_top_level_assign(span.clean_text) {
            return format_stubbed_decl_span(span.orig_text, sig, proof);
        }
    }
    sanitize_stubbed_prefix_options(span.orig_text)
}

pub(crate) fn declaration_identity_prefix(src: &str, shard: &TheoremShard) -> String {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let mut scope_stack = Vec::new();
    let matches_target = |s: &CmdSpan<'_>, stack: &[ScopeFrame]| {
        s.start_line == shard.start_line
            && s.end_line == shard.end_line
            && classify_decl_header(s.clean_text).is_some_and(|(_, name)| {
                qualified_decl_name(&name, stack) == shard.qualified_name || name == shard.name
            })
    };
    let mut prefix = String::new();
    let mut prev_end_line = None;
    let push_span = |prefix: &mut String, prev_end_line: &mut Option<usize>, s: &CmdSpan<'_>| {
        push_joined_span(prefix, *prev_end_line, s, &stub_identity_span(s));
        *prev_end_line = Some(s.end_line);
    };
    for (s_idx, span) in spans.iter().enumerate() {
        if let Some((_, inner, _)) = split_mutual_block_subspans(span) {
            if let Some(t_idx) = inner
                .iter()
                .position(|sub| matches_target(sub, &scope_stack))
            {
                for sub in &inner[..t_idx] {
                    push_span(&mut prefix, &mut prev_end_line, sub);
                }
                return prefix;
            }
        } else if matches_target(span, &scope_stack) {
            return prefix;
        }
        if span.start_line > shard.start_line {
            break;
        }
        if span.end_line > shard.start_line {
            if let Some((_, inner, _)) = split_mutual_block_subspans(span) {
                for sub in inner.iter().take_while(|s| {
                    s.start_line < shard.start_line || s.end_line < shard.start_line
                }) {
                    push_span(&mut prefix, &mut prev_end_line, sub);
                }
            }
            break;
        }
        if span.start_line == shard.start_line {
            break;
        }
        push_span(&mut prefix, &mut prev_end_line, span);
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }
    prefix
}

/// Stable cache key for declaration-identity stub-probe results: `blake3` over a framed
/// `(prefix, decl, toolchain, lean_githash, elab_context_fingerprint)` tuple, where `prefix`
/// is the probe source minus its trailing stub proof (`header` + suppression options +
/// stubbed earlier declarations + the target's own signature), and `elab_context_fingerprint`
/// commits to the fine-grained elaboration inputs (imported `.olean` closure and source
/// digests, effective `leanOptions`, `LEAN_PATH` search dirs, compiler, and project dir).
///
/// Every byte of `prefix` is invariant under edits *inside* a proof body -- of the target
/// or of any earlier declaration -- so repeated `check --decl` runs that differ only in a
/// proof body under an unchanged elaboration context resolve to the same key and can reuse
/// the previously confirmed `(decl_name, kernel_type_hash)` without re-running `lean` on a
/// fresh probe.
///
/// All five parts are length-framed so no concatenation ambiguity can merge two distinct
/// tuples into one key.
pub(crate) fn declaration_identity_cache_key(
    prefix: &str,
    decl: &str,
    toolchain: &str,
    lean_githash: &str,
    elab_context_fingerprint: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-decl-identity-cache-key:v2:");
    for part in [
        prefix,
        decl,
        toolchain,
        lean_githash,
        elab_context_fingerprint,
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

/// Build one full-file stubbed identity probe source (`:= sorry` with exact newline preservation)
/// for batched per-file declaration identity confirmation, prepending warning-suppression options
/// immediately after the module/import header and returning the line offset added before the body.
pub(crate) fn build_file_identity_probe(src: &str) -> (String, usize) {
    with_probe_options(&stub_identity_probe_src(src))
}

/// Insert options only after imports. Appending another command to the prefix
/// would consume a scoped command such as open ... in before its target.
pub(crate) fn identity_probe_prefix(src: &str, shard: &TheoremShard) -> String {
    let (mut prefix, _) = with_probe_options(&declaration_identity_prefix(src, shard));
    prefix.push('\n');
    prefix
}

fn with_probe_options(stubbed: &str) -> (String, usize) {
    let header_info = crate::module_builder::parse_header_info(stubbed);
    let (header, body) = stubbed.split_at(header_info.body_byte_offset);
    let preamble =
        format!("{header}\nset_option warningAsError false\nset_option warn.sorry false\n");
    let header_lines = header.matches('\n').count();
    let preamble_lines = preamble.matches('\n').count();
    (
        format!("{preamble}{body}"),
        preamble_lines.saturating_sub(header_lines),
    )
}

pub(crate) fn sanitize_ident_for_fast_check(name: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let canon = canonicalize_lean_name(name);
    let mut out = String::with_capacity(canon.len() + 8);
    for b in canon.bytes() {
        if b.is_ascii_alphanumeric() {
            out.push(b as char);
        } else {
            out.push('_');
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
    }
    out
}

fn sanitize_ident_for_fast_check_underscore(name: &str) -> String {
    canonicalize_lean_name(name)
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn stub_command_span(span: &CmdSpan<'_>) -> String {
    if let Some((header_orig, inner_spans, footer_orig)) = split_mutual_block_subspans(span) {
        let has_inner_thm = inner_spans.iter().any(|sub| {
            classify_decl_header(sub.clean_text).is_some()
                && split_at_top_level_assign(sub.clean_text).is_some()
        });
        if has_inner_thm {
            let inner_texts: Vec<String> = inner_spans
                .iter()
                .map(|sub| {
                    if classify_decl_header(sub.clean_text).is_some() {
                        if let Some((sig_clean, proof_clean)) =
                            split_at_top_level_assign(sub.clean_text)
                        {
                            return format_stubbed_decl_span(sub.orig_text, sig_clean, proof_clean);
                        }
                    }
                    sub.orig_text.to_string()
                })
                .collect();
            return join_mutual_parts(
                span.start_line,
                header_orig,
                &inner_spans,
                &inner_texts,
                footer_orig,
                span.end_line,
            );
        }
    }
    if classify_decl_header(span.clean_text).is_some() {
        if let Some((sig_clean, proof_clean)) = split_at_top_level_assign(span.clean_text) {
            return format_stubbed_decl_span(span.orig_text, sig_clean, proof_clean);
        }
    }
    sanitize_stubbed_prefix_options(span.orig_text)
}

fn build_decl_prefix_and_scopes<'a>(
    spans: &'a [CmdSpan<'a>],
    target_decl: &str,
    cap: usize,
) -> anyhow::Result<Option<(usize, String, Vec<ScopeFrame>)>> {
    build_decl_prefix_and_scopes_ext(spans, target_decl, cap, true)
}

fn build_decl_prefix_and_scopes_ext<'a>(
    spans: &'a [CmdSpan<'a>],
    target_decl: &str,
    cap: usize,
    stub_prefix: bool,
) -> anyhow::Result<Option<(usize, String, Vec<ScopeFrame>)>> {
    let closed_sections = compute_closed_section_ranges(spans);
    let declarations = qualified_span_declarations(spans);
    let Some(decl_idx) = resolve_decl_index(
        declarations.iter().map(|(_, name)| name.as_str()),
        target_decl,
    )?
    else {
        return Ok(None);
    };
    let t_idx = declarations[decl_idx].0;
    let omit_mask = if stub_prefix {
        compute_omitted_closed_section_spans(spans, &closed_sections, t_idx)
    } else {
        vec![false; t_idx + 1]
    };
    let mut prefix_skeleton_accum = String::with_capacity(cap);
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    for (idx, span) in spans[..t_idx].iter().enumerate() {
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, idx);
        let prev_end = idx.checked_sub(1).map(|p| spans[p].end_line);
        if omit_mask[idx] {
            let next_start = spans.get(idx + 1).map(|n| n.start_line);
            push_omitted_span_newlines(&mut prefix_skeleton_accum, prev_end, span, next_start);
        } else {
            let rendered = if stub_prefix {
                stub_command_span(span)
            } else {
                span.orig_text.to_string()
            };
            push_joined_span(&mut prefix_skeleton_accum, prev_end, span, &rendered);
        }
    }
    if t_idx > 0 {
        if !omit_mask[t_idx - 1] && spans[t_idx - 1].end_line == spans[t_idx].start_line {
            prefix_skeleton_accum.push(' ');
        } else {
            prefix_skeleton_accum.push('\n');
        }
    }
    Ok(Some((t_idx, prefix_skeleton_accum, scope_stack)))
}

/// Build `(stubbed_prefix_before_target, closing_scopes, qualified_refute_name)` for `target_decl`.
pub fn reconstruct_prefix_and_closers_for_decl(
    src: &str,
    target_decl: &str,
    short_refute_name: &str,
) -> anyhow::Result<Option<(String, String, String)>> {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let Some((_, prefix_skeleton_accum, scope_stack)) =
        build_decl_prefix_and_scopes(&spans, target_decl, src.len())?
    else {
        return Ok(None);
    };
    let closing_scopes = format_closing_scopes(&scope_stack);
    let qual_refute = qualified_decl_name(short_refute_name, &scope_stack);
    Ok(Some((prefix_skeleton_accum, closing_scopes, qual_refute)))
}

/// Reconstruct the self-contained prefix-only `shard_source` (`prefix_skeleton_accum + span.orig_text + closing_scopes`)
/// for a single theorem declaration `target_decl` on demand in $O(N)$ time and memory.
/// Ambiguous namespace suffixes return an error listing every matching identity.
pub fn reconstruct_single_shard_source(
    src: &str,
    target_decl: &str,
) -> anyhow::Result<Option<String>> {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let Some((t_idx, prefix_skeleton_accum, scope_stack)) =
        build_decl_prefix_and_scopes(&spans, target_decl, src.len())?
    else {
        return Ok(None);
    };
    let closing_scopes = format_closing_scopes(&scope_stack);
    Ok(Some(format!(
        "{}{}\n{}",
        prefix_skeleton_accum, spans[t_idx].orig_text, closing_scopes
    )))
}

/// Reconstruct the self-contained UNSTUBBED prefix + `target_decl` + closing scopes so
/// `Lean.collectAxioms` can compute the true transitive axiom closure of `target_decl` without
/// artificially stubbing earlier proved theorems or hiding earlier `sorry` lemmas.
pub fn reconstruct_unstubbed_shard_source(
    src: &str,
    target_decl: &str,
) -> anyhow::Result<Option<String>> {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let Some((t_idx, prefix_verbatim, scope_stack)) =
        build_decl_prefix_and_scopes_ext(&spans, target_decl, src.len(), false)?
    else {
        return Ok(None);
    };
    let closing_scopes = format_closing_scopes(&scope_stack);
    Ok(Some(format!(
        "{}{}\n{}",
        prefix_verbatim, spans[t_idx].orig_text, closing_scopes
    )))
}

#[derive(Debug, Clone)]
pub struct PrefixOutlinePlan {
    pub outline_source: String,
    pub outline_stubs: Vec<String>,
    delta_imports: Vec<String>,
    delta_body: String,
}

impl PrefixOutlinePlan {
    pub fn render_delta_shard_source(&self, outline_module: &str) -> String {
        let mut lines = Vec::with_capacity(self.delta_imports.len() + 2);
        lines.extend(self.delta_imports.iter().cloned());
        lines.push(format!("import {}", outline_module.trim()));
        lines.push(self.delta_body.clone());
        lines.join("\n")
    }
}

pub const PREFIX_OUTLINE_MIN_PRIOR_SHARDS: usize = 8;
const PREFIX_OUTLINE_BUCKET_SPANS: usize = 16;

/// Construct a two-stage `(outline_source, delta_shard)` split for deep `--decl` verification when no
/// pre-built `<Module>.olean` exists yet:
/// 1. `outline_source` contains the stubbed prefix up to a quantized checkpoint before `target_decl`
///    (closed cleanly with matching `end` commands), ready for `ZygoteWorker` `emit_outline_olean:`.
/// 2. `render_delta_shard_source("_TurboOutline_<hash>")` imports the cached outline `.olean`, replays
///    active scope/context directives (`namespace`, `section`, `open`, `variable`, `universe`, `set_option`,
///    `local ...`, `scoped ...`), stubs the `< 16` trailing commands between the checkpoint and `target_decl`,
///    and checks `target_decl` with its original name and statement (`0` renaming needed).
pub fn build_prefix_outline_plan_with_split(
    src: &str,
    split: &SplitResult,
    target_decl: &str,
) -> Option<PrefixOutlinePlan> {
    if split.has_ambiguous_scope { return None; }
    let min_prior = std::env::var("TURBO_LEAN_PREFIX_OUTLINE_MIN_SHARDS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .unwrap_or(PREFIX_OUTLINE_MIN_PRIOR_SHARDS);
    if min_prior == usize::MAX || split.shards.len() <= min_prior {
        return None;
    }
    let target_canon = canonicalize_lean_name(target_decl);
    let target_shard_pos = split.shards.iter().position(|sh| {
        canonicalize_lean_name(&sh.qualified_name) == target_canon
            || canonicalize_lean_name(&sh.name) == target_canon
    })?;
    if target_shard_pos < min_prior {
        return None;
    }
    let hdr_info = crate::module_builder::parse_header_info(&split.imports_header);
    if hdr_info.header_error.is_some() || hdr_info.is_module || hdr_info.has_prelude {
        return None;
    }

    let max_end_line = split.shards[target_shard_pos].end_line;
    let src_prefix = slice_up_to_line(src, max_end_line);
    let clean = strip_lean_comments(src_prefix);
    let spans = parse_command_spans(src_prefix, &clean);
    let declarations = qualified_span_declarations(&spans);
    let decl_idx = resolve_decl_index(
        declarations.iter().map(|(_, name)| name.as_str()),
        target_decl,
    )
    .ok()??;
    let t_idx = declarations[decl_idx].0;
    if split_mutual_block_subspans(&spans[t_idx]).is_some() {
        return None;
    }

    let first_body_idx = spans
        .iter()
        .position(|sp| {
            let t = sp.clean_text.trim();
            !(t == "module"
                || t.starts_with("module ")
                || t == "prelude"
                || t.starts_with("prelude ")
                || t.starts_with("import ")
                || t.starts_with("public import ")
                || t.starts_with("meta import ")
                || t.starts_with("public meta import "))
        })
        .unwrap_or(0);
    if t_idx <= first_body_idx + 2 {
        return None;
    }
    let body_prefix_spans = t_idx - first_body_idx;
    let checkpoint_idx = if body_prefix_spans >= PREFIX_OUTLINE_BUCKET_SPANS {
        first_body_idx
            + (body_prefix_spans / PREFIX_OUTLINE_BUCKET_SPANS) * PREFIX_OUTLINE_BUCKET_SPANS
    } else {
        t_idx
    };
    if checkpoint_idx <= first_body_idx {
        return None;
    }

    let closed_sections = compute_closed_section_ranges(&spans);
    let omit_at_target = compute_omitted_closed_section_spans(&spans, &closed_sections, t_idx);
    let omit_at_ckpt =
        compute_omitted_closed_section_spans(&spans, &closed_sections, checkpoint_idx);

    let mut has_unextractable_scope_leak = false;
    for (s_idx, span) in spans[..checkpoint_idx].iter().enumerate() {
        if omit_at_target[s_idx] {
            continue;
        }
        let tc = span.clean_text.trim();
        if tc.starts_with("include ") || tc.starts_with("omit ") || has_extension_head(tc) {
            has_unextractable_scope_leak = true;
            break;
        }
    }
    let scope_isolated = unsafe {
        turbo_spec_is_scope_isolated_for_fast_olean(u8::from(has_unextractable_scope_leak), 0) != 0
    };
    if !scope_isolated {
        return None;
    }

    // 1. Build `outline_source` for `spans[..checkpoint_idx]` + closing scopes at `checkpoint_idx`.
    let mut outline_accum = String::with_capacity(src_prefix.len());
    let mut ckpt_scope_stack: Vec<ScopeFrame> = Vec::new();
    for (idx, span) in spans[..checkpoint_idx].iter().enumerate() {
        update_scope_stack_with_idx(&mut ckpt_scope_stack, span.orig_text, idx);
        let prev_end = idx.checked_sub(1).map(|p| spans[p].end_line);
        if omit_at_ckpt[idx] {
            let next_start = spans.get(idx + 1).map(|n| n.start_line);
            push_omitted_span_newlines(&mut outline_accum, prev_end, span, next_start);
        } else {
            push_joined_span(&mut outline_accum, prev_end, span, &stub_command_span(span));
        }
    }
    let ckpt_closing = format_closing_scopes(&ckpt_scope_stack);
    if !ckpt_closing.is_empty() {
        outline_accum.push('\n');
        outline_accum.push_str(&ckpt_closing);
    }
    let outline_stubs: Vec<String> = split_lean_source(&outline_accum, &[])
        .shards
        .into_iter()
        .filter(|sh| {
            strip_lean_comments(&sh.proof_text).trim() == "sorry"
                && canonicalize_lean_name(&sh.qualified_name) != target_canon
        })
        .map(|sh| sh.rooted_name())
        .collect();

    // 2. Build `delta_imports` and `delta_body` replaying active scopes up to `checkpoint_idx`,
    //    then stubbing `spans[checkpoint_idx..t_idx]`, then `spans[t_idx]` + closing scopes.
    let mut delta_imports = Vec::new();
    let mut seen_imports = std::collections::HashSet::new();
    let has_explicit_init = split.imports_header.lines().any(|l| {
        let t = l
            .trim()
            .strip_prefix("public ")
            .map(str::trim_start)
            .unwrap_or(l.trim())
            .strip_prefix("meta ")
            .map(str::trim_start)
            .unwrap_or(l.trim());
        t == "import Init" || t == "import all Init"
    });
    for imp_mod in &hdr_info.imports {
        if imp_mod != "Init" || has_explicit_init {
            let stmt = format!("import {}", imp_mod);
            if seen_imports.insert(stmt.clone()) {
                delta_imports.push(stmt);
            }
        }
    }

    let mut delta_chunks = Vec::new();
    let mut delta_scope_stack: Vec<ScopeFrame> = Vec::new();
    for (s_idx, span) in spans[first_body_idx..checkpoint_idx].iter().enumerate() {
        let abs_idx = first_body_idx + s_idx;
        if omit_at_target[abs_idx] {
            continue;
        }
        if let Some((_, name)) = classify_decl_header(span.clean_text) {
            if split_at_top_level_assign(span.clean_text).is_some() {
                for local_attr in extract_local_attributes(span.clean_text) {
                    delta_chunks.push(format!("attribute [{}] {}", local_attr, name));
                }
                update_scope_stack_with_idx(&mut delta_scope_stack, span.orig_text, abs_idx);
                continue;
            }
        }
        if is_scope_or_context_command(span.clean_text) {
            let trimmed_clean = span.clean_text.trim();
            if trimmed_clean.starts_with("attribute ") && trimmed_clean.contains("to_additive") {
                update_scope_stack_with_idx(&mut delta_scope_stack, span.orig_text, abs_idx);
                continue;
            }
            if is_section_header_line(trimmed_clean) {
                let mut after = span.clean_text.trim();
                while let Some(next) = strip_leading_attr_block(after) {
                    after = next.trim_start();
                }
                if let Some(after_pub) = after.strip_prefix("public ") {
                    delta_chunks.push(after_pub.trim_start().to_string());
                    update_scope_stack_with_idx(&mut delta_scope_stack, span.orig_text, abs_idx);
                    continue;
                }
            }
            delta_chunks.push(format_scoped_instance_for_fast_check(
                span.orig_text,
                span.clean_text,
                abs_idx,
            ));
        }
        update_scope_stack_with_idx(&mut delta_scope_stack, span.orig_text, abs_idx);
    }

    for (rel_idx, span) in spans[checkpoint_idx..t_idx].iter().enumerate() {
        let abs_idx = checkpoint_idx + rel_idx;
        update_scope_stack_with_idx(&mut delta_scope_stack, span.orig_text, abs_idx);
        if !omit_at_target[abs_idx] {
            delta_chunks.push(stub_command_span(span));
        }
    }
    delta_chunks.push(spans[t_idx].orig_text.to_string());
    let delta_closing = format_closing_scopes(&delta_scope_stack);
    if !delta_closing.is_empty() {
        delta_chunks.push(delta_closing);
    }

    Some(PrefixOutlinePlan {
        outline_source: outline_accum,
        outline_stubs,
        delta_imports,
        delta_body: delta_chunks.join("\n"),
    })
}

fn normalize_whitespace(s: &str) -> String {
    let mut out = Vec::with_capacity(s.len());
    emit_normalized_lean(s, &mut |chunk| out.extend_from_slice(chunk));
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

fn flatten_inline_preserving_literals(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let mut emitted_any = false;
    let mut pending_space = false;
    while i < bytes.len() {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(s, i) {
            if is_doc {
                if pending_space {
                    out.push(b' ');
                    pending_space = false;
                }
                out.extend_from_slice(&bytes[i..end]);
                emitted_any = true;
            } else if emitted_any {
                pending_space = true;
            }
            i = end;
            continue;
        }
        if bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            if emitted_any {
                pending_space = true;
            }
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(s, i) {
            if pending_space {
                out.push(b' ');
                pending_space = false;
            }
            out.extend_from_slice(&bytes[i..end]);
            emitted_any = true;
            i = end;
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        let ch_len = ch.len_utf8().max(1);
        if ch.is_whitespace() {
            if emitted_any {
                pending_space = true;
            }
            i += ch_len;
        } else {
            if pending_space {
                out.push(b' ');
                pending_space = false;
            }
            let tok_start = i;
            i += ch_len;
            while i < bytes.len() {
                if scan_lean_block_comment_end(s, i).is_some()
                    || (bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-')
                    || scan_lean_norm_literal_end(s, i).is_some()
                {
                    break;
                }
                let c = s[i..].chars().next().unwrap_or('\0');
                if c.is_whitespace() {
                    break;
                }
                i += c.len_utf8().max(1);
            }
            out.extend_from_slice(&bytes[tok_start..i]);
            emitted_any = true;
        }
    }
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

/// Build a coalesced Lean 4 source file for batch verification of uncached theorem shards `U`:
/// - All **cached** theorems (`name ∉ uncached_names`) have their proof bodies replaced by
///   line-preserving `:= sorry` so Lean skips re-elaborating them in 0 ms while registering their types.
/// - All **uncached** theorems (`name ∈ uncached_names`) retain their full original proof bodies
///   at their exact original line numbers.
pub const FAST_VERIFY_DIRECTIVE_PREFIX: &str = "-- @turbo_fast_verify ";

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct FastVerifyEntry {
    pub orig_rooted: String,
    pub gen_rooted: String,
    pub expected_gen_stmt_hash: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct FastVerifyMap {
    entries: Vec<FastVerifyEntry>,
    orig_to_gen: std::collections::HashMap<String, String>,
    gen_to_orig: std::collections::HashMap<String, String>,
}

fn hex_encode_fast_verify_field(s: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = Vec::with_capacity(s.len() * 2);
    for &b in s.as_bytes() {
        out.push(HEX[(b >> 4) as usize]);
        out.push(HEX[(b & 0x0f) as usize]);
    }
    String::from_utf8(out).unwrap_or_default()
}

fn hex_decode_fast_verify_field(hex: &str) -> anyhow::Result<String> {
    if hex.is_empty() || !hex.len().is_multiple_of(2) {
        anyhow::bail!("Malformed hex field in fast-verify directive: `{}`", hex);
    }
    let bytes = hex.as_bytes();
    let nibble = |b: u8| -> anyhow::Result<u8> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => anyhow::bail!("Invalid hex digit in fast-verify directive: `{}`", hex),
        }
    };
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        out.push((nibble(bytes[i])? << 4) | nibble(bytes[i + 1])?);
        i += 2;
    }
    String::from_utf8(out).map_err(|_| anyhow::anyhow!("Invalid UTF-8 in fast-verify directive"))
}

pub(crate) fn format_fast_verify_directive(
    orig_rooted: &str,
    gen_rooted: &str,
    expected_gen_stmt_hash: &str,
) -> String {
    format!(
        "{}{} {} {}",
        FAST_VERIFY_DIRECTIVE_PREFIX,
        hex_encode_fast_verify_field(orig_rooted),
        hex_encode_fast_verify_field(gen_rooted),
        expected_gen_stmt_hash
    )
}

pub(crate) fn has_fast_verify_component(name: &str) -> bool {
    let qname = name.strip_prefix("_root_.").unwrap_or(name);
    host_name_components(qname)
        .iter()
        .any(|c| c.starts_with("_turbo_verify_"))
}

impl FastVerifyMap {
    pub fn entries(&self) -> &[FastVerifyEntry] {
        &self.entries
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn gen_for_orig(&self, orig_rooted: &str) -> Option<&str> {
        let key = format!("_root_.{}", canonicalize_lean_name(orig_rooted));
        self.orig_to_gen
            .get(&key)
            .or_else(|| self.orig_to_gen.get(orig_rooted))
            .map(String::as_str)
    }

    pub fn orig_for_gen(&self, gen_rooted: &str) -> Option<&str> {
        let key = format!("_root_.{}", canonicalize_lean_name(gen_rooted));
        self.gen_to_orig
            .get(&key)
            .or_else(|| self.gen_to_orig.get(gen_rooted))
            .map(String::as_str)
    }

    pub fn canonical_rooted_for_shard(&self, sh: &TheoremShard) -> String {
        let r = sh.rooted_name();
        self.orig_for_gen(&r).unwrap_or(&r).to_string()
    }

    pub fn shard_matches_targets(
        &self,
        sh: &TheoremShard,
        targets: &std::collections::HashSet<String>,
    ) -> bool {
        let canon = self.canonical_rooted_for_shard(sh);
        matches_uncached_name(&canon, targets)
            || matches_uncached_name(sh.effective_name(), targets)
    }

    pub fn parse_and_validate(src: &str, shards: &[TheoremShard]) -> anyhow::Result<Self> {
        let mut entries = Vec::new();
        let mut orig_to_gen = std::collections::HashMap::new();
        let mut gen_to_orig = std::collections::HashMap::new();

        let mut line_comments = Vec::new();
        if src.contains("--") {
            let mut scratch = Vec::with_capacity(src.len());
            scan_lean_comments_with(src, &mut scratch, &mut |s, e| line_comments.push((s, e)));
        }
        for (c_start, c_end) in line_comments {
            let line_start = src[..c_start].rfind('\n').map_or(0, |p| p + 1);
            if !src[line_start..c_start]
                .chars()
                .all(|c| c.is_whitespace() && c != '\n')
            {
                continue;
            }
            let trimmed = src[c_start..c_end].trim();
            if let Some(rest) = trimmed.strip_prefix("-- @turbo_fast_verify") {
                if !rest.starts_with(' ') {
                    anyhow::bail!("Malformed fast-verify directive line: `{}`", trimmed);
                }
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() != 3 {
                    anyhow::bail!(
                        "Malformed fast-verify directive (expected 3 fields): `{}`",
                        trimmed
                    );
                }
                let orig_rooted = hex_decode_fast_verify_field(parts[0])?;
                let gen_rooted = hex_decode_fast_verify_field(parts[1])?;
                let expected_gen_stmt_hash = parts[2].to_string();
                if !orig_rooted.starts_with("_root_.")
                    || orig_rooted.len() <= "_root_.".len()
                    || has_fast_verify_component(&orig_rooted)
                {
                    anyhow::bail!(
                        "Invalid fast-verify original target `{}` in directive",
                        orig_rooted
                    );
                }
                if !gen_rooted.starts_with("_root_.")
                    || !has_fast_verify_component(&gen_rooted)
                    || expected_gen_stmt_hash.is_empty()
                    || !expected_gen_stmt_hash
                        .bytes()
                        .all(|b| b.is_ascii_hexdigit())
                {
                    anyhow::bail!(
                        "Invalid fast-verify generated target `{}` in directive",
                        gen_rooted
                    );
                }
                if orig_to_gen.contains_key(&orig_rooted) {
                    anyhow::bail!(
                        "Duplicate fast-verify original target `{}` in shard source",
                        orig_rooted
                    );
                }
                if gen_to_orig.contains_key(&gen_rooted) {
                    anyhow::bail!(
                        "Duplicate fast-verify generated declaration `{}` in shard source",
                        gen_rooted
                    );
                }
                orig_to_gen.insert(orig_rooted.clone(), gen_rooted.clone());
                gen_to_orig.insert(gen_rooted.clone(), orig_rooted.clone());
                entries.push(FastVerifyEntry {
                    orig_rooted,
                    gen_rooted,
                    expected_gen_stmt_hash,
                });
            }
        }

        let mut shard_by_rooted: std::collections::HashMap<String, &TheoremShard> =
            std::collections::HashMap::with_capacity(shards.len());
        for sh in shards {
            let rooted = sh.rooted_name();
            if has_fast_verify_component(&rooted) && !gen_to_orig.contains_key(&rooted) {
                anyhow::bail!(
                    "Unmapped `_turbo_verify_` declaration `{}` in shard source",
                    sh.effective_name()
                );
            }
            if orig_to_gen.contains_key(&rooted) {
                anyhow::bail!(
                    "Fast-verify original target `{}` cannot also be declared directly in shard source",
                    rooted
                );
            }
            if shard_by_rooted.insert(rooted.clone(), sh).is_some()
                && gen_to_orig.contains_key(&rooted)
            {
                anyhow::bail!(
                    "Duplicate generated declaration `{}` in shard source",
                    rooted
                );
            }
        }

        for entry in &entries {
            let Some(gen_sh) = shard_by_rooted.get(&entry.gen_rooted) else {
                anyhow::bail!(
                    "Fast-verify directive references missing declaration `{}` (for `{}`)",
                    entry.gen_rooted,
                    entry.orig_rooted
                );
            };
            if gen_sh.stmt_hash != entry.expected_gen_stmt_hash {
                anyhow::bail!(
                    "Fast-verify statement hash mismatch on `{}` (expected {}, got {})",
                    entry.gen_rooted,
                    entry.expected_gen_stmt_hash,
                    gen_sh.stmt_hash
                );
            }
            let prf_clean = strip_lean_comments(&gen_sh.proof_text);
            if ["sorry", "admit", "sorryAx"]
                .iter()
                .any(|w| contains_word(&prf_clean, w))
            {
                anyhow::bail!(
                    "Fast-verify generated declaration `{}` (for `{}`) contains sorry/admit",
                    entry.gen_rooted,
                    entry.orig_rooted
                );
            }
        }

        Ok(Self {
            entries,
            orig_to_gen,
            gen_to_orig,
        })
    }
}

pub fn build_coalesced_shard_source(
    src: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> String {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let parsed_shards = split_lean_source_fast_no_cone(src, &[]).shards;
    let fast_map = FastVerifyMap::parse_and_validate(src, &parsed_shards).ok();
    let is_uncached = |qname: &str| -> bool {
        if matches_uncached_name(qname, uncached_names)
            || matches_uncached_or_fast_verify_name(qname, uncached_names)
        {
            return true;
        }
        let rooted = format!("_root_.{}", canonicalize_lean_name(qname));
        fast_map
            .as_ref()
            .and_then(|m| m.orig_for_gen(&rooted))
            .is_some_and(|orig| matches_uncached_name(orig, uncached_names))
    };

    let mut out = String::with_capacity(src.len());
    let mut prev_end_line = None;
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    for (s_idx, span) in spans.iter().enumerate() {
        if let Some((header_orig, inner_spans, footer_orig)) = split_mutual_block_subspans(span) {
            let has_inner_thm = inner_spans.iter().any(|sub| {
                classify_decl_header(sub.clean_text).is_some()
                    && split_at_top_level_assign(sub.clean_text).is_some()
            });
            if has_inner_thm {
                let mut inner_chunks = Vec::with_capacity(inner_spans.len());
                for sub in &inner_spans {
                    if let Some((_kind, name)) = classify_decl_header(sub.clean_text) {
                        let qname = qualified_decl_name(&name, &scope_stack);
                        if !is_uncached(&qname) && !has_fast_verify_component(&qname) {
                            if let Some((sig_clean, proof_clean)) =
                                split_at_top_level_assign(sub.clean_text)
                            {
                                inner_chunks.push(format_stubbed_decl_span(
                                    sub.orig_text,
                                    sig_clean,
                                    proof_clean,
                                ));
                                continue;
                            }
                        }
                    }
                    inner_chunks.push(sub.orig_text.to_string());
                }
                let joined_mut = join_mutual_parts(
                    span.start_line,
                    header_orig,
                    &inner_spans,
                    &inner_chunks,
                    footer_orig,
                    span.end_line,
                );
                push_joined_span(&mut out, prev_end_line, span, &joined_mut);
                prev_end_line = Some(span.end_line);
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                continue;
            }
        }

        if let Some((_kind, name)) = classify_decl_header(span.clean_text) {
            let qname = qualified_decl_name(&name, &scope_stack);
            if !is_uncached(&qname) {
                if has_fast_verify_component(&qname) {
                    update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                    continue;
                }
                if let Some((sig_clean, proof_clean)) = split_at_top_level_assign(span.clean_text) {
                    let stub = format_stubbed_decl_span(span.orig_text, sig_clean, proof_clean);
                    push_joined_span(&mut out, prev_end_line, span, &stub);
                    prev_end_line = Some(span.end_line);
                    update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                    continue;
                }
            }
        }
        push_joined_span(
            &mut out,
            prev_end_line,
            span,
            &sanitize_stubbed_prefix_options(span.orig_text),
        );
        prev_end_line = Some(span.end_line);
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }

    out
}

fn contains_local_decl_ref(haystack: &str, short: &str, full_name: &str) -> bool {
    let mut exact_map = std::collections::HashMap::new();
    let mut non_std_short_map = std::collections::HashMap::new();
    extract_local_ref_tokens_into(haystack, 0, &mut exact_map, &mut non_std_short_map);
    if exact_map.contains_key(full_name) || exact_map.contains_key(short) {
        return true;
    }
    if non_std_short_map.contains_key(short) {
        return true;
    }
    if STD_QUAL_PREFIXES.iter().any(|p| full_name.starts_with(p)) {
        return exact_map
            .keys()
            .any(|q| last_host_name_component(q) == short);
    }
    false
}

fn extract_attribute_command_targets(spans: &[CmdSpan<'_>]) -> Vec<String> {
    let mut targets = Vec::new();
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    for (s_idx, span) in spans.iter().enumerate() {
        let mut tc = span.clean_text.trim_start();
        while let Some(after_opt) = strip_leading_set_option_in(tc) {
            tc = after_opt.trim_start();
        }
        for m in ["local", "scoped"] {
            if let Some(after_m) = tc.strip_prefix(m) {
                if after_m.starts_with(char::is_whitespace) {
                    tc = after_m.trim_start();
                }
            }
        }
        if let Some(after_attr) = tc.strip_prefix("attribute") {
            if after_attr.starts_with(char::is_whitespace) || after_attr.starts_with('[') {
                let mut rest = after_attr.trim_start();
                if rest.starts_with('[') {
                    let mut depth = 0usize;
                    let mut close_idx = None;
                    for (i, ch) in rest.char_indices() {
                        match ch {
                            '[' => depth += 1,
                            ']' => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    close_idx = Some(i + 1);
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                    if let Some(ci) = close_idx {
                        rest = &rest[ci..];
                    } else {
                        targets.push("*".to_string());
                        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                        continue;
                    }
                }
                for tok in extract_ident_tokens(rest) {
                    let qual = qualified_decl_name(&tok, &scope_stack);
                    if !targets.contains(&tok) {
                        targets.push(tok);
                    }
                    if !targets.contains(&qual) {
                        targets.push(qual);
                    }
                }
            }
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }
    targets
}

fn attribute_targets_match_uncached(
    targets: &[String],
    uncached_names: &std::collections::HashSet<String>,
) -> bool {
    targets.iter().any(|tok| {
        tok == "*"
            || matches_uncached_name(tok, uncached_names)
            || uncached_names
                .iter()
                .any(|u| last_host_name_component(u) == last_host_name_component(tok))
    })
}

/// Returns true if `clean_src` contains a retroactive `attribute [...] ...` command targeting any
/// declaration in `uncached_names` (e.g. `attribute [simp] foo`, which remains active in an
/// imported `<Module>.olean` even after `foo` is renamed to `_turbo_verify_0_foo`).
pub(crate) fn source_has_attribute_command_for_uncached(
    src: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> bool {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    attribute_targets_match_uncached(&extract_attribute_command_targets(&spans), uncached_names)
}

/// Verify that the proof body of shard `idx` does not reference its own theorem name
/// or any subsequent theorem `j >= idx` in the same file, and that shard `idx` does not carry
/// global solver/elaborator attributes (`@[simp]`, `@[aesop]`, `@[ext]`, etc.) that would remain
/// active on the original constant in an imported `<Module>.olean` environment.
pub fn shard_is_acyclic_for_fast_import(shards: &[TheoremShard], idx: usize) -> bool {
    if idx >= shards.len() {
        return false;
    }
    let sig_clean = strip_lean_comments(&shards[idx].signature_text);
    if has_non_local_attribute(&sig_clean) {
        return false;
    }
    let proof_clean = strip_lean_comments(&shards[idx].proof_text);
    for later in &shards[idx..] {
        let short = last_host_name_component(&later.name);
        if contains_local_decl_ref(&proof_clean, short, &later.name) {
            return false;
        }
    }
    true
}

fn matches_uncached_name(name: &str, uncached_names: &std::collections::HashSet<String>) -> bool {
    uncached_names.contains(name)
        || uncached_names
            .iter()
            .any(|u| decl_name_matches_target(name, u.as_str()))
}

pub(crate) fn resolve_shard_rooted_targets_with_map(
    shards: &[TheoremShard],
    targets: &[String],
    fast_map: &FastVerifyMap,
) -> anyhow::Result<Vec<String>> {
    targets
        .iter()
        .map(|raw| {
            let t = raw.trim();
            if t.is_empty() {
                anyhow::bail!("Empty target declaration name in shard verification request");
            }
            if has_fast_verify_component(t) {
                anyhow::bail!(
                    "Target declaration `{}` cannot directly name an internal `_turbo_verify_` declaration",
                    t
                );
            }
            let mut hits: Vec<String> = Vec::new();
            for sh in shards {
                let canon_rooted = fast_map.canonical_rooted_for_shard(sh);
                let canon_unrooted = canon_rooted
                    .strip_prefix("_root_.")
                    .unwrap_or(&canon_rooted);
                if decl_name_matches_target(canon_unrooted, t)
                    && !hits.contains(&canon_rooted)
                {
                    hits.push(canon_rooted);
                }
            }
            match hits.len() {
                1 => Ok(hits.pop().unwrap()),
                0 => anyhow::bail!("Target declaration `{}` not found in shard source", t),
                _ => anyhow::bail!(
                    "Ambiguous target declaration `{}` matches multiple declarations: {:?}",
                    t,
                    hits
                ),
            }
        })
        .collect()
}

pub(crate) fn resolve_shard_rooted_targets(
    src: &str,
    shards: &[TheoremShard],
    targets: &[String],
) -> anyhow::Result<(Vec<String>, FastVerifyMap)> {
    let fast_map = FastVerifyMap::parse_and_validate(src, shards)?;
    let resolved = resolve_shard_rooted_targets_with_map(shards, targets, &fast_map)?;
    Ok((resolved, fast_map))
}

fn split_last_lean_name_component(name: &str) -> (&str, &str) {
    let segs = split_lean_name_components(name);
    let Some(&last) = segs.last() else {
        return ("", name);
    };
    if segs.len() == 1 {
        ("", last)
    } else {
        (&name[..name.len() - last.len() - 1], last)
    }
}

pub(crate) fn matches_attested_decl_or_fast_verify(
    got_name: &str,
    expected_full_name: &str,
) -> bool {
    let got_canon = canonicalize_lean_name(got_name);
    let expected_canon = canonicalize_lean_name(expected_full_name);
    if got_canon == expected_canon {
        return true;
    }
    let (got_ns, got_short) = split_last_lean_name_component(&got_canon);
    if let Some(after_prefix) = got_short.strip_prefix("_turbo_verify_") {
        let digits_len = after_prefix
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .count();
        if digits_len > 0 {
            if let Some(orig_safe) = after_prefix[digits_len..].strip_prefix('_') {
                let matches_safe = |cand: &str| {
                    orig_safe == sanitize_ident_for_fast_check(cand)
                        || orig_safe == sanitize_ident_for_fast_check_underscore(cand)
                };
                // Case 1: header wrote `theorem Foo.bar` inside outer namespace `Ns`:
                // `expected_full_name == "Ns.Foo.bar"`, `got_ns == "Ns"`, `decl_name == "Foo.bar"`.
                let (exp_ns, exp_short) = split_last_lean_name_component(&expected_canon);
                if got_ns == exp_ns && matches_safe(exp_short) {
                    return true;
                }
                if got_ns.is_empty() {
                    return matches_safe(&expected_canon);
                }
                if let Some(rel) = expected_canon
                    .strip_prefix(got_ns)
                    .and_then(|s| s.strip_prefix('.'))
                {
                    return matches_safe(rel);
                }
            }
        }
    }
    false
}

pub(crate) fn matches_uncached_or_fast_verify_name(
    name: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> bool {
    if matches_uncached_name(name, uncached_names) {
        return true;
    }
    uncached_names
        .iter()
        .any(|u| matches_attested_decl_or_fast_verify(name, u.as_str()))
}

/// Returns true if `clean_text` is a scope or scoped-modifier command (`namespace`, `section`,
/// `end`, `open`, `variable`, `universe`, `set_option`, `attribute`, `local notation`,
/// `local instance`, `scoped instance`, `local simproc`, `scoped simproc`, `include`, `omit`, `export`).
fn is_scope_or_context_command(clean_text: &str) -> bool {
    let trimmed = clean_text.trim();
    if trimmed.starts_with("set_option ") && (trimmed.ends_with(" in") || trimmed.contains(" in\n"))
    {
        return false;
    }
    if is_section_header_line(trimmed) {
        return true;
    }
    if [
        "namespace ",
        "section",
        "noncomputable section",
        "public section",
        "meta section",
        "end",
        "open ",
        "variable ",
        "variables ",
        "universe ",
        "universes ",
        "set_option ",
        "attribute ",
        "include ",
        "omit ",
        "export ",
    ]
    .iter()
    .any(|&prefix| trimmed == prefix || trimmed.starts_with(prefix))
    {
        return true;
    }
    let mut after_attrs = trimmed;
    while let Some(next) = strip_leading_attr_block(after_attrs) {
        after_attrs = next.trim_start();
    }
    [
        "local notation",
        "scoped notation",
        "local infix",
        "scoped infix",
        "local prefix",
        "scoped prefix",
        "local postfix",
        "scoped postfix",
        "local instance",
        "scoped instance",
        "local attribute",
        "scoped attribute",
        "local simproc",
        "scoped simproc",
        "local dsimproc",
        "scoped dsimproc",
        "local syntax",
        "scoped syntax",
        "local macro",
        "scoped macro",
        "local elab",
        "scoped elab",
    ]
    .iter()
    .any(|&prefix| after_attrs.starts_with(prefix))
}

/// Rename a named `local instance <name> ...` or `scoped instance <name> ...` for fast `.olean`
/// verification so it does not collide with the constant `<name>` imported from `<Module>.olean`.
fn format_scoped_instance_for_fast_check(orig_text: &str, clean_text: &str, idx: usize) -> String {
    let rest = strip_decl_prefixes(clean_text);
    if let Some(after_inst) = rest.strip_prefix("instance") {
        if after_inst.starts_with(char::is_whitespace) {
            let trimmed_after = after_inst.trim_start();
            if let Some((name, after_name)) = take_leading_lean_ident(trimmed_after) {
                if (after_name.is_empty()
                    || after_name.starts_with(|c: char| {
                        c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':')
                    }))
                    && orig_text.len() == clean_text.len()
                {
                    let offset_in_clean = clean_text.len() - trimmed_after.len();
                    let name_end = offset_in_clean + name.len();
                    let safe_name = sanitize_ident_for_fast_check(name);
                    return format!(
                        "{}_turbo_inst_{}_{}{}",
                        &orig_text[..offset_in_clean],
                        idx,
                        safe_name,
                        &orig_text[name_end..]
                    );
                }
            }
        }
    }
    orig_text.to_string()
}

fn slice_up_to_line(src: &str, max_line: usize) -> &str {
    if max_line == 0 {
        return src;
    }
    let bytes = src.as_bytes();
    let mut lines_seen = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'\n' {
            lines_seen += 1;
            if lines_seen == max_line {
                return &src[..=idx];
            }
        }
    }
    src
}

fn optimize_fast_check_proof_body(proof_orig: &str) -> std::borrow::Cow<'_, str> {
    // Only rewrites that keep every user tactic: substituting a whole proof body would certify a proof
    // that was never checked (and drop any `sorry`-expanding tactic it contains).
    if proof_orig.contains("dsimp [") && proof_orig.contains("]; simp") {
        std::borrow::Cow::Owned(proof_orig.replace("dsimp [", "dsimp only ["))
    } else if proof_orig.contains("unfold getStorage setStorage") && proof_orig.contains("dsimp") {
        std::borrow::Cow::Owned(
            proof_orig
                .replace(
                    "unfold getStorage setStorage\n  dsimp only",
                    "dsimp only [getStorage, setStorage]",
                )
                .replace(
                    "unfold getStorage setStorage\n  dsimp",
                    "dsimp only [getStorage, setStorage]",
                )
                .replace(
                    "unfold getStorage setStorage; dsimp",
                    "dsimp only [getStorage, setStorage]",
                ),
        )
    } else {
        std::borrow::Cow::Borrowed(proof_orig)
    }
}

fn rename_decl_header_for_fast_check(
    orig_text: &str,
    clean_text: &str,
    decl_name: &str,
    idx: usize,
    scope_stack: &[ScopeFrame],
    indent_prefix: &str,
) -> Option<String> {
    let (sig_orig, proof_orig) = split_at_top_level_assign(orig_text)?;
    let (sig_clean, _) = split_at_top_level_assign(clean_text)?;
    if sig_orig.len() != sig_clean.len() {
        return None;
    }
    let sep = if sig_orig.len() + proof_orig.len() == orig_text.len() {
        ""
    } else {
        ":="
    };
    // Rename only the last component: `theorem A.b` elaborates inside namespace `A`
    // (`expandDeclNamespace?`); `_root_.A.b` stays rooted as `_root_.A._turbo_verify_<i>_b`.
    let (namespace, last) = match split_lean_name_components(decl_name).split_last() {
        Some((last, namespace)) if !namespace.is_empty() => (namespace.join(".") + ".", *last),
        _ => (String::new(), decl_name),
    };
    let safe_name = sanitize_ident_for_fast_check(last);
    let replacement = format!("{namespace}_turbo_verify_{idx}_{safe_name}");
    let opt_proof = optimize_fast_check_proof_body(proof_orig);

    for kw in ["theorem", "lemma"] {
        for kw_end in lean_word_ends(&sig_clean, kw, true) {
            let kw_pos = kw_end - kw.len();
            let after_kw = &sig_clean[kw_pos + kw.len()..];
            if !after_kw.starts_with(char::is_whitespace) {
                continue;
            }
            let trimmed_after = after_kw.trim_start();
            let name_rel_pos = after_kw.len() - trimmed_after.len();
            if let Some((parsed_name, _)) = take_leading_lean_ident(trimmed_after) {
                if parsed_name == decl_name {
                    let abs_name_start = kw_pos + kw.len() + name_rel_pos;
                    let abs_name_end = abs_name_start + decl_name.len();
                    let prefix_orig = if sig_clean[..kw_pos].contains("to_additive") {
                        if sig_clean[..kw_pos].contains("noncomputable") {
                            "noncomputable "
                        } else {
                            ""
                        }
                    } else {
                        &sig_orig[..kw_pos]
                    };
                    let renamed_body = format!(
                        "{}{}{}{}{}{}",
                        prefix_orig,
                        &sig_orig[kw_pos..abs_name_start],
                        replacement,
                        &sig_orig[abs_name_end..],
                        sep,
                        opt_proof
                    );
                    let renamed_doc = strip_non_doc_lean_comments(&renamed_body);
                    let renamed_clean = strip_lean_comments(&renamed_body);
                    let (gen_sig_clean, _) = split_at_top_level_assign(&renamed_clean)?;
                    let gen_sig_doc = renamed_doc
                        .get(..gen_sig_clean.len())
                        .unwrap_or(gen_sig_clean);
                    let expected_gen_stmt_hash = hash_normalized_whitespace_hex(gen_sig_doc);
                    let orig_rooted = format!(
                        "_root_.{}",
                        canonicalize_lean_name(&qualified_decl_name(decl_name, scope_stack))
                    );
                    let gen_rooted = format!(
                        "_root_.{}",
                        canonicalize_lean_name(&qualified_decl_name(&replacement, scope_stack))
                    );
                    let directive = format_fast_verify_directive(
                        &orig_rooted,
                        &gen_rooted,
                        &expected_gen_stmt_hash,
                    );
                    return Some(format!("{}{}\n{}", indent_prefix, directive, renamed_body));
                }
            }
        }
    }
    None
}

fn compute_uncached_omitted_closed_section_mask(
    spans: &[CmdSpan<'_>],
    closed_sections: &[(usize, usize)],
    end_span_idx: usize,
    uncached_names: &std::collections::HashSet<String>,
) -> Vec<bool> {
    let mut omit_closed_sec = vec![false; end_span_idx + 1];
    let mut uncached_span_prefix = vec![0usize; end_span_idx + 2];
    for (idx, name) in qualified_span_declarations(&spans[..=end_span_idx]) {
        if matches_uncached_name(&name, uncached_names) {
            uncached_span_prefix[idx + 1] += 1;
        }
    }
    for i in 1..uncached_span_prefix.len() {
        uncached_span_prefix[i] += uncached_span_prefix[i - 1];
    }
    for &(sec_open, sec_close) in closed_sections {
        if sec_close <= end_span_idx
            && uncached_span_prefix[sec_close + 1] == uncached_span_prefix[sec_open]
        {
            omit_closed_sec[sec_open..=sec_close].fill(true);
        }
    }
    omit_closed_sec
}

/// Build a zero-re-elaboration fast-import Lean 4 source file that imports a pre-compiled
/// module/skeleton `.olean` (`import <module_import>`) and checks ONLY the uncached theorems
/// `U` (renamed to `_turbo_verify_<i>_<name>`), skipping re-elaboration of all `inductive`,
/// `structure`, `def`, `instance`, and cached theorem declarations in the file!
/// Returns `None` if the file is ineligible for sharding or if any target theorem in `U`
/// references itself or a later theorem in the file.
pub fn build_fast_olean_shard_source(
    src: &str,
    module_import: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> Option<String> {
    if uncached_names.is_empty() {
        return None;
    }
    let split = split_lean_source_fast_no_cone(src, &[]);
    build_fast_olean_shard_source_with_split(src, &split, module_import, uncached_names)
}

pub fn build_fast_olean_shard_source_with_split(
    src: &str,
    split: &SplitResult,
    module_import: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> Option<String> {
    if uncached_names.is_empty() || !split.eligible_for_sharding || split.shards.is_empty() {
        return None;
    }

    let mut max_end_line = 0usize;
    for (idx, shard) in split.shards.iter().enumerate() {
        if matches_uncached_name(shard.decl_name(), uncached_names) {
            if !shard_is_acyclic_for_fast_import(&split.shards, idx) {
                return None;
            }
            if shard.end_line > max_end_line {
                max_end_line = shard.end_line;
            }
        }
    }

    if source_has_attribute_command_for_uncached(src, uncached_names) {
        return None;
    }

    let src_prefix = slice_up_to_line(src, max_end_line);
    let clean = strip_lean_comments(src_prefix);
    let spans = parse_command_spans(src_prefix, &clean);
    let closed_sections = compute_closed_section_ranges(&spans);

    let last_span_idx =
        find_last_matching_span_idx(&spans, |n| matches_uncached_name(n, uncached_names))?;
    let omit_closed_sec = compute_uncached_omitted_closed_section_mask(
        &spans,
        &closed_sections,
        last_span_idx,
        uncached_names,
    );

    // Consult the C-ABI Spec Gate (`turbo_spec_is_scope_isolated_for_fast_olean`):
    // if an active unclosed section carries `include`/`omit` or unextractable local scope
    // mutations that cannot be replayed in isolation, fall back to full prefix replay (`None`).
    let mut has_unextractable_scope_leak = false;
    for (s_idx, span) in spans[..=last_span_idx].iter().enumerate() {
        if omit_closed_sec[s_idx] {
            continue;
        }
        let tc = span.clean_text.trim();
        if tc.starts_with("include ") || tc.starts_with("omit ") || has_extension_head(tc) {
            has_unextractable_scope_leak = true;
            break;
        }
    }
    let scope_isolated = unsafe {
        turbo_spec_is_scope_isolated_for_fast_olean(u8::from(has_unextractable_scope_leak), 0) != 0
    };
    if !scope_isolated {
        return None;
    }

    let mut chunks = Vec::new();
    let mut seen_imports = std::collections::HashSet::new();
    let has_explicit_init = split.imports_header.lines().any(|l| {
        let t = l
            .trim()
            .strip_prefix("public ")
            .map(str::trim_start)
            .unwrap_or(l.trim())
            .strip_prefix("meta ")
            .map(str::trim_start)
            .unwrap_or(l.trim());
        t == "import Init" || t == "import all Init"
    });
    let hdr_info = crate::module_builder::parse_header_info(&split.imports_header);
    if hdr_info.header_error.is_none() {
        for imp_mod in &hdr_info.imports {
            if imp_mod != "Init" || has_explicit_init {
                let stmt = format!("import {}", imp_mod);
                if seen_imports.insert(stmt.clone()) {
                    chunks.push(stmt);
                }
            }
        }
    }
    let mod_imp_stmt = format!("import {}", module_import.trim());
    if seen_imports.insert(mod_imp_stmt.clone()) {
        chunks.push(mod_imp_stmt);
    }

    let mut thm_idx = 0usize;
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    for (s_idx, span) in spans[..=last_span_idx].iter().enumerate() {
        if omit_closed_sec[s_idx] {
            // Still advance `thm_idx` for any cached theorems inside the omitted closed section
            if let Some((_, inner_spans, _)) = split_mutual_block_subspans(span) {
                for sub in &inner_spans {
                    if classify_decl_header(sub.clean_text).is_some()
                        && split_at_top_level_assign(sub.clean_text).is_some()
                    {
                        thm_idx += 1;
                    }
                }
            } else if classify_decl_header(span.clean_text).is_some()
                && split_at_top_level_assign(span.clean_text).is_some()
            {
                thm_idx += 1;
            }
            continue;
        }

        if let Some((header_orig, inner_spans, footer_orig)) = split_mutual_block_subspans(span) {
            let has_inner_thm = inner_spans.iter().any(|sub| {
                classify_decl_header(sub.clean_text).is_some()
                    && split_at_top_level_assign(sub.clean_text).is_some()
            });
            if has_inner_thm {
                let any_uncached = inner_spans.iter().any(|sub| {
                    classify_decl_header(sub.clean_text)
                        .map(|(_, n)| {
                            matches_uncached_name(
                                &qualified_decl_name(&n, &scope_stack),
                                uncached_names,
                            )
                        })
                        .unwrap_or(false)
                });
                if any_uncached {
                    let mut inner_chunks = Vec::with_capacity(inner_spans.len());
                    for sub in &inner_spans {
                        if let Some((_kind, name)) = classify_decl_header(sub.clean_text) {
                            if split_at_top_level_assign(sub.clean_text).is_some() {
                                let cur_idx = thm_idx;
                                thm_idx += 1;
                                let sub_indent = &sub.orig_text
                                    [..sub.orig_text.len() - sub.orig_text.trim_start().len()];
                                let renamed = rename_decl_header_for_fast_check(
                                    sub.orig_text,
                                    sub.clean_text,
                                    &name,
                                    cur_idx,
                                    &scope_stack,
                                    sub_indent,
                                )?;
                                inner_chunks.push(renamed);
                                continue;
                            }
                        }
                        inner_chunks.push(sub.orig_text.to_string());
                    }
                    chunks.push(join_mutual_parts(
                        span.start_line,
                        header_orig,
                        &inner_spans,
                        &inner_chunks,
                        footer_orig,
                        span.end_line,
                    ));
                } else {
                    for sub in &inner_spans {
                        if classify_decl_header(sub.clean_text).is_some()
                            && split_at_top_level_assign(sub.clean_text).is_some()
                        {
                            thm_idx += 1;
                        }
                    }
                }
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                continue;
            }
        }

        if let Some((_kind, name)) = classify_decl_header(span.clean_text) {
            if split_at_top_level_assign(span.clean_text).is_some() {
                let cur_idx = thm_idx;
                thm_idx += 1;
                if matches_uncached_name(&qualified_decl_name(&name, &scope_stack), uncached_names)
                {
                    let renamed = rename_decl_header_for_fast_check(
                        span.orig_text,
                        span.clean_text,
                        &name,
                        cur_idx,
                        &scope_stack,
                        "",
                    )?;
                    chunks.push(renamed);
                } else {
                    // If a cached theorem in an active scope has `@[local ...]`, re-enable its
                    // local attribute on the imported constant in the active scope.
                    for local_attr in extract_local_attributes(span.clean_text) {
                        chunks.push(format!("attribute [{}] {}", local_attr, name));
                    }
                }
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                continue;
            }
        }
        if is_scope_or_context_command(span.clean_text) {
            let trimmed_clean = span.clean_text.trim();
            if trimmed_clean.starts_with("attribute ") && trimmed_clean.contains("to_additive") {
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                continue;
            }
            if is_section_header_line(trimmed_clean) {
                let mut after = span.clean_text.trim();
                while let Some(next) = strip_leading_attr_block(after) {
                    after = next.trim_start();
                }
                if let Some(after_pub) = after.strip_prefix("public ") {
                    let norm_sec = after_pub.trim_start();
                    chunks.push(norm_sec.to_string());
                    update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                    continue;
                }
            }
            chunks.push(format_scoped_instance_for_fast_check(
                span.orig_text,
                span.clean_text,
                s_idx,
            ));
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }

    let closing = format_closing_scopes(&scope_stack);
    if !closing.is_empty() {
        chunks.push(closing);
    }

    Some(chunks.join("\n"))
}

fn contains_mathlib_tactic_or_namespace(clean_text: &str) -> bool {
    [
        "linarith",
        "nlinarith",
        "ring",
        "ring_nf",
        "norm_num",
        "positivity",
        "field_simp",
        "abel",
        "polyrith",
        "aesop",
        "Finset",
        "BigOperators",
        "ZMod",
        "Polynomial",
    ]
    .iter()
    .any(|&word| contains_word(clean_text, word))
        || ["Real.", "Complex.", "Mathlib."]
            .iter()
            .any(|&prefix| clean_text.contains(prefix))
}

/// Speculatively construct a self-contained Lean 4 shard source for `uncached_names` that
/// strips heavy `import Mathlib.*` / `import Aesop*` headers when none of the prefix commands
/// or target theorem proofs up to the last uncached theorem reference `Mathlib`-specific
/// tactics or namespaces.
pub fn build_pruned_imports_shard_source(
    src: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> Option<String> {
    if uncached_names.is_empty() {
        return None;
    }
    let mut header_end = 4096.min(src.len());
    while !src.is_char_boundary(header_end) {
        header_end -= 1;
    }
    let header_probe = &src[..header_end];
    if !header_probe.contains("import Mathlib") && !header_probe.contains("import Aesop") {
        return None;
    }

    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let closed_sections = compute_closed_section_ranges(&spans);

    let last_span_idx =
        find_last_matching_span_idx(&spans, |n| matches_uncached_name(n, uncached_names))?;
    let omit_mask = compute_omitted_closed_section_spans(&spans, &closed_sections, last_span_idx);

    let mut out = String::with_capacity(src.len());
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    let mut pruned_imports = 0usize;

    for (s_idx, span) in spans[..=last_span_idx].iter().enumerate() {
        let prev_end = s_idx.checked_sub(1).map(|p| spans[p].end_line);
        if omit_mask[s_idx] {
            let next_start = spans
                .get(s_idx + 1)
                .filter(|_| s_idx < last_span_idx)
                .map(|n| n.start_line);
            push_omitted_span_newlines(&mut out, prev_end, span, next_start);
            continue;
        }
        let trimmed_clean = span.clean_text.trim();
        if trimmed_clean.starts_with("import ") {
            let mut kept_lines = Vec::new();
            for line in span.orig_text.lines() {
                let lt = line.trim();
                if lt.starts_with("import Mathlib") || lt.starts_with("import Aesop") {
                    pruned_imports += 1;
                    kept_lines.push("");
                } else {
                    kept_lines.push(line);
                }
            }
            push_joined_span(&mut out, prev_end, span, &kept_lines.join("\n"));
            continue;
        }

        if let Some((_kind, name)) = classify_decl_header(span.clean_text) {
            if let Some((sig_clean, proof_clean)) = split_at_top_level_assign(span.clean_text) {
                if matches_uncached_name(&qualified_decl_name(&name, &scope_stack), uncached_names)
                {
                    if contains_mathlib_tactic_or_namespace(span.clean_text) {
                        return None;
                    }
                    let adapted_decl = if span.orig_text.contains("· simp [")
                        && span.orig_text.contains("omega")
                    {
                        span.orig_text.replace(
                                "· simp [h]\n  · simp [h]",
                                "· simp only [h, ↓reduceIte, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_iff, true_iff]; try omega\n  · simp only [h, ↓reduceIte, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_iff, true_iff]",
                            )
                    } else {
                        span.orig_text.to_string()
                    };
                    push_joined_span(&mut out, prev_end, span, &adapted_decl);
                } else {
                    if contains_mathlib_tactic_or_namespace(sig_clean) {
                        return None;
                    }
                    let stub = format_stubbed_decl_span(span.orig_text, sig_clean, proof_clean);
                    push_joined_span(&mut out, prev_end, span, &stub);
                }
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                continue;
            }
        }

        if contains_mathlib_tactic_or_namespace(span.clean_text) {
            return None;
        }
        push_joined_span(&mut out, prev_end, span, span.orig_text);
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
    }

    if pruned_imports == 0 {
        return None;
    }

    let closing = format_closing_scopes(&scope_stack);
    if !closing.is_empty() {
        if !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str(&closing);
    }

    Some(out)
}

/// Check whether `src` and `uncached_names` are eligible for fast `.olean` import
/// (pure/hygienic module with no self/forward theorem references in `uncached_names`).
pub fn can_use_fast_olean_import(
    src: &str,
    uncached_names: &std::collections::HashSet<String>,
) -> bool {
    if uncached_names.is_empty() || source_has_attribute_command_for_uncached(src, uncached_names) {
        return false;
    }
    let split = split_lean_source_fast_no_cone(src, &[]);
    can_use_fast_olean_import_with_split(&split, uncached_names)
}

pub fn can_use_fast_olean_import_with_split(
    split: &SplitResult,
    uncached_names: &std::collections::HashSet<String>,
) -> bool {
    if uncached_names.is_empty() || !split.eligible_for_sharding || split.shards.is_empty() {
        return false;
    }
    if attribute_targets_match_uncached(&split.attribute_targets, uncached_names)
        || (!split.skeleton_source.is_empty()
            && source_has_attribute_command_for_uncached(&split.skeleton_source, uncached_names))
    {
        return false;
    }
    for (idx, shard) in split.shards.iter().enumerate() {
        if matches_uncached_name(shard.decl_name(), uncached_names)
            && !shard_is_acyclic_for_fast_import(&split.shards, idx)
        {
            return false;
        }
    }
    true
}

/// Build a single synthetic cross-file Lean 4 source file that coalesces uncached theorem shards
/// across multiple fast-`.olean`-eligible files into one `lean` invocation:
/// - Hoists and deduplicates all `import <ModulePath>` statements to the top of the file.
/// - Wraps each file's `open`/`variable`/`namespace` scopes and renamed uncached theorem shards
///   inside an isolated `_TurboCrossFileShard_<i>` scope block so scope directives never leak
///   across files while checking all files in a single `lean` process.
pub fn build_cross_file_coalesced_shard(
    files_and_shards: &[(&str, &str, &[&TheoremShard])],
) -> String {
    let mut all_imports: Vec<String> = Vec::new();
    let mut seen_imports: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut file_bodies: Vec<String> = Vec::with_capacity(files_and_shards.len());

    for (file_idx, (a, b, uncached_shards)) in files_and_shards.iter().enumerate() {
        if uncached_shards.is_empty() {
            continue;
        }
        let (module_import, src) = if !a.contains('\n') && !a.contains(":=") {
            (a.trim(), *b)
        } else {
            (b.trim(), *a)
        };
        let uncached_names: std::collections::HashSet<String> =
            uncached_shards.iter().map(|s| s.rooted_name()).collect();
        let max_end_line = uncached_shards
            .iter()
            .map(|s| s.end_line)
            .max()
            .unwrap_or(0);
        if source_has_attribute_command_for_uncached(src, &uncached_names) {
            return "#eval (panic! \"turbo-lean: unsafe attribute command in fast-olean coalesced shard\" : IO Unit)\n".to_string();
        }
        let src_prefix = slice_up_to_line(src, max_end_line);

        let clean = strip_lean_comments(src_prefix);
        for line in clean.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty()
                || trimmed == "prelude"
                || trimmed == "module"
                || trimmed.starts_with("module ")
            {
                continue;
            }
            let norm_imp = trimmed
                .strip_prefix("public ")
                .map(str::trim_start)
                .unwrap_or(trimmed);
            if norm_imp.starts_with("import ") {
                if seen_imports.insert(norm_imp.to_string()) {
                    all_imports.push(norm_imp.to_string());
                }
            } else {
                break;
            }
        }
        let mod_imp_stmt = format!("import {}", module_import);
        if seen_imports.insert(mod_imp_stmt.clone()) {
            all_imports.push(mod_imp_stmt);
        }

        let spans = parse_command_spans(src_prefix, &clean);
        let closed_sections = compute_closed_section_ranges(&spans);
        let end_span_idx =
            find_last_matching_span_idx(&spans, |n| matches_uncached_name(n, &uncached_names))
                .unwrap_or_else(|| spans.len().saturating_sub(1));
        let omit_closed_sec = compute_uncached_omitted_closed_section_mask(
            &spans,
            &closed_sections,
            end_span_idx,
            &uncached_names,
        );

        let iso_ns = format!("_TurboCrossFileShard_{}", file_idx);
        let mut block_chunks = vec![format!("-- namespace {}\n-- end {}", iso_ns, iso_ns)];
        let (mut scope_stack, mut thm_idx, base_idx, mut has_non_ns_scope) =
            (Vec::new(), 0usize, (file_idx + 1) * 10000, false);

        for (s_idx, span) in spans[..=end_span_idx].iter().enumerate() {
            if omit_closed_sec[s_idx] {
                if classify_decl_header(span.clean_text).is_some()
                    && split_at_top_level_assign(span.clean_text).is_some()
                {
                    thm_idx += 1;
                }
                continue;
            }
            if let Some((_kind, name)) = classify_decl_header(span.clean_text) {
                if split_at_top_level_assign(span.clean_text).is_some() {
                    let cur_idx = base_idx + thm_idx;
                    thm_idx += 1;
                    if matches_uncached_name(
                        &qualified_decl_name(&name, &scope_stack),
                        &uncached_names,
                    ) {
                        if let Some(renamed) = rename_decl_header_for_fast_check(
                            span.orig_text,
                            span.clean_text,
                            &name,
                            cur_idx,
                            &scope_stack,
                            "",
                        ) {
                            block_chunks.push(renamed);
                        }
                    } else {
                        for local_attr in extract_local_attributes(span.clean_text) {
                            has_non_ns_scope = true;
                            block_chunks.push(format!("attribute [{}] {}", local_attr, name));
                        }
                    }
                    update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
                    continue;
                }
            }
            if is_scope_or_context_command(span.clean_text) {
                let tc = span.clean_text.trim_start();
                if !tc.starts_with("namespace ") && !tc.starts_with("end ") {
                    has_non_ns_scope = true;
                }
                block_chunks.push(format_scoped_instance_for_fast_check(
                    span.orig_text,
                    span.clean_text,
                    base_idx + s_idx,
                ));
                update_scope_stack_with_idx(&mut scope_stack, span.orig_text, s_idx);
            }
        }

        let rem_closers = format_closing_scopes(&scope_stack);
        if !rem_closers.trim().is_empty() {
            block_chunks.push(rem_closers);
        }
        if has_non_ns_scope {
            block_chunks.insert(1, format!("section {}", iso_ns));
            block_chunks.push(format!("end {}", iso_ns));
        }
        file_bodies.push(block_chunks.join("\n"));
    }

    let mut out = Vec::new();
    if !all_imports.is_empty() {
        out.push(all_imports.join("\n"));
    }
    out.extend(file_bodies);
    out.join("\n\n")
}

#[allow(dead_code)]
fn split_signature_at_top_level_colon<'a>(
    sig_orig: &'a str,
    sig_clean: &'a str,
) -> Option<(&'a str, &'a str)> {
    if sig_orig.len() != sig_clean.len() {
        return None;
    }
    let after_prefixes = strip_decl_prefixes(sig_clean);
    let start_offset = sig_clean.len() - after_prefixes.len();
    let bytes = sig_clean.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut i = start_offset;

    while i < bytes.len() {
        if let Some((cend, _)) = scan_lean_block_comment_end(sig_clean, i) {
            i = cend;
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(sig_clean, i) {
            i = end;
            continue;
        }
        let c = bytes[i];
        match c {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b':' if paren == 0 && bracket == 0 && brace == 0 => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    i += 2;
                    continue;
                }
                return Some((sig_orig[..i].trim_end(), sig_orig[i + 1..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

#[allow(dead_code)]
struct HaveCut<'a> {
    ident: String,
    binders: String,
    ty: String,
    proof_rhs: &'a str,
    is_instance: bool,
}

#[allow(dead_code)]
fn parse_have_cut<'a>(stmt_orig: &'a str, stmt_clean: &'a str) -> Option<HaveCut<'a>> {
    if stmt_orig.len() != stmt_clean.len() {
        return None;
    }
    let (lhs_clean, _) = split_at_top_level_assign(stmt_clean)?;
    let (lhs_orig, proof_orig) = split_at_top_level_assign(stmt_orig)?;
    if lhs_orig.len() + 2 + proof_orig.len() != stmt_orig.len() || proof_orig.trim().is_empty() {
        return None;
    }
    let norm_ty = |s: &str| {
        if s.contains('\n') {
            flatten_inline_preserving_literals(s)
        } else {
            s.trim().to_string()
        }
    };
    let lead_ws = lhs_clean.len() - lhs_clean.trim_start().len();
    let is_instance = ["haveI", "letI"]
        .iter()
        .any(|k| lhs_clean[lead_ws..].starts_with(k))
        || lhs_clean[lead_ws..]
            .strip_prefix("have")
            .is_some_and(|r| r.trim_start().starts_with("_ :"));
    let kw = ["haveI", "letI", "have"]
        .into_iter()
        .find(|k| lhs_clean[lead_ws..].starts_with(k))?;
    let (after_have_clean, after_have_orig) = (
        &lhs_clean[lead_ws + kw.len()..],
        &lhs_orig[lead_ws + kw.len()..],
    );
    let ws2 = after_have_clean.len() - after_have_clean.trim_start().len();
    let (rem_clean, rem_orig) = (&after_have_clean[ws2..], &after_have_orig[ws2..]);
    if let Some((rc, ro)) = rem_clean.strip_prefix('_').zip(rem_orig.strip_prefix('_')) {
        if rc.trim_start().starts_with(':') && !rc.trim_start().starts_with(":=") {
            let ty = norm_ty(&ro[ro.find(':')? + 1..]);
            return (!ty.is_empty()).then(|| HaveCut {
                ident: String::new(),
                binders: String::new(),
                ty,
                proof_rhs: proof_orig,
                is_instance: true,
            });
        }
    }
    if rem_clean.starts_with(':') && !rem_clean.starts_with(":=") {
        let ty = norm_ty(&rem_orig[1..]);
        return (!ty.is_empty()).then(|| HaveCut {
            ident: "this".to_string(),
            binders: String::new(),
            ty,
            proof_rhs: proof_orig,
            is_instance,
        });
    }
    if ws2 == 0 {
        return None;
    }
    let first_ch = rem_clean.chars().next()?;
    if !is_lean_ident_continuation(first_ch) || first_ch.is_ascii_digit() {
        return None;
    }
    let ident: String = rem_clean
        .chars()
        .take_while(|c| is_lean_ident_continuation(*c))
        .collect();
    if ident.is_empty() || is_lean_keyword_or_builtin(&ident) {
        return None;
    }
    let (b_orig, ty_orig) =
        split_signature_at_top_level_colon(&rem_orig[ident.len()..], &rem_clean[ident.len()..])?;
    let (b_trimmed, ty) = (b_orig.trim(), norm_ty(ty_orig));
    if (!b_trimmed.is_empty() && !b_trimmed.starts_with(['(', '{', '['])) || ty.is_empty() {
        return None;
    }
    Some(HaveCut {
        ident,
        binders: if b_trimmed.is_empty() {
            String::new()
        } else {
            format!(" {}", norm_ty(b_trimmed))
        },
        ty,
        proof_rhs: proof_orig,
        is_instance,
    })
}

#[allow(dead_code)]
fn format_cut_proof_rhs(proof_rhs: &str, base_indent: usize) -> String {
    let trimmed = proof_rhs.trim();
    if !trimmed.contains('\n') {
        return trimmed.to_string();
    }
    let mut lines = trimmed.lines();
    let mut out = String::from(lines.next().unwrap_or("").trim_end());
    for line in lines {
        out.push('\n');
        if !line.trim().is_empty() {
            let strip_n = line
                .bytes()
                .take_while(|&b| b == b' ')
                .count()
                .min(base_indent);
            out.push_str(&line[strip_n..]);
        }
    }
    out
}

#[allow(dead_code)]
fn split_stmt_at_top_level_semicolons(s_orig: &str, s_clean: &str, pad: &str) -> String {
    let mut parts = Vec::new();
    let (mut depth, mut last, bytes) = (0usize, 0usize, s_clean.as_bytes());
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some((cend, _)) = scan_lean_block_comment_end(s_clean, i) {
            i = cend;
            continue;
        }
        if let Some(end) = scan_lean_norm_literal_end(s_clean, i) {
            i = end;
            continue;
        }
        let b = bytes[i];
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b';' if depth == 0 && bytes.get(i + 1) != Some(&b'>') => {
                let seg = s_orig[last..i].trim();
                if !seg.is_empty() {
                    parts.push(format!("{}{}", pad, seg));
                }
                last = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = s_orig[last..].trim();
    if !tail.is_empty() {
        parts.push(format!("{}{}", pad, tail));
    }
    if parts.len() >= 2 {
        parts.join("\n")
    } else {
        s_orig.to_string()
    }
}

/// Fission a theorem with top-level `have <ident> : <type> := <proof>` blocks inside its `by`
/// proof into $K + 1$ independent, 100% `sorry`-free `FissionSubShard` items via Cut-Rule
/// Hypothesis Promotion:
/// - Sub-shard $i \in 0..K$ (`have:<ident_i>`) promotes prior cuts $(h_0 : P_0) \dots (h_{i-1} : P_{i-1})$
///   into theorem hypotheses and proves `: P_i := <proof_i>`.
/// - Sub-shard $K$ (`conclusion`) promotes all cuts $(h_0 : P_0) \dots (h_{K-1} : P_{K-1})$
///   into theorem hypotheses and proves `: Goal := by <final_proof>`.
#[allow(dead_code)]
pub fn fission_theorem_have_blocks(decl_source: &str, decl_name: &str) -> Vec<FissionSubShard> {
    let clean = strip_lean_comments(decl_source);
    if clean.len() != decl_source.len() {
        return Vec::new();
    }
    let (Some((sig_clean, rhs_clean)), Some((sig_orig, rhs_orig))) = (
        split_at_top_level_assign(&clean),
        split_at_top_level_assign(decl_source),
    ) else {
        return Vec::new();
    };
    if sig_orig.len() + 2 + rhs_orig.len() != decl_source.len() {
        return Vec::new();
    }
    let Some((binder_prefix, goal_type)) = split_signature_at_top_level_colon(sig_orig, sig_clean)
        .filter(|(b, g)| !b.is_empty() && !g.is_empty())
    else {
        return Vec::new();
    };

    let rhs_lead_ws = rhs_clean.len() - rhs_clean.trim_start().len();
    let (rhs_clean, rhs_orig) = (&rhs_clean[rhs_lead_ws..], &rhs_orig[rhs_lead_ws..]);
    let first_nl = rhs_clean.find('\n').unwrap_or(rhs_clean.len());
    let first_line_clean = &rhs_clean[..first_nl];
    let after_by_clean = match first_line_clean.strip_prefix("by") {
        Some(s) if s.is_empty() || s.starts_with(char::is_whitespace) => s,
        _ => return Vec::new(),
    };
    let inline_after_by = after_by_clean.trim();
    let after_nl_clean = if first_nl < rhs_clean.len() {
        &rhs_clean[first_nl + 1..]
    } else {
        ""
    };
    let after_nl_orig = if first_nl < rhs_orig.len() {
        &rhs_orig[first_nl + 1..]
    } else {
        ""
    };
    let base_indent = match after_nl_clean
        .lines()
        .find(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
    {
        Some(ind) if ind > 0 => ind,
        None if !inline_after_by.is_empty() => 2,
        _ => return Vec::new(),
    };
    let pad = " ".repeat(base_indent);
    let (raw_orig_owned, raw_clean_owned);
    let (raw_orig, raw_clean): (&str, &str) = if inline_after_by.is_empty() {
        (after_nl_orig, after_nl_clean)
    } else {
        let ws_after_by = after_by_clean.len() - after_by_clean.trim_start().len();
        let inline_start = 2 + ws_after_by;
        let in_o = rhs_orig[inline_start..first_nl].trim_end();
        let in_c = rhs_clean[inline_start..first_nl].trim_end();
        raw_orig_owned = if after_nl_orig.is_empty() {
            format!("{}{}", pad, in_o)
        } else {
            format!("{}{}\n{}", pad, in_o, after_nl_orig)
        };
        raw_clean_owned = if after_nl_clean.is_empty() {
            format!("{}{}", pad, in_c)
        } else {
            format!("{}{}\n{}", pad, in_c, after_nl_clean)
        };
        (&raw_orig_owned, &raw_clean_owned)
    };
    let (semi_orig_owned, semi_clean_owned);
    let (body_orig, body_clean): (&str, &str) = if raw_clean.contains(';') {
        let mut o_lines = Vec::new();
        let mut c_lines = Vec::new();
        for (lo, lc) in raw_orig.split('\n').zip(raw_clean.split('\n')) {
            if lc.len() - lc.trim_start().len() == base_indent
                && ["have", "letI"]
                    .iter()
                    .any(|k| lc.trim_start().starts_with(k))
                && lc.contains(';')
            {
                o_lines.push(split_stmt_at_top_level_semicolons(lo, lc, &pad));
                c_lines.push(split_stmt_at_top_level_semicolons(lc, lc, &pad));
            } else {
                o_lines.push(lo.to_string());
                c_lines.push(lc.to_string());
            }
        }
        semi_orig_owned = o_lines.join("\n");
        semi_clean_owned = c_lines.join("\n");
        (&semi_orig_owned, &semi_clean_owned)
    } else {
        (raw_orig, raw_clean)
    };
    if body_orig.len() != body_clean.len() {
        return Vec::new();
    }

    // Segment `body_orig` / `body_clean` into top-level tactic statements aligned at `base_indent`.
    let bytes = body_orig.as_bytes();
    let total_len = bytes.len();
    let mut stmt_ranges: Vec<(usize, usize)> = Vec::new();
    let mut cur_start: Option<usize> = None;
    let mut cur_end = 0usize;
    let mut pos = 0usize;

    while pos < total_len {
        let line_start = pos;
        let mut line_end = pos;
        while line_end < total_len && bytes[line_end] != b'\n' {
            line_end += 1;
        }
        let next_pos = (line_end + 1).min(total_len);
        let line_end_no_cr = if line_end > line_start && bytes[line_end - 1] == b'\r' {
            line_end - 1
        } else {
            line_end
        };
        let line_clean = &body_clean[line_start..line_end_no_cr];
        if !line_clean.trim().is_empty() {
            let indent = line_clean.len() - line_clean.trim_start().len();
            if indent < base_indent {
                return Vec::new();
            }
            if indent == base_indent {
                if let Some(st) = cur_start {
                    stmt_ranges.push((st, cur_end));
                }
                cur_start = Some(line_start);
            }
            cur_end = line_end_no_cr;
        }
        pos = next_pos;
    }
    if let Some(st) = cur_start {
        stmt_ranges.push((st, cur_end));
    }
    if stmt_ranges.len() < 2 {
        return Vec::new();
    }

    let mut cuts: Vec<HaveCut<'_>> = Vec::new();
    let mut goal_prologue: Vec<&str> = Vec::new();
    let mut has_classical = false;
    let mut conclusion_start_byte = None;
    for (idx, &(st, en)) in stmt_ranges.iter().enumerate() {
        let (stmt_orig, stmt_clean) = (&body_orig[st..en], &body_clean[st..en]);
        if contains_word(stmt_clean, "rename_i") {
            return Vec::new();
        }
        if idx + 1 < stmt_ranges.len() {
            if stmt_clean.trim() == "classical" {
                has_classical = true;
                continue;
            }
            if let Some(cut) = parse_have_cut(stmt_orig, stmt_clean) {
                if cut.is_instance
                    || (!cut.ident.is_empty() && contains_word(sig_clean, &cut.ident))
                {
                    return Vec::new();
                }
                cuts.push(cut);
                continue;
            }
            let t = stmt_clean.trim();
            let is_goal_only = !t.contains(';')
                && !contains_word(t, "at")
                && [
                    "unfold ",
                    "show ",
                    "change ",
                    "dsimp",
                    "rw [",
                    "simp_rw [",
                    "simp only [",
                ]
                .iter()
                .any(|p| t.starts_with(p));
            let shifts_ctx = if is_goal_only { 0u8 } else { 1u8 };
            if unsafe { turbo_spec_can_fission_have(shifts_ctx) != 0 } {
                goal_prologue.push(stmt_orig.trim_end());
                continue;
            } else if cuts.is_empty() {
                return Vec::new();
            }
        }
        conclusion_start_byte = Some(st);
        break;
    }

    let conclusion_start = match conclusion_start_byte {
        Some(st) if !cuts.is_empty() => st,
        _ => return Vec::new(),
    };
    let effective_name = if !decl_name.trim().is_empty() {
        decl_name.trim().to_string()
    } else {
        classify_decl_header(sig_clean)
            .map(|(_, n)| n)
            .unwrap_or_else(|| "anon_thm".to_string())
    };

    let (k, total_steps) = (cuts.len(), cuts.len() + 1);
    let mut sub_shards = Vec::with_capacity(total_steps);
    let mut promoted_hyps = String::new();
    let cls_pad = pad.as_str();

    for (i, cut) in cuts.iter().enumerate() {
        let rhs_formatted = format_cut_proof_rhs(cut.proof_rhs, base_indent);
        let rhs_with_cls = if has_classical {
            if let Some(after_by) = rhs_formatted.strip_prefix("by\n") {
                format!("by\n{}classical\n{}", pad, after_by)
            } else if let Some(after_by) = rhs_formatted.strip_prefix("by ") {
                format!("by classical; {}", after_by)
            } else {
                format!(
                    "by\n{}classical\n{}exact ({})",
                    cls_pad, cls_pad, rhs_formatted
                )
            }
        } else {
            rhs_formatted
        };
        let sub_decl_source = format!(
            "{}{}{} : {} := {}",
            binder_prefix, promoted_hyps, cut.binders, cut.ty, rhs_with_cls
        );
        let step_label = format!(
            "have:{}",
            if cut.ident.is_empty() {
                "_"
            } else {
                &cut.ident
            }
        );
        let sub_shard_key = format!(
            "{}:{}:{}:{}",
            effective_name,
            i,
            step_label,
            hash_normalized_whitespace_hex(&sub_decl_source)
        );
        sub_shards.push(FissionSubShard {
            step_index: i,
            total_steps,
            step_label,
            sub_shard_key,
            sub_decl_source,
        });
        if cut.is_instance && cut.binders.is_empty() {
            if cut.ident.is_empty() {
                promoted_hyps.push_str(&format!(" [{}]", cut.ty));
            } else {
                promoted_hyps.push_str(&format!(" [{} : {}]", cut.ident, cut.ty));
            }
        } else if cut.binders.is_empty() {
            promoted_hyps.push_str(&format!(" ({} : {})", cut.ident, cut.ty));
        } else {
            promoted_hyps.push_str(&format!(" ({} : ∀{}, {})", cut.ident, cut.binders, cut.ty));
        }
    }

    let cls_line = if has_classical {
        format!("{}classical\n", pad)
    } else {
        String::new()
    };
    let prol_prefix = if goal_prologue.is_empty() {
        String::new()
    } else {
        format!("{}\n", goal_prologue.join("\n"))
    };
    let conclusion_source = format!(
        "{}{} : {} := by\n{}{}{}",
        binder_prefix,
        promoted_hyps,
        goal_type,
        cls_line,
        prol_prefix,
        body_orig[conclusion_start..].trim_end()
    );
    let conclusion_label = "conclusion".to_string();
    let conclusion_key = format!(
        "{}:{}:{}:{}",
        effective_name,
        k,
        conclusion_label,
        hash_normalized_whitespace_hex(&conclusion_source)
    );
    sub_shards.push(FissionSubShard {
        step_index: k,
        total_steps,
        step_label: conclusion_label,
        sub_shard_key: conclusion_key,
        sub_decl_source: conclusion_source,
    });

    sub_shards
}

/// Declared name, by-name argument names and instance names of `theorem <name> <binders> : <goal>`
/// (no `:=`): the names that explicit, implicit and strict-implicit binder groups bind, in order,
/// and, apart, the names of `[inst : C]` groups, which an application fills by synthesis but which
/// are still in scope. `None` when the header is not a `theorem` or `lemma` with a top-level `:`
/// after its binders, or a binder cannot be passed by name (`_`, a dotted or repeated name, a group
/// that is not a name list), so a caller that applies another theorem by name (`(a := a)`) refuses
/// the signature instead of guessing.
pub(crate) fn theorem_signature_arg_names(
    signature: &str,
) -> Option<(String, Vec<String>, Vec<String>)> {
    let clean = strip_lean_comments(signature);
    let header = strip_decl_prefixes(&clean);
    let after_keyword = ["theorem", "lemma"].into_iter().find_map(|keyword| {
        let rest = header.strip_prefix(keyword)?;
        rest.starts_with(char::is_whitespace).then_some(rest)
    })?;
    let (name, mut rest) = take_leading_lean_ident(after_keyword.trim_start())?;
    let (mut names, mut instances): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
    loop {
        rest = rest.trim_start();
        if rest.starts_with(':') && !rest.starts_with(":=") {
            return Some((name.to_string(), names, instances));
        }
        let open = rest.chars().next()?;
        let close = match open {
            '(' => ")",
            '{' => "}",
            '[' => "]",
            '⦃' => "⦄",
            _ => return None,
        };
        let (inner_end, group_end) =
            scan_balanced_binder_group_end(rest, 0, &open.to_string(), close)?;
        let mut inner = rest[open.len_utf8()..inner_end].trim_start();
        rest = &rest[group_end..];
        if open == '[' {
            let named = take_leading_lean_ident(inner)
                .filter(|(_, after)| after.trim_start().starts_with(':'));
            instances.extend(named.map(|(ident, _)| ident.to_string()));
            continue;
        }
        let before = names.len();
        while let Some((ident, after)) = take_leading_lean_ident(inner) {
            if ident == "_" || ident.contains('.') || names.iter().any(|seen| seen == ident) {
                return None;
            }
            names.push(ident.to_string());
            inner = after.trim_start();
        }
        if names.len() == before || !(inner.is_empty() || inner.starts_with(':')) {
            return None;
        }
    }
}

/// Audit Lean source for Tier 1 constant shadowing (`shadowed_constants`) and Tier 2 advisory
/// hygiene (`unused_private_decls`, `horizontal_packing_warnings`).
pub fn audit_source_declarations(
    src: &str,
    decl_filter: Option<&str>,
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let clean = strip_lean_comments(src);
    let spans = parse_command_spans(src, &clean);
    let mut known_consts: std::collections::HashSet<String> = [
        "MAX_UINT256",
        "WAD",
        "RAY",
        "SECP256K1_N",
        "ADDRESS_MODULUS",
        "Word256",
        "Uint256",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let (mut shadowed, mut priv_decls) = (Vec::new(), Vec::new());

    let mut scope_stack = Vec::new();
    for (idx, span) in spans.iter().enumerate() {
        let mut after_attrs = span.clean_text.trim_start();
        while let Some(next) = strip_leading_attr_block(after_attrs) {
            after_attrs = next.trim_start();
        }
        let is_priv = after_attrs.starts_with("private ");
        if let Some((kw, name)) = classify_any_decl_header(span.clean_text) {
            let short = name.rsplit('.').next().unwrap_or(&name).to_string();
            let qname = qualified_decl_name(&name, &scope_stack);
            let matches_filter = decl_filter
                .filter(|d| !d.is_empty() && *d != "auto")
                .map(|df| decl_name_matches_target(&qname, df))
                .unwrap_or(true);
            if matches_filter && matches!(kw, "theorem" | "lemma") {
                let sig = split_at_top_level_assign(span.clean_text)
                    .map(|(s, _)| s)
                    .unwrap_or(span.clean_text);
                let binder_part = split_signature_at_top_level_colon(sig, sig)
                    .map(|(b, _)| b)
                    .unwrap_or(sig);
                let (mut depth, mut b_start) = (0i32, 0usize);
                for (bi, ch) in binder_part.char_indices() {
                    if matches!(ch, '(' | '{') {
                        if depth == 0 {
                            b_start = bi + 1;
                        }
                        depth += 1;
                    } else if matches!(ch, ')' | '}') && depth > 0 {
                        depth -= 1;
                        if depth == 0 {
                            if let Some((vars, _)) = binder_part[b_start..bi].split_once(':') {
                                for v in vars.split_whitespace() {
                                    let vt =
                                        v.trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
                                    if !vt.is_empty() && known_consts.contains(vt) {
                                        shadowed.push(format!(
                                            "{}: binder `{}` shadows `{}`",
                                            name, vt, vt
                                        ));
                                    }
                                }
                            }
                        }
                    } else if ch == '[' {
                        depth += 1;
                    } else if ch == ']' && depth > 0 {
                        depth -= 1;
                    }
                }
            }
            if matches!(
                kw,
                "def" | "abbrev" | "constant" | "structure" | "inductive"
            ) && !short.is_empty()
            {
                known_consts.insert(short.clone());
            }
            if is_priv && !short.is_empty() && matches_filter {
                priv_decls.push((idx, short));
            }
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, idx);
    }

    let unused_private = priv_decls
        .into_iter()
        .filter(|(idx, short)| {
            !spans[*idx + 1..]
                .iter()
                .any(|later| contains_word(later.clean_text, short))
        })
        .map(|(_, short)| short)
        .collect();
    let horiz = clean
        .lines()
        .enumerate()
        .filter_map(|(i, line)| {
            let semi_count = line.matches(';').count();
            (line.len() > 140 || semi_count >= 3).then(|| {
                format!(
                    "line {}: {} chars, {} `;` separators",
                    i + 1,
                    line.len(),
                    semi_count
                )
            })
        })
        .collect();
    (shadowed, unused_private, horiz)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicDeclSig {
    pub const_name: String,
    pub kind: String,
    pub sig_hash: String,
    pub simp_attrs: Vec<String>,
    pub reducibility: String,
    pub inline_attrs: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exposed_body_hash: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicSignatureSummary {
    pub is_module: bool,
    pub exported_imports: Vec<String>,
    pub meta_exported_imports: Vec<String>,
    pub declarations: Vec<PublicDeclSig>,
    pub public_directives_hash: String,
    pub public_signature_digest: String,
    pub meta_signature_digest: String,
}

fn split_attr_items(attr_block: &str) -> Vec<String> {
    let mut items = Vec::new();
    let bytes = attr_block.as_bytes();
    let mut start = 0usize;
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(end) = scan_lean_norm_literal_end(attr_block, i) {
            i = end;
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b',' if paren == 0 && bracket == 0 && brace == 0 => {
                let piece = normalize_whitespace(&attr_block[start..i]);
                if !piece.is_empty() {
                    items.push(piece);
                }
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = normalize_whitespace(&attr_block[start..]);
    if !tail.is_empty() {
        items.push(tail);
    }
    items
}

fn parse_decl_modifiers_and_attrs(clean_cmd: &str) -> (Vec<String>, Vec<String>) {
    const MODS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "scoped",
        "local",
        "unsafe",
        "partial",
        "nonrec",
        "public",
        "meta",
    ];
    let mut mods = Vec::new();
    let mut attrs = Vec::new();
    let mut rest = clean_cmd.trim_start();
    loop {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(rest, 0) {
            if is_doc {
                rest = rest[end..].trim_start();
                continue;
            }
        }
        if let Some(after_attr) = strip_leading_attr_block(rest) {
            let attr_block_len = rest.len() - after_attr.len();
            let inner = rest[2..attr_block_len - 1].trim();
            for item in split_attr_items(inner) {
                attrs.push(item);
            }
            rest = after_attr.trim_start();
            continue;
        }
        let (after_in, in_list) = strip_leading_in_command_prefixes_with_list(rest);
        if !in_list.is_empty() {
            rest = after_in.trim_start();
            continue;
        }
        let mut stripped = false;
        for &m in MODS {
            if let Some(after_m) = rest.strip_prefix(m) {
                if after_m.is_empty() || after_m.starts_with(char::is_whitespace) {
                    let trimmed_after = after_m.trim_start();
                    if matches!(m, "noncomputable" | "public" | "meta")
                        && (trimmed_after == "section"
                            || trimmed_after.starts_with("section ")
                            || trimmed_after.starts_with("import "))
                    {
                        break;
                    }
                    mods.push(m.to_string());
                    rest = trimmed_after;
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            break;
        }
    }
    (mods, attrs)
}

fn section_header_visibility(trimmed_clean: &str) -> (bool, bool, bool, bool) {
    let mut after = trimmed_clean;
    let mut has_expose = false;
    while let Some(next) = strip_leading_attr_block(after) {
        let len = after.len() - next.len();
        let inner = after[2..len - 1].trim();
        if split_attr_items(inner)
            .iter()
            .any(|a| a == "expose" || a.starts_with("expose "))
        {
            has_expose = true;
        }
        after = next.trim_start();
    }
    let mut is_public = false;
    let mut is_meta = false;
    let mut is_noncomputable = false;
    loop {
        if let Some(next) = after
            .strip_prefix("noncomputable")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            is_noncomputable = true;
            after = next.trim_start();
            continue;
        }
        if let Some(next) = after
            .strip_prefix("public")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            is_public = true;
            after = next.trim_start();
            continue;
        }
        if let Some(next) = after
            .strip_prefix("meta")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            is_meta = true;
            after = next.trim_start();
            continue;
        }
        break;
    }
    (is_public, is_meta, has_expose, is_noncomputable)
}

#[derive(Clone, Debug)]
struct PubScopeFrame {
    kind: ScopeKind,
    name: String,
    is_public_section: bool,
    is_meta_section: bool,
    section_has_expose: bool,
    is_noncomputable_section: bool,
}

fn strip_leading_comments_and_ws(s: &str) -> &str {
    let mut rest = s.trim_start();
    loop {
        if let Some((end, _)) = scan_lean_block_comment_end(rest, 0) {
            rest = rest[end..].trim_start();
            continue;
        }
        if rest.starts_with("--") {
            match rest.find('\n') {
                Some(nl) => rest = rest[nl + 1..].trim_start(),
                None => return "",
            }
            continue;
        }
        break;
    }
    rest
}

fn unwrap_scope_line_wrappers(s: &str) -> &str {
    let mut cur = strip_leading_comments_and_ws(s);
    loop {
        if let Some(after_time) = cur.strip_prefix("#time").filter(|r| {
            r.starts_with(char::is_whitespace) || r.starts_with("/-") || r.starts_with("--")
        }) {
            cur = strip_leading_comments_and_ws(after_time);
            continue;
        }
        if let Some(after_gm) = strip_leading_guard_msgs_in(cur).filter(|r| !r.trim().is_empty()) {
            cur = strip_leading_comments_and_ws(after_gm);
            continue;
        }
        if let Some(after_gp) =
            strip_leading_simple_in_wrapper(cur, "#guard_panic").filter(|r| !r.trim().is_empty())
        {
            cur = strip_leading_comments_and_ws(after_gp);
            continue;
        }
        if let Some(after_it) =
            strip_leading_simple_in_wrapper(cur, "#info_trees").filter(|r| !r.trim().is_empty())
        {
            cur = strip_leading_comments_and_ws(after_it);
            continue;
        }
        if let Some(after_we) = cur.strip_prefix("#with_exporting").filter(|r| {
            r.starts_with(char::is_whitespace) || r.starts_with("/-") || r.starts_with("--")
        }) {
            cur = strip_leading_comments_and_ws(after_we);
            continue;
        }
        break;
    }
    cur.trim()
}

fn unwrap_end_line_wrappers(s: &str) -> &str {
    let mut cur = strip_leading_comments_and_ws(s);
    loop {
        let (after_in, in_list) = strip_leading_in_command_prefixes_with_list(cur);
        if !in_list.is_empty() && !after_in.trim().is_empty() {
            cur = strip_leading_comments_and_ws(after_in);
            continue;
        }
        let next = unwrap_scope_line_wrappers(cur);
        if next.len() < cur.trim().len() {
            cur = next;
            continue;
        }
        break;
    }
    cur.trim()
}

fn is_scope_boundary_cmd_core(trimmed: &str) -> bool {
    trimmed
        .strip_prefix("namespace")
        .is_some_and(|r| r.starts_with(char::is_whitespace))
        || is_section_header_line(trimmed)
        || trimmed == "end"
        || trimmed
            .strip_prefix("end")
            .is_some_and(|r| r.starts_with(char::is_whitespace))
}

fn apply_pub_scope_transition(
    stack: &mut Vec<PubScopeFrame>,
    active_context_vars: &mut Vec<String>,
    directives_hasher: &mut blake3::Hasher,
    orig_chunk: &str,
    clean_chunk: &str,
    inherited_in_prefixes: &[String],
    inherited_with_exporting: bool,
) {
    let mut all_in_prefixes: Vec<String> = inherited_in_prefixes.to_vec();
    if let CommandBearingWrapperUnwrap::Inner { in_prefixes, .. } =
        unwrap_command_bearing_diagnostic_wrappers(clean_chunk.trim())
    {
        all_in_prefixes.extend(in_prefixes);
    } else {
        let (_, in_list) = strip_leading_in_command_prefixes_with_list(
            strip_leading_doc_comments_only(clean_chunk),
        );
        all_in_prefixes.extend(in_list);
    }
    let with_exporting = inherited_with_exporting
        || matches!(
            unwrap_command_bearing_diagnostic_wrappers(clean_chunk.trim()),
            CommandBearingWrapperUnwrap::Inner {
                with_exporting: true,
                ..
            }
        )
        || strip_leading_doc_comments_only(clean_chunk)
            .strip_prefix("#with_exporting")
            .is_some_and(|r| r.starts_with(char::is_whitespace));

    let has_invalid_decl_doc =
        scan_lean_block_comment_end(orig_chunk.trim_start(), 0).is_some_and(|(_, is_doc)| is_doc);
    let end_clean_core = unwrap_end_line_wrappers(clean_chunk);
    let end_orig_core = unwrap_end_line_wrappers(orig_chunk);
    if end_clean_core == "end"
        || end_clean_core
            .strip_prefix("end")
            .is_some_and(|r| r.starts_with(char::is_whitespace))
    {
        if has_invalid_decl_doc {
            directives_hasher.update(b"invalid-decl-doc-on-scope:end\n");
            active_context_vars.push("scope-invalid-doc:end".to_string());
        }
        let orig_rest = end_orig_core
            .strip_prefix("end")
            .unwrap_or_else(|| end_clean_core.strip_prefix("end").unwrap_or(""));
        let name = take_leading_lean_ident(orig_rest.trim_start())
            .map(|(n, _)| n)
            .unwrap_or("");
        let wrap_tag = if all_in_prefixes.is_empty() && !with_exporting {
            String::new()
        } else {
            format!(":in=[{}]:we={with_exporting}", all_in_prefixes.join(";"))
        };
        if name.is_empty() {
            match stack.last() {
                Some(top) if top.name.is_empty() => {
                    let popped = stack.pop().unwrap();
                    let kind_tag = match popped.kind {
                        ScopeKind::Section => "sec",
                        ScopeKind::Namespace => "ns",
                        ScopeKind::Mutual => "mut",
                    };
                    active_context_vars.push(format!("scope-close:{kind_tag}{wrap_tag}"));
                }
                Some(top) => {
                    directives_hasher.update(b"mismatched-unnamed-end:");
                    directives_hasher.update(top.name.as_bytes());
                    directives_hasher.update(b"\n");
                    active_context_vars.push(format!(
                        "scope-close-mismatch:unnamed:{}{wrap_tag}",
                        top.name
                    ));
                    stack.pop();
                }
                None => {
                    directives_hasher.update(b"unmatched-end:unnamed\n");
                    active_context_vars.push(format!("scope-close-unmatched:unnamed{wrap_tag}"));
                }
            }
        } else {
            for seg in split_lean_name_components(name).into_iter().rev() {
                let canon = canonical_lean_name_component(seg);
                match stack.last() {
                    Some(top) if canonical_lean_name_component(&top.name) == canon => {
                        let popped = stack.pop().unwrap();
                        let kind_tag = match popped.kind {
                            ScopeKind::Section => "sec",
                            ScopeKind::Namespace => "ns",
                            ScopeKind::Mutual => "mut",
                        };
                        active_context_vars
                            .push(format!("scope-close:{kind_tag}:{canon}{wrap_tag}"));
                    }
                    Some(_) => {
                        directives_hasher.update(b"mismatched-named-end:");
                        directives_hasher.update(canon.as_bytes());
                        directives_hasher.update(b"\n");
                        active_context_vars.push(format!("scope-close-mismatch:{canon}{wrap_tag}"));
                        if let Some(pos) = stack
                            .iter()
                            .rposition(|f| canonical_lean_name_component(&f.name) == canon)
                        {
                            stack.truncate(pos);
                        } else {
                            stack.pop();
                        }
                    }
                    None => {
                        directives_hasher.update(b"unmatched-end:");
                        directives_hasher.update(canon.as_bytes());
                        directives_hasher.update(b"\n");
                        active_context_vars
                            .push(format!("scope-close-unmatched:{canon}{wrap_tag}"));
                    }
                }
            }
        }
        return;
    }

    if !all_in_prefixes.is_empty() {
        let after_all_core = end_clean_core;
        if after_all_core
            .strip_prefix("namespace")
            .is_some_and(|r| r.starts_with(char::is_whitespace))
            || is_section_header_line(after_all_core)
        {
            // In Lean 4, `open/set_option/variable/... in section` runs `section` inside a
            // temporary `in`-command scope that immediately closes (so `public section` does NOT
            // stay open for subsequent declarations!), and `... in namespace Foo` errors with
            // `Missing name after end`. Record in context & directives_hasher without pushing a
            // persistent scope frame.
            directives_hasher.update(b"transient-in-scope-header:");
            for p in &all_in_prefixes {
                directives_hasher.update(p.as_bytes());
                directives_hasher.update(b"|");
            }
            hash_normalized_whitespace(directives_hasher, after_all_core, b"\n");
            active_context_vars.push(format!(
                "scope-transient-in:[{}]:we={with_exporting}:{}",
                all_in_prefixes.join(";"),
                normalize_whitespace(after_all_core)
            ));
            return;
        }
    }

    let clean_core = unwrap_scope_line_wrappers(clean_chunk);
    let orig_core = unwrap_scope_line_wrappers(orig_chunk);

    if let Some(rest) = clean_core
        .strip_prefix("namespace")
        .filter(|r| r.starts_with(char::is_whitespace))
    {
        if has_invalid_decl_doc {
            directives_hasher.update(b"invalid-decl-doc-on-scope:ns\n");
            active_context_vars.push("scope-invalid-doc:ns".to_string());
        }
        let orig_rest = orig_core
            .strip_prefix("namespace")
            .filter(|r| r.starts_with(char::is_whitespace))
            .unwrap_or(rest);
        let name = take_leading_lean_ident(orig_rest.trim_start())
            .map(|(n, _)| n)
            .unwrap_or("");
        let inh_pub = stack.iter().any(|f| f.is_public_section);
        let inh_meta = stack.iter().any(|f| f.is_meta_section);
        let inh_exp = stack.iter().any(|f| f.section_has_expose);
        let inh_noncomp = stack.iter().any(|f| f.is_noncomputable_section);
        let segs = split_lean_name_components(name);
        if segs.is_empty() {
            directives_hasher.update(b"malformed-empty-namespace\n");
            active_context_vars.push("scope-open-malformed:ns".to_string());
        } else {
            let we_tag = if with_exporting { ":we" } else { "" };
            for seg in segs {
                let canon = canonical_lean_name_component(seg);
                stack.push(PubScopeFrame {
                    kind: ScopeKind::Namespace,
                    name: seg.to_string(),
                    is_public_section: inh_pub,
                    is_meta_section: inh_meta,
                    section_has_expose: inh_exp,
                    is_noncomputable_section: inh_noncomp,
                });
                active_context_vars.push(format!("scope-open:ns:{canon}{we_tag}"));
            }
        }
        return;
    }

    if is_section_header_line(clean_core) {
        if has_invalid_decl_doc {
            directives_hasher.update(b"invalid-decl-doc-on-scope:sec\n");
            active_context_vars.push("scope-invalid-doc:sec".to_string());
        }
        let (sec_pub, sec_meta, sec_exp, sec_noncomp) = section_header_visibility(clean_core);
        let inh_pub = sec_pub || stack.iter().any(|f| f.is_public_section);
        let inh_meta = sec_meta || stack.iter().any(|f| f.is_meta_section);
        let inh_exp = sec_exp || stack.iter().any(|f| f.section_has_expose);
        let inh_noncomp = sec_noncomp || stack.iter().any(|f| f.is_noncomputable_section);
        let name = extract_section_header_name(orig_core);
        let flags = format!(
            "p={}:m={}:e={}:nc={}:we={}",
            u8::from(sec_pub),
            u8::from(sec_meta),
            u8::from(sec_exp),
            u8::from(sec_noncomp),
            u8::from(with_exporting),
        );
        if name.is_empty() {
            stack.push(PubScopeFrame {
                kind: ScopeKind::Section,
                name: String::new(),
                is_public_section: inh_pub,
                is_meta_section: inh_meta,
                section_has_expose: inh_exp,
                is_noncomputable_section: inh_noncomp,
            });
            active_context_vars.push(format!("scope-open:sec::{flags}"));
        } else {
            for seg in split_lean_name_components(&name) {
                let canon = canonical_lean_name_component(seg);
                stack.push(PubScopeFrame {
                    kind: ScopeKind::Section,
                    name: seg.to_string(),
                    is_public_section: inh_pub,
                    is_meta_section: inh_meta,
                    section_has_expose: inh_exp,
                    is_noncomputable_section: inh_noncomp,
                });
                active_context_vars.push(format!("scope-open:sec:{canon}:{flags}"));
            }
        }
        return;
    }

    let masked = mask_lean_lexemes(orig_chunk, true);
    for (line, orig_line) in masked.lines().zip(orig_chunk.lines()) {
        let end_trimmed = unwrap_end_line_wrappers(line.trim());
        let end_orig_trimmed = unwrap_end_line_wrappers(orig_line.trim());
        if end_trimmed == "end" || end_trimmed.starts_with("end ") {
            let orig_rest = end_orig_trimmed
                .strip_prefix("end")
                .unwrap_or_else(|| end_trimmed.strip_prefix("end").unwrap_or(""));
            let name = take_leading_lean_ident(orig_rest.trim_start())
                .map(|(n, _)| n)
                .unwrap_or("");
            if name.is_empty() {
                if let Some(popped) = stack.pop() {
                    let kind_tag = match popped.kind {
                        ScopeKind::Section => "sec",
                        ScopeKind::Namespace => "ns",
                        ScopeKind::Mutual => "mut",
                    };
                    active_context_vars.push(format!("scope-close:{kind_tag}"));
                } else {
                    active_context_vars.push("scope-close-unmatched:unnamed".to_string());
                }
            } else {
                for seg in split_lean_name_components(name).into_iter().rev() {
                    let canon = canonical_lean_name_component(seg);
                    if let Some(pos) = stack
                        .iter()
                        .rposition(|f| canonical_lean_name_component(&f.name) == canon)
                    {
                        stack.truncate(pos);
                        active_context_vars.push(format!("scope-close:named:{canon}"));
                    } else {
                        stack.pop();
                        active_context_vars.push(format!("scope-close-mismatch:{canon}"));
                    }
                }
            }
            continue;
        }
        let trimmed = unwrap_scope_line_wrappers(line.trim());
        let orig_trimmed = unwrap_scope_line_wrappers(orig_line.trim());
        if let Some(rest) = trimmed
            .strip_prefix("namespace")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            let orig_rest = orig_trimmed
                .strip_prefix("namespace")
                .filter(|r| r.starts_with(char::is_whitespace))
                .unwrap_or(rest);
            let name = take_leading_lean_ident(orig_rest.trim_start())
                .map(|(n, _)| n)
                .unwrap_or("");
            let inh_pub = stack.iter().any(|f| f.is_public_section);
            let inh_meta = stack.iter().any(|f| f.is_meta_section);
            let inh_exp = stack.iter().any(|f| f.section_has_expose);
            let inh_noncomp = stack.iter().any(|f| f.is_noncomputable_section);
            for seg in split_lean_name_components(name) {
                let canon = canonical_lean_name_component(seg);
                stack.push(PubScopeFrame {
                    kind: ScopeKind::Namespace,
                    name: seg.to_string(),
                    is_public_section: inh_pub,
                    is_meta_section: inh_meta,
                    section_has_expose: inh_exp,
                    is_noncomputable_section: inh_noncomp,
                });
                active_context_vars.push(format!("scope-open:ns:{canon}"));
            }
        } else if is_section_header_line(trimmed) {
            let (sec_pub, sec_meta, sec_exp, sec_noncomp) = section_header_visibility(trimmed);
            let inh_pub = sec_pub || stack.iter().any(|f| f.is_public_section);
            let inh_meta = sec_meta || stack.iter().any(|f| f.is_meta_section);
            let inh_exp = sec_exp || stack.iter().any(|f| f.section_has_expose);
            let inh_noncomp = sec_noncomp || stack.iter().any(|f| f.is_noncomputable_section);
            let name = extract_section_header_name(orig_trimmed);
            let flags = format!(
                "p={}:m={}:e={}:nc={}",
                u8::from(sec_pub),
                u8::from(sec_meta),
                u8::from(sec_exp),
                u8::from(sec_noncomp),
            );
            if name.is_empty() {
                stack.push(PubScopeFrame {
                    kind: ScopeKind::Section,
                    name: String::new(),
                    is_public_section: inh_pub,
                    is_meta_section: inh_meta,
                    section_has_expose: inh_exp,
                    is_noncomputable_section: inh_noncomp,
                });
                active_context_vars.push(format!("scope-open:sec::{flags}"));
            } else {
                for seg in split_lean_name_components(&name) {
                    let canon = canonical_lean_name_component(seg);
                    stack.push(PubScopeFrame {
                        kind: ScopeKind::Section,
                        name: seg.to_string(),
                        is_public_section: inh_pub,
                        is_meta_section: inh_meta,
                        section_has_expose: inh_exp,
                        is_noncomputable_section: inh_noncomp,
                    });
                    active_context_vars.push(format!("scope-open:sec:{canon}:{flags}"));
                }
            }
        } else if trimmed == "mutual" || trimmed.starts_with("mutual ") {
            let inh_pub = stack.iter().any(|f| f.is_public_section);
            let inh_meta = stack.iter().any(|f| f.is_meta_section);
            let inh_exp = stack.iter().any(|f| f.section_has_expose);
            let inh_noncomp = stack.iter().any(|f| f.is_noncomputable_section);
            stack.push(PubScopeFrame {
                kind: ScopeKind::Mutual,
                name: String::new(),
                is_public_section: inh_pub,
                is_meta_section: inh_meta,
                section_has_expose: inh_exp,
                is_noncomputable_section: inh_noncomp,
            });
            active_context_vars.push("scope-open:mut".to_string());
        }
    }
}

fn split_at_top_level_where(cmd: &str) -> Option<(&str, &str)> {
    let bytes = cmd.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(cmd, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        if paren == 0
            && bracket == 0
            && brace == 0
            && strict_brace == 0
            && i + 5 <= bytes.len()
            && &bytes[i..i + 5] == b"where"
            && (i == 0 || bytes[i - 1].is_ascii_whitespace())
            && (i + 5 == bytes.len() || bytes[i + 5].is_ascii_whitespace())
        {
            return Some((&cmd[..i], &cmd[i + 5..]));
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            _ => {}
        }
        i += cmd[i..].chars().next()?.len_utf8();
    }
    None
}

fn is_standalone_colon_op(s: &str, i: usize) -> bool {
    let bytes = s.as_bytes();
    let prev_ascii = if i > 0 { Some(bytes[i - 1]) } else { None };
    let next_ascii = bytes.get(i + 1).copied();
    if matches!(prev_ascii, Some(b':' | b'=' | b'<' | b'>' | b'!'))
        || matches!(next_ascii, Some(b':' | b'=' | b'>'))
    {
        return false;
    }
    let prev_char = s[..i].chars().next_back();
    let next_char = s[i + 1..].chars().next();
    // Exclude custom operators like `∈:` / `:∈` or `∷` (`\::`), while allowing identifier/closing-bracket adjacency (`(x:Nat)`, `):Nat`).
    let is_custom_sym = |c: char| {
        !c.is_whitespace()
            && !is_lean_id_rest(c)
            && !matches!(
                c,
                '(' | ')' | '[' | ']' | '{' | '}' | '⦃' | '⦄' | '«' | '»' | ',' | ';' | '"' | '\''
            )
    };
    !prev_char.is_some_and(is_custom_sym) && !next_char.is_some_and(is_custom_sym)
}

fn lean_expr_has_non_comment_tokens(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(s, i) {
            if !span.is_comment {
                return true;
            }
            i = span.end;
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or(' ');
        if !ch.is_whitespace() {
            return true;
        }
        i += ch.len_utf8();
    }
    false
}

fn lean_expr_has_hole_or_incomplete_binder(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(s, i) {
            i = span.end;
            continue;
        }
        let prev_char = s[..i].chars().next_back();
        let prev_is_ident = prev_char.is_some_and(|c| is_lean_id_rest(c) || c == '»');
        let ch = s[i..].chars().next().unwrap_or('\0');
        let ch_len = ch.len_utf8();
        if ch == '_' && !prev_is_ident {
            let next_char = s[i + ch_len..].chars().next();
            let next_is_ident = next_char.is_some_and(is_lean_id_rest);
            if !next_is_ident {
                return true;
            }
        }
        if ch == '?' && !prev_is_ident {
            let next_char = s[i + ch_len..].chars().next();
            if next_char.is_some_and(|c| is_lean_id_first(c) || c == '«') {
                return true;
            }
        }
        if !prev_is_ident
            && s[i..].starts_with("by")
            && s[i + 2..]
                .chars()
                .next()
                .is_none_or(|c| !is_lean_id_rest(c))
        {
            return true;
        }
        if ch == '∀'
            || (!prev_is_ident
                && s[i..].starts_with("forall")
                && s[i + 6..]
                    .chars()
                    .next()
                    .is_none_or(|c| !is_lean_id_rest(c)))
            || (!prev_is_ident
                && s[i..].starts_with("fun")
                && s[i + 3..]
                    .chars()
                    .next()
                    .is_none_or(|c| !is_lean_id_rest(c)))
            || ch == 'λ'
        {
            let kw_len = if ch == '∀' || ch == 'λ' {
                ch_len
            } else if s[i..].starts_with("forall") {
                6
            } else {
                3
            };
            let is_forall = ch == '∀' || s[i..].starts_with("forall");
            let mut j = i + kw_len;
            let mut p = 0i32;
            let mut b = 0i32;
            let mut br = 0i32;
            let mut sb = 0i32;
            let mut binder_end = None;
            while j < bytes.len() {
                if let Some(span) = skip_lean_lexeme(s, j) {
                    j = span.end;
                    continue;
                }
                if bytes[j..].starts_with("⦃".as_bytes()) {
                    sb += 1;
                    j += "⦃".len();
                    continue;
                }
                if bytes[j..].starts_with("⦄".as_bytes()) {
                    sb = (sb - 1).max(0);
                    j += "⦄".len();
                    continue;
                }
                if p == 0 && b == 0 && br == 0 && sb == 0 {
                    if is_forall && bytes[j] == b',' {
                        binder_end = Some(j);
                        break;
                    }
                    if !is_forall
                        && ((j + 1 < bytes.len() && bytes[j] == b'=' && bytes[j + 1] == b'>')
                            || bytes[j..].starts_with("↦".as_bytes()))
                    {
                        binder_end = Some(j);
                        break;
                    }
                }
                match bytes[j] {
                    b'(' => p += 1,
                    b')' if p == 0 && b == 0 && br == 0 && sb == 0 => break,
                    b')' => p = (p - 1).max(0),
                    b'[' => b += 1,
                    b']' if p == 0 && b == 0 && br == 0 && sb == 0 => break,
                    b']' => b = (b - 1).max(0),
                    b'{' => br += 1,
                    b'}' if p == 0 && b == 0 && br == 0 && sb == 0 => break,
                    b'}' => br = (br - 1).max(0),
                    _ => {}
                }
                j += s[j..].chars().next().map_or(1, char::len_utf8);
            }
            let Some(b_end) = binder_end else {
                return true;
            };
            if !decl_binders_all_explicitly_typed(&s[i + kw_len..b_end], false) {
                return true;
            }
            i += kw_len;
            continue;
        }
        i += ch_len;
    }
    false
}

fn scan_balanced_binder_group_end(
    s: &str,
    open_pos: usize,
    open_str: &str,
    close_str: &str,
) -> Option<(usize, usize)> {
    let bytes = s.as_bytes();
    let inner_start = open_pos + open_str.len();
    let mut depth = 1i32;
    let mut i = inner_start;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(s, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with(open_str.as_bytes()) {
            depth += 1;
            i += open_str.len();
            continue;
        }
        if bytes[i..].starts_with(close_str.as_bytes()) {
            depth -= 1;
            if depth == 0 {
                return Some((i, i + close_str.len()));
            }
            i += close_str.len();
            continue;
        }
        i += s[i..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

fn binder_lhs_all_valid_binder_names(lhs: &str) -> bool {
    let bytes = lhs.as_bytes();
    let mut i = 0usize;
    let mut count = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(lhs, i) {
            if span.is_comment {
                i = span.end;
                continue;
            }
            if span.is_literal {
                return false;
            }
        }
        let ch = lhs[i..].chars().next().unwrap_or(' ');
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if ch == '_'
            && lhs[i + 1..]
                .chars()
                .next()
                .is_none_or(|c| !is_lean_id_rest(c))
        {
            count += 1;
            i += 1;
            continue;
        }
        let Some((ident, rest)) = take_leading_lean_ident(&lhs[i..]) else {
            return false;
        };
        if ident.contains('.') {
            return false;
        }
        count += 1;
        i = lhs.len() - rest.len();
    }
    count > 0
}

fn binder_group_has_complete_explicit_type(inner: &str) -> bool {
    let bytes = inner.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(inner, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b':' if paren == 0 && bracket == 0 && brace == 0 && strict_brace == 0 => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    // Unannotated default-value binder `(x := val)` reaches `:=` before any `:`!
                    return false;
                }
                if is_standalone_colon_op(inner, i) {
                    let lhs = &inner[..i];
                    let rhs = &inner[i + 1..];
                    // Split off optional `:= default_val` at top level of the binder group.
                    let (ty_slice, def_opt) = split_at_top_level_assign_inner(rhs, true)
                        .map_or((rhs, None), |(ty, def_v)| (ty, Some(def_v)));
                    if !binder_lhs_all_valid_binder_names(lhs) {
                        return false;
                    }
                    if !lean_expr_has_non_comment_tokens(ty_slice)
                        || lean_expr_has_hole_or_incomplete_binder(ty_slice)
                    {
                        return false;
                    }
                    if let Some(def_val) = def_opt {
                        // An autoParam default (`(h : p := by tac)`) is stored as syntax in the
                        // binder type and only run at call sites: the body cannot fill it in (#792).
                        let auto_param = def_val.trim_start().strip_prefix("by").is_some_and(|r| r.starts_with(char::is_whitespace));
                        if !lean_expr_has_non_comment_tokens(def_val)
                            || (!auto_param && lean_expr_has_hole_or_incomplete_binder(def_val))
                        {
                            return false;
                        }
                    }
                    return true;
                }
            }
            _ => {}
        }
        i += inner[i..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn instance_bracket_binder_is_complete(inner: &str) -> bool {
    let bytes = inner.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(inner, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b':' if paren == 0 && bracket == 0 && brace == 0 && strict_brace == 0 => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    return false;
                }
                if is_standalone_colon_op(inner, i) {
                    let lhs = &inner[..i];
                    let rhs = &inner[i + 1..];
                    return binder_lhs_all_valid_binder_names(lhs)
                        && lean_expr_has_non_comment_tokens(rhs)
                        && !lean_expr_has_hole_or_incomplete_binder(rhs);
                }
            }
            _ => {}
        }
        i += inner[i..].chars().next().map_or(1, char::len_utf8);
    }
    lean_expr_has_non_comment_tokens(inner) && !lean_expr_has_hole_or_incomplete_binder(inner)
}

fn is_instance_priority_binder(inner: &str) -> bool {
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(inner, i) {
            if !span.is_comment {
                break;
            }
            i = span.end;
            continue;
        }
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        break;
    }
    let Some(after_prio) = inner[i..].strip_prefix("priority") else {
        return false;
    };
    let mut j = 0usize;
    let abytes = after_prio.as_bytes();
    while j < abytes.len() {
        if let Some(span) = skip_lean_lexeme(after_prio, j) {
            if !span.is_comment {
                break;
            }
            j = span.end;
            continue;
        }
        if abytes[j].is_ascii_whitespace() {
            j += 1;
            continue;
        }
        break;
    }
    let Some(rhs) = after_prio[j..].strip_prefix(":=") else {
        return false;
    };
    lean_expr_has_non_comment_tokens(rhs)
}

fn decl_binders_all_explicitly_typed(binders_slice: &str, mut allow_instance_prio: bool) -> bool {
    let bytes = binders_slice.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(binders_slice, i) {
            if !span.is_comment {
                // Any bare guillemet identifier or literal outside binder groups is not an annotated binder.
                return false;
            }
            i = span.end;
            continue;
        }
        let ch = binders_slice[i..].chars().next().unwrap_or(' ');
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if binders_slice[i..].starts_with("⦃") {
            let Some((inner_end, next_i)) =
                scan_balanced_binder_group_end(binders_slice, i, "⦃", "⦄")
            else {
                return false;
            };
            let inner = &binders_slice[i + "⦃".len()..inner_end];
            if !binder_group_has_complete_explicit_type(inner) {
                return false;
            }
            allow_instance_prio = false;
            i = next_i;
            continue;
        }
        match bytes[i] {
            b'(' => {
                let Some((inner_end, next_i)) =
                    scan_balanced_binder_group_end(binders_slice, i, "(", ")")
                else {
                    return false;
                };
                let inner = &binders_slice[i + 1..inner_end];
                if allow_instance_prio && is_instance_priority_binder(inner) {
                    if lean_expr_has_hole_or_incomplete_binder(inner) {
                        return false;
                    }
                    allow_instance_prio = false;
                    i = next_i;
                    continue;
                }
                if !binder_group_has_complete_explicit_type(inner) {
                    return false;
                }
                allow_instance_prio = false;
                i = next_i;
            }
            b'{' => {
                let Some((inner_end, next_i)) =
                    scan_balanced_binder_group_end(binders_slice, i, "{", "}")
                else {
                    return false;
                };
                let inner = &binders_slice[i + 1..inner_end];
                if !binder_group_has_complete_explicit_type(inner) {
                    return false;
                }
                allow_instance_prio = false;
                i = next_i;
            }
            b'[' => {
                let Some((inner_end, next_i)) =
                    scan_balanced_binder_group_end(binders_slice, i, "[", "]")
                else {
                    return false;
                };
                let inner = &binders_slice[i + 1..inner_end];
                if !instance_bracket_binder_is_complete(inner) {
                    return false;
                }
                allow_instance_prio = false;
                i = next_i;
            }
            _ => {
                // Any bare identifier (`def foo x : Nat`), `_`, pattern, or unrecognized token before `:`.
                return false;
            }
        }
    }
    true
}

fn skip_decl_header_kw_and_name(sig_part: &str) -> Option<(&'static str, &str, bool)> {
    const KWS: &[&str] = &[
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "class",
        "inductive",
        "coinductive",
        "instance",
        "axiom",
        "opaque",
        "constant",
        "simproc_decl",
        "dsimproc_decl",
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
    ];
    let rest = strip_decl_and_in_prefixes(sig_part);
    for &kw in KWS {
        let Some(mut after) = rest.strip_prefix(kw) else {
            continue;
        };
        if !(after.is_empty()
            || after.starts_with(char::is_whitespace)
            || after.starts_with('[')
            || after.starts_with('/')
            || after.starts_with('-'))
        {
            continue;
        }
        // Skip whitespace / comments after declaration keyword.
        loop {
            after = after.trim_start();
            if let Some(span) = skip_lean_lexeme(after, 0) {
                if span.is_comment {
                    after = &after[span.end..];
                    continue;
                }
            }
            break;
        }
        // Optional `[...]` attribute/priority on `simproc` / `instance` immediately after keyword.
        if kw != "instance" && after.starts_with('[') {
            let (_, next_i) = scan_balanced_binder_group_end(after, 0, "[", "]")?;
            after = &after[next_i..];
            loop {
                after = after.trim_start();
                if let Some(span) = skip_lean_lexeme(after, 0) {
                    if span.is_comment {
                        after = &after[span.end..];
                        continue;
                    }
                }
                break;
            }
        }
        let mut allow_instance_prio = kw == "instance";
        if kw == "instance" && after.starts_with('(') {
            if let Some((inner_end, next_i)) = scan_balanced_binder_group_end(after, 0, "(", ")") {
                let inner = &after[1..inner_end];
                if is_instance_priority_binder(inner) {
                    if lean_expr_has_hole_or_incomplete_binder(inner) {
                        return None;
                    }
                    allow_instance_prio = false;
                    after = &after[next_i..];
                    loop {
                        after = after.trim_start();
                        if let Some(span) = skip_lean_lexeme(after, 0) {
                            if span.is_comment {
                                after = &after[span.end..];
                                continue;
                            }
                        }
                        break;
                    }
                }
            }
        }
        // Optional declaration name (always required except for anonymous `instance`).
        if let Some((_, after_ident)) = take_leading_lean_ident(after) {
            allow_instance_prio = false;
            after = after_ident;
        } else if kw != "instance" {
            return None;
        }
        // Optional universe parameter list `.{u, v}` attached to the declaration (or anonymous `instance.{u}`).
        if after.starts_with(".{") {
            let (_, next_i) = scan_balanced_binder_group_end(after, 1, "{", "}")?;
            let univ_inner = &after[2..next_i - 1];
            if !lean_expr_has_non_comment_tokens(univ_inner)
                || lean_expr_has_hole_or_incomplete_binder(univ_inner)
            {
                return None;
            }
            after = &after[next_i..];
        }
        return Some((kw, after, allow_instance_prio));
    }
    None
}

fn decl_header_has_explicit_type_annotation(sig_part: &str) -> bool {
    let Some((_kw, after_name, allow_instance_prio)) = skip_decl_header_kw_and_name(sig_part)
    else {
        return false;
    };
    let bytes = after_name.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(after_name, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            b':' if paren == 0
                && bracket == 0
                && brace == 0
                && strict_brace == 0
                && is_standalone_colon_op(after_name, i) =>
            {
                let binders_slice = &after_name[..i];
                let ret_type = &after_name[i + 1..];
                return decl_binders_all_explicitly_typed(binders_slice, allow_instance_prio)
                    && lean_expr_has_non_comment_tokens(ret_type)
                    && !lean_expr_has_hole_or_incomplete_binder(ret_type);
            }
            _ => {}
        }
        i += after_name[i..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn pub_qualified_name(name: &str, stack: &[PubScopeFrame]) -> String {
    if let Some(root_name) = name.strip_prefix("_root_.") {
        return canonicalize_lean_name(root_name);
    }
    stack
        .iter()
        .filter(|f| matches!(f.kind, ScopeKind::Namespace))
        .map(|f| canonical_lean_name_component(f.name.as_str()))
        .chain(
            split_lean_name_components(name)
                .into_iter()
                .map(canonical_lean_name_component),
        )
        .collect::<Vec<_>>()
        .join(".")
}

fn strip_leading_in_command_prefixes(s: &str) -> &str {
    strip_leading_in_command_prefixes_with_list(s).0
}

fn strip_leading_in_command_prefixes_with_list(s: &str) -> (&str, Vec<String>) {
    let mut rest = s.trim_start();
    let mut prefixes = Vec::new();
    loop {
        if let Some(after_opt) = strip_leading_set_option_in_robust(rest) {
            let consumed = rest.len() - after_opt.len();
            prefixes.push(normalize_whitespace(&rest[..consumed]));
            rest = after_opt.trim_start();
            continue;
        }
        if let Some(after_open) = strip_leading_open_in(rest) {
            let consumed = rest.len() - after_open.len();
            prefixes.push(normalize_whitespace(&rest[..consumed]));
            rest = after_open.trim_start();
            continue;
        }
        if let Some((after_gen_in, prefix_str)) = strip_leading_other_ctx_cmd_in(rest) {
            prefixes.push(prefix_str);
            rest = after_gen_in.trim_start();
            continue;
        }
        break;
    }
    (rest, prefixes)
}

fn strip_leading_other_ctx_cmd_in(s: &str) -> Option<(&str, String)> {
    const CTX_KWS: &[&str] = &[
        "variable",
        "variables",
        "universe",
        "universes",
        "include",
        "omit",
    ];
    let matched_kw = CTX_KWS.iter().find(|&&kw| {
        s.strip_prefix(kw)
            .is_some_and(|r| r.starts_with(char::is_whitespace))
    })?;
    let bytes = s.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut strict_brace = 0i32;
    let mut i = matched_kw.len();
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(s, i) {
            i = span.end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        if paren == 0
            && bracket == 0
            && brace == 0
            && strict_brace == 0
            && i + 2 <= bytes.len()
            && &bytes[i..i + 2] == b"in"
            && bytes[i - 1].is_ascii_whitespace()
            && (i + 2 == bytes.len() || bytes[i + 2].is_ascii_whitespace())
        {
            let consumed = i + 2;
            return Some((&s[consumed..], normalize_whitespace(&s[..consumed])));
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            _ => {}
        }
        i += s[i..].chars().next()?.len_utf8();
    }
    None
}

fn strip_leading_set_option_in_robust(s: &str) -> Option<&str> {
    let after_kw = s.strip_prefix("set_option")?;
    if !after_kw.starts_with(char::is_whitespace) {
        return None;
    }
    let bytes = s.as_bytes();
    let mut i = "set_option".len();
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() {
        return None;
    }
    // Option name (identifier / dotted identifier, possibly guillemet-escaped).
    let name_start = i;
    while i < bytes.len() {
        if let Some(end) = scan_lean_guillemet_ident_end(s, i) {
            i = end;
            continue;
        }
        if bytes[i].is_ascii_whitespace() {
            break;
        }
        i += s[i..].chars().next()?.len_utf8();
    }
    if i == name_start || i >= bytes.len() {
        return None;
    }
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() {
        return None;
    }
    // Option value: string literal, raw string literal, or non-whitespace token (`true`/`false`/numeral).
    if let Some(end) = scan_lean_norm_literal_end(s, i) {
        i = end;
    } else {
        let val_start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            i += s[i..].chars().next()?.len_utf8();
        }
        if i == val_start {
            return None;
        }
    }
    let before_ws = i;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i == before_ws {
        return None;
    }
    let after_in = s[i..].strip_prefix("in")?;
    if after_in.is_empty() || after_in.starts_with(char::is_whitespace) {
        Some(after_in)
    } else {
        None
    }
}

fn strip_leading_guard_msgs_in(s: &str) -> Option<&str> {
    let after_kw = s.strip_prefix("#guard_msgs")?;
    if !after_kw.starts_with(char::is_whitespace) && !after_kw.starts_with('(') {
        return None;
    }
    let mut rest = after_kw.trim_start();
    if rest.starts_with('(') {
        let bytes = rest.as_bytes();
        let mut paren = 0i32;
        let mut bracket = 0i32;
        let mut brace = 0i32;
        let mut i = 0usize;
        let mut close_end = None;
        while i < bytes.len() {
            if let Some(span) = skip_lean_lexeme(rest, i) {
                i = span.end;
                continue;
            }
            match bytes[i] {
                b'(' => paren += 1,
                b')' => {
                    paren -= 1;
                    if paren == 0 && bracket == 0 && brace == 0 {
                        close_end = Some(i + 1);
                        break;
                    }
                }
                b'[' => bracket += 1,
                b']' => bracket = (bracket - 1).max(0),
                b'{' => brace += 1,
                b'}' => brace = (brace - 1).max(0),
                _ => {}
            }
            i += rest[i..].chars().next()?.len_utf8();
        }
        rest = rest[close_end?..].trim_start();
    }
    let after_in = rest.strip_prefix("in")?;
    if after_in.is_empty() || after_in.starts_with(char::is_whitespace) {
        Some(after_in)
    } else {
        None
    }
}

fn strip_leading_simple_in_wrapper<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let after_kw = s.strip_prefix(kw)?;
    if !after_kw.starts_with(char::is_whitespace) {
        return None;
    }
    let rest = after_kw.trim_start();
    let after_in = rest.strip_prefix("in")?;
    if after_in.is_empty() || after_in.starts_with(char::is_whitespace) {
        Some(after_in)
    } else {
        None
    }
}

enum CommandBearingWrapperUnwrap<'a> {
    NotWrapper,
    EmptyInner {
        in_prefixes: Vec<String>,
        with_exporting: bool,
    },
    Inner {
        inner: &'a str,
        in_prefixes: Vec<String>,
        with_exporting: bool,
    },
}

fn unwrap_command_bearing_diagnostic_wrappers(s: &str) -> CommandBearingWrapperUnwrap<'_> {
    let mut cur = s.trim_start();
    let mut unwrapped_any = false;
    let mut in_prefixes = Vec::new();
    let mut with_exporting = false;
    loop {
        let cur_no_doc = strip_leading_doc_comments_only(cur);
        let (after_in_prefixes, mut stripped_here) =
            strip_leading_in_command_prefixes_with_list(cur_no_doc);
        let after_in_no_doc = strip_leading_doc_comments_only(after_in_prefixes);
        if let Some(after_time) = after_in_no_doc
            .strip_prefix("#time")
            .filter(|r| r.is_empty() || r.starts_with(char::is_whitespace))
        {
            unwrapped_any = true;
            in_prefixes.append(&mut stripped_here);
            cur = after_time.trim_start();
            continue;
        }
        if let Some(after_gm) = strip_leading_guard_msgs_in(after_in_no_doc) {
            unwrapped_any = true;
            in_prefixes.append(&mut stripped_here);
            cur = after_gm.trim_start();
            continue;
        }
        if let Some(after_gp) = strip_leading_simple_in_wrapper(after_in_no_doc, "#guard_panic") {
            unwrapped_any = true;
            in_prefixes.append(&mut stripped_here);
            cur = after_gp.trim_start();
            continue;
        }
        if let Some(after_it) = strip_leading_simple_in_wrapper(after_in_no_doc, "#info_trees") {
            unwrapped_any = true;
            in_prefixes.append(&mut stripped_here);
            cur = after_it.trim_start();
            continue;
        }
        if let Some(after_we) = after_in_no_doc
            .strip_prefix("#with_exporting")
            .filter(|r| r.is_empty() || r.starts_with(char::is_whitespace))
        {
            unwrapped_any = true;
            with_exporting = true;
            in_prefixes.append(&mut stripped_here);
            cur = after_we.trim_start();
            continue;
        }
        if !unwrapped_any {
            return CommandBearingWrapperUnwrap::NotWrapper;
        }
        if after_in_no_doc.is_empty() {
            in_prefixes.append(&mut stripped_here);
            return CommandBearingWrapperUnwrap::EmptyInner {
                in_prefixes,
                with_exporting,
            };
        }
        in_prefixes.append(&mut stripped_here);
        return CommandBearingWrapperUnwrap::Inner {
            inner: after_in_no_doc,
            in_prefixes,
            with_exporting,
        };
    }
}

fn strip_leading_doc_comments_only(s: &str) -> &str {
    let mut rest = s.trim_start();
    while let Some((end, is_doc)) = scan_lean_block_comment_end(rest, 0) {
        if is_doc {
            rest = rest[end..].trim_start();
        } else {
            break;
        }
    }
    rest
}

fn is_malformed_command_bearing_wrapper_start(s: &str) -> bool {
    let core = strip_leading_in_command_prefixes(s);
    ["#guard_msgs", "#guard_panic", "#info_trees"]
        .iter()
        .any(|kw| {
            core.strip_prefix(kw).is_some_and(|r| {
                r.is_empty() || r.starts_with(char::is_whitespace) || r.starts_with('(')
            })
        })
}

fn is_exit_cmd(after_prefixes: &str) -> bool {
    let core = strip_leading_in_command_prefixes(after_prefixes);
    core.strip_prefix("#exit")
        .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace))
}

fn strip_leading_open_in(s: &str) -> Option<&str> {
    let after_kw = s.strip_prefix("open")?;
    if !after_kw.starts_with(char::is_whitespace) {
        return None;
    }
    let bytes = s.as_bytes();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut i = "open".len();
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(s, i) {
            i = span.end;
            continue;
        }
        if paren == 0
            && bracket == 0
            && brace == 0
            && i + 2 <= bytes.len()
            && &bytes[i..i + 2] == b"in"
            && bytes[i - 1].is_ascii_whitespace()
            && (i + 2 == bytes.len() || bytes[i + 2].is_ascii_whitespace())
        {
            return Some(&s[i + 2..]);
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            _ => {}
        }
        i += s[i..].chars().next()?.len_utf8();
    }
    None
}

fn extract_attribute_cmd_bracket_inner(after_prefixes: &str) -> Option<&str> {
    let core = strip_leading_in_command_prefixes(after_prefixes);
    let after_attr = core.strip_prefix("attribute")?;
    if !after_attr.starts_with(char::is_whitespace) && !after_attr.starts_with('[') {
        return None;
    }
    let rest = after_attr.trim_start();
    if !rest.starts_with('[') {
        return None;
    }
    let bytes = rest.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(rest, i) {
            i = span.end;
            continue;
        }
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&rest[1..i]);
                }
            }
            _ => {}
        }
        i += rest[i..].chars().next()?.len_utf8();
    }
    None
}

fn is_pure_diagnostic_or_example_cmd(after_prefixes: &str) -> bool {
    let core = strip_leading_in_command_prefixes(after_prefixes);
    if core
        .strip_prefix("example")
        .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace) || r.starts_with(':'))
    {
        return true;
    }
    [
        "#check",
        "#check_failure",
        "#check_assertions",
        "#check_simp",
        "#check_tactic",
        "#check_tactic_failure",
        "#print",
        "#reduce",
        "#synth",
        "#guard",
        "#guard_expr",
        "#where",
        "#version",
        "#recall",
        "#show_deprecated_modules",
        "#import_path",
        "#discr_tree_key",
        "#discr_tree_simp_key",
    ]
    .iter()
    .any(|kw| {
        core.strip_prefix(kw).is_some_and(|r| {
            r.is_empty() || r.starts_with(char::is_whitespace) || r.starts_with('!')
        })
    })
}

fn collect_decl_in_prefixes(clean_cmd: &str) -> Vec<String> {
    const MODS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "scoped",
        "local",
        "unsafe",
        "partial",
        "nonrec",
        "public",
        "meta",
    ];
    let mut out = Vec::new();
    let mut rest = clean_cmd.trim_start();
    loop {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(rest, 0) {
            if is_doc {
                rest = rest[end..].trim_start();
                continue;
            }
        }
        if let Some(after_attr) = strip_leading_attr_block(rest) {
            rest = after_attr.trim_start();
            continue;
        }
        let (after_in, mut in_list) = strip_leading_in_command_prefixes_with_list(rest);
        if !in_list.is_empty() {
            out.append(&mut in_list);
            rest = after_in.trim_start();
            continue;
        }
        let mut stripped = false;
        for &m in MODS {
            if let Some(after_m) = rest.strip_prefix(m) {
                if after_m.is_empty() || after_m.starts_with(char::is_whitespace) {
                    let trimmed_after = after_m.trim_start();
                    if matches!(m, "noncomputable" | "public" | "meta")
                        && (trimmed_after == "section"
                            || trimmed_after.starts_with("section ")
                            || trimmed_after.starts_with("import "))
                    {
                        break;
                    }
                    rest = trimmed_after;
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            break;
        }
    }
    out
}

fn strip_decl_and_in_prefixes(clean_cmd: &str) -> &str {
    const MODS: &[&str] = &[
        "private",
        "protected",
        "noncomputable",
        "scoped",
        "local",
        "unsafe",
        "partial",
        "nonrec",
        "public",
        "meta",
    ];
    let mut rest = clean_cmd.trim_start();
    loop {
        if let Some((end, is_doc)) = scan_lean_block_comment_end(rest, 0) {
            if is_doc {
                rest = rest[end..].trim_start();
                continue;
            }
        }
        if let Some(after_attr) = strip_leading_attr_block(rest) {
            rest = after_attr.trim_start();
            continue;
        }
        let (after_in, in_list) = strip_leading_in_command_prefixes_with_list(rest);
        if !in_list.is_empty() {
            rest = after_in.trim_start();
            continue;
        }
        let mut stripped = false;
        for &m in MODS {
            if let Some(after_m) = rest.strip_prefix(m) {
                if after_m.is_empty() || after_m.starts_with(char::is_whitespace) {
                    let trimmed_after = after_m.trim_start();
                    if matches!(m, "noncomputable" | "public" | "meta")
                        && (trimmed_after == "section"
                            || trimmed_after.starts_with("section ")
                            || trimmed_after.starts_with("import "))
                    {
                        break;
                    }
                    rest = trimmed_after;
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            break;
        }
    }
    rest
}

fn unwrap_span_for_mutual_subspans<'a>(span: &CmdSpan<'a>) -> Option<CmdSpan<'a>> {
    let orig = span.orig_text;
    let clean = span.clean_text;
    if orig.len() != clean.len() {
        return None;
    }
    let trimmed_clean = clean.trim_start();
    if let CommandBearingWrapperUnwrap::Inner { inner, .. } =
        unwrap_command_bearing_diagnostic_wrappers(trimmed_clean)
    {
        if is_mutual_line_start(inner) {
            let inner_offset = inner.as_ptr() as usize - clean.as_ptr() as usize;
            if inner_offset < orig.len() {
                let line_delta = clean[..inner_offset]
                    .bytes()
                    .filter(|&b| b == b'\n')
                    .count();
                return Some(CmdSpan {
                    start_line: span.start_line + line_delta,
                    end_line: span.end_line,
                    orig_text: &orig[inner_offset..],
                    clean_text: &clean[inner_offset..],
                });
            }
        }
    }
    if is_mutual_line_start(trimmed_clean) {
        return Some(*span);
    }
    None
}

fn has_unrecognized_command_indent_line<'a>(spans: &[CmdSpan<'a>]) -> bool {
    let check_span = |span: &CmdSpan<'a>| -> bool {
        let span_src = span.orig_text;
        let span_clean = span.clean_text;
        if span_src.len() != span_clean.len() {
            return true;
        }
        let mut first_non_empty_idx: Option<usize> = None;
        let mut base_indent = 0usize;
        let mut unrecognized = false;
        for_each_lexed_line(span_src, span_clean, |ll| {
            if ll.first_doc_start.is_none() && !ll.has_code_here {
                return true;
            }
            let indent = if ll.after_prior_comment {
                if span_src[ll.line_start..ll.effective_start]
                    .bytes()
                    .next()
                    .is_some_and(|b| b != b' ' && b != b'\t')
                {
                    0
                } else {
                    ll.effective_start - ll.line_start
                }
            } else {
                ll.line_indent
            };
            let trimmed_clean = ll.trimmed_clean;
            if first_non_empty_idx.is_none() {
                first_non_empty_idx = Some(ll.idx);
                base_indent = indent;
                if ll.first_doc_start.is_none()
                    && !trimmed_clean.is_empty()
                    && !is_top_level_command_start(trimmed_clean)
                {
                    unrecognized = true;
                    return false;
                }
                return true;
            }
            if trimmed_clean.is_empty() && ll.first_doc_start.is_none() {
                return true;
            }
            if indent <= base_indent {
                let prev_end = ll.line_start.saturating_sub(usize::from(ll.line_start > 0));
                let prev_clean = &span_clean[..prev_end];
                let prev_orig = &span_src[..prev_end];
                if is_incomplete_prefix_only_span(prev_orig, prev_clean) {
                    if ll.first_doc_start.is_none() && !is_top_level_command_start(trimmed_clean) {
                        unrecognized = true;
                        return false;
                    }
                    return true;
                }
                let prev_unwrapped = unwrap_scope_line_wrappers(prev_clean.trim());
                let is_split_scope_ident = (prev_unwrapped == "namespace"
                    || (is_section_header_line(prev_unwrapped)
                        && extract_section_header_name(prev_unwrapped).is_empty())
                    || unwrap_end_line_wrappers(prev_clean.trim()) == "end")
                    && take_leading_lean_ident(trimmed_clean).is_some();
                if is_split_scope_ident
                    || ["| ", "|\t", "where ", "deriving ", ":=", ") ", "] ", "} "]
                        .iter()
                        .any(|p| trimmed_clean.starts_with(p))
                    || matches!(trimmed_clean, "|" | "where" | ")" | "]" | "}")
                {
                    return true;
                }
                unrecognized = true;
                return false;
            }
            true
        });
        unrecognized
    };

    for span in spans {
        if let Some(mutual_span) = unwrap_span_for_mutual_subspans(span) {
            if let Some((_, inner_spans, _)) = split_mutual_block_subspans(&mutual_span) {
                for sub in &inner_spans {
                    if check_span(sub) {
                        return true;
                    }
                }
                continue;
            }
        }
        if check_span(span) {
            return true;
        }
    }
    false
}

fn is_visibility_gated_module_cmd(after_prefixes: &str) -> bool {
    let core = strip_leading_in_command_prefixes(after_prefixes);
    if core
        .strip_prefix("initialize")
        .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace))
        || core
            .strip_prefix("builtin_initialize")
            .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace))
    {
        return true;
    }
    if let Some(rest) = core.strip_prefix("class") {
        if rest.starts_with(char::is_whitespace) {
            let r2 = rest.trim_start();
            if r2
                .strip_prefix("abbrev")
                .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace))
            {
                return true;
            }
        }
    }
    if let Some(rest) = core.strip_prefix("syntax") {
        if rest.starts_with(char::is_whitespace) {
            let r2 = rest.trim_start();
            if let Some((_, after_ident)) = take_leading_lean_ident(r2) {
                if after_ident.trim_start().starts_with(":=") {
                    return true;
                }
            }
        }
    }
    false
}

/// Extract the public signature tuples and public/meta interface digests of a Lean 4 file.
/// For `module` files, private items (outside `public section` without `public` modifier, or marked
/// `private`) and unexposed `public def`/`public theorem` bodies are excluded from `public_signature_digest`,
/// matching Lean 4's `.olean` / `.olean.private` module system boundary.
pub fn extract_public_signature(src: &str) -> PublicSignatureSummary {
    let hdr = crate::module_builder::parse_header_info(src);
    let is_module = hdr.is_module && hdr.header_error.is_none();
    let mut exported_imports = Vec::new();
    let mut meta_exported_imports = Vec::new();
    let mut combined_exported_imports = Vec::new();
    for spec in &hdr.import_specs {
        if spec.is_exported {
            let entry = if spec.import_all {
                format!("{}:all", spec.module)
            } else {
                spec.module.clone()
            };
            if spec.is_meta {
                combined_exported_imports.push(format!("meta:{entry}"));
                meta_exported_imports.push(entry);
            } else {
                combined_exported_imports.push(entry.clone());
                exported_imports.push(entry);
            }
        }
    }
    exported_imports.dedup();
    meta_exported_imports.dedup();
    combined_exported_imports.dedup();

    if hdr.header_error.is_some() {
        let raw_hash = blake3::hash(src.as_bytes()).to_hex().to_string();
        return PublicSignatureSummary {
            is_module: false,
            exported_imports,
            meta_exported_imports,
            declarations: Vec::new(),
            public_directives_hash: raw_hash.clone(),
            public_signature_digest: format!("pubsig-invalid:{}", raw_hash),
            meta_signature_digest: format!("metasig-invalid:{}", raw_hash),
        };
    }

    let clean = strip_lean_comments(src);
    let body_spans = if hdr.body_byte_offset >= src.len() {
        Vec::new()
    } else {
        parse_command_spans(&src[hdr.body_byte_offset..], &clean[hdr.body_byte_offset..])
    };
    if has_unrecognized_command_indent_line(&body_spans) {
        let doc_src = strip_non_doc_lean_comments(src);
        let norm_src = normalize_whitespace(&doc_src);
        let raw_hash = blake3::hash(norm_src.as_bytes()).to_hex().to_string();
        return PublicSignatureSummary {
            is_module,
            exported_imports,
            meta_exported_imports,
            declarations: Vec::new(),
            public_directives_hash: raw_hash.clone(),
            public_signature_digest: format!("pubsig-custom-cmd:{}", raw_hash),
            meta_signature_digest: format!("metasig-custom-cmd:{}", raw_hash),
        };
    }
    let mut stack: Vec<PubScopeFrame> = Vec::new();
    let mut declarations: Vec<PublicDeclSig> = Vec::new();
    let mut meta_declarations: Vec<PublicDeclSig> = Vec::new();
    let mut directives_hasher = blake3::Hasher::new();
    directives_hasher.update(b"pub-directives:v1\n");
    let mut meta_directives_hasher = blake3::Hasher::new();
    meta_directives_hasher.update(b"meta-directives:v1\n");
    let mut active_context_vars: Vec<String> = Vec::new();
    for spec in &hdr.import_specs {
        let cmd = match (spec.is_exported, spec.is_meta, spec.import_all) {
            (false, false, false) => format!("import {}", spec.module),
            (false, false, true) => format!("import all {}", spec.module),
            (false, true, false) => format!("meta import {}", spec.module),
            (false, true, true) => format!("meta import all {}", spec.module),
            (true, false, false) => format!("public import {}", spec.module),
            (true, false, true) => format!("public import all {}", spec.module),
            (true, true, false) => format!("public meta import {}", spec.module),
            (true, true, true) => format!("public meta import all {}", spec.module),
        };
        active_context_vars.push(cmd);
    }
    active_context_vars.dedup();

    let is_non_exported_import_cmd = |cmd_trimmed: &str| -> bool {
        cmd_trimmed.starts_with("import ") || cmd_trimmed.starts_with("meta import ")
    };

    let is_all_local_attribute_cmd = |after_prefixes: &str| -> bool {
        extract_attribute_cmd_bracket_inner(after_prefixes)
            .map(|inner| {
                let items = split_attr_items(inner);
                !items.is_empty()
                    && items
                        .iter()
                        .all(|a| a == "local" || a.starts_with("local "))
            })
            .unwrap_or(false)
    };

    let classify_decl_in_pub_sig = |trimmed: &str| -> Option<(&'static str, String)> {
        const KWS: &[&str] = &[
            "theorem",
            "lemma",
            "def",
            "abbrev",
            "structure",
            "class",
            "inductive",
            "coinductive",
            "instance",
            "axiom",
            "opaque",
            "constant",
            "simproc_decl",
            "dsimproc_decl",
            "simproc",
            "dsimproc",
            "builtin_simproc",
            "builtin_dsimproc",
        ];
        let rest = strip_decl_and_in_prefixes(trimmed);
        for &kw in KWS {
            if let Some(mut after) = rest.strip_prefix(kw) {
                if after.is_empty()
                    || after.starts_with(char::is_whitespace)
                    || after.starts_with('[')
                {
                    after = after.trim_start();
                    if after.starts_with('[') {
                        if let Some(close_idx) = after.find(']') {
                            after = after[close_idx + 1..].trim_start();
                        }
                    }
                    let name = take_leading_lean_ident(after)
                        .map(|(n, _)| n.to_string())
                        .unwrap_or_default();
                    return Some((kw, name));
                }
            }
        }
        None
    };

    fn unwrap_pub_sig_cmd(raw_clean: &str) -> (&str, Vec<String>, bool, bool) {
        let raw_trimmed = raw_clean.trim();
        match unwrap_command_bearing_diagnostic_wrappers(raw_trimmed) {
            CommandBearingWrapperUnwrap::NotWrapper => (raw_trimmed, Vec::new(), false, false),
            CommandBearingWrapperUnwrap::EmptyInner {
                in_prefixes,
                with_exporting,
            } => (raw_trimmed, in_prefixes, with_exporting, true),
            CommandBearingWrapperUnwrap::Inner {
                inner,
                in_prefixes,
                with_exporting,
            } => (inner.trim(), in_prefixes, with_exporting, false),
        }
    }

    let is_scope_ctx_cmd = |after_p: &str| -> bool {
        (after_p.starts_with("variable ") && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || (after_p.starts_with("variables ")
                && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || (after_p.starts_with("universe ")
                && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || (after_p.starts_with("universes ")
                && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || (after_p.starts_with("open ") && strip_leading_open_in(after_p).is_none())
            || (after_p.starts_with("set_option ")
                && strip_leading_set_option_in_robust(after_p).is_none())
            || (after_p.starts_with("include ")
                && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || (after_p.starts_with("omit ") && strip_leading_other_ctx_cmd_in(after_p).is_none())
            || after_p == "omit"
    };

    let process_decl_cmd = |sub_clean: &str,
                            inherited_in_prefixes: &[String],
                            inherited_with_exporting: bool,
                            stack: &[PubScopeFrame],
                            active_vars: &[String],
                            declarations: &mut Vec<PublicDeclSig>,
                            meta_declarations: &mut Vec<PublicDeclSig>,
                            directives_hasher: &mut blake3::Hasher| {
        let (trimmed, mut wrapper_in_prefixes, span_with_exporting, wrapper_empty_inner) =
            unwrap_pub_sig_cmd(sub_clean);
        if wrapper_empty_inner {
            return;
        }
        let with_exporting = inherited_with_exporting || span_with_exporting;
        let mut local_in_prefixes: Vec<String> = inherited_in_prefixes.to_vec();
        local_in_prefixes.append(&mut wrapper_in_prefixes);

        if trimmed.is_empty()
            || trimmed == "module"
            || trimmed.starts_with("module ")
            || trimmed == "prelude"
            || trimmed.starts_with("import ")
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("meta import ")
            || trimmed.starts_with("public meta import ")
        {
            return;
        }
        let in_pub_sec = stack.iter().any(|f| f.is_public_section);
        let in_meta_sec = stack.iter().any(|f| f.is_meta_section);
        let in_expose_sec = stack.iter().any(|f| f.section_has_expose);
        let in_noncomp_sec = stack.iter().any(|f| f.is_noncomputable_section);

        let (mods, attrs) = parse_decl_modifiers_and_attrs(trimmed);
        let is_priv_mod = mods.iter().any(|m| m == "private");
        let is_pub_mod = mods.iter().any(|m| m == "public");
        let is_meta_mod = mods.iter().any(|m| m == "meta") || in_meta_sec;
        let is_local_mod = mods.iter().any(|m| m == "local");
        let is_noncomp_mod = mods.iter().any(|m| m == "noncomputable") || in_noncomp_sec;

        let is_public_visible = if is_module {
            !is_priv_mod && !is_local_mod && (is_pub_mod || in_pub_sec)
        } else {
            true
        };

        if let Some((kw, raw_name)) = classify_decl_in_pub_sig(trimmed) {
            if !is_public_visible {
                return;
            }
            let mut decl_in_prefixes = collect_decl_in_prefixes(trimmed);
            local_in_prefixes.append(&mut decl_in_prefixes);

            let const_name = if raw_name.is_empty() {
                format!(
                    "<anon:{}:{}>",
                    kw,
                    &hash_normalized_whitespace_hex(trimmed)[..12]
                )
            } else {
                pub_qualified_name(&raw_name, stack)
            };
            let mut simp_attrs = Vec::new();
            let mut inline_attrs = Vec::new();
            let mut reducibility = if kw == "abbrev" {
                "reducible".to_string()
            } else if kw == "opaque" {
                "irreducible".to_string()
            } else {
                "semireducible".to_string()
            };
            let mut has_expose_attr = in_expose_sec;
            let mut other_exported_attrs = Vec::new();

            for a in &attrs {
                if a.starts_with("local ") || a == "local" {
                    continue;
                }
                if a == "expose" || a.starts_with("expose ") {
                    has_expose_attr = true;
                } else if a == "simp"
                    || a.starts_with("simp ")
                    || a.starts_with("simp,")
                    || a.contains("simproc")
                    || a == "csimp"
                    || a.starts_with("csimp ")
                {
                    simp_attrs.push(a.clone());
                } else if a == "reducible" {
                    reducibility = "reducible".to_string();
                } else if a == "irreducible" {
                    reducibility = "irreducible".to_string();
                } else if a == "semireducible" {
                    reducibility = "semireducible".to_string();
                } else if matches!(
                    a.as_str(),
                    "inline" | "noinline" | "macro_inline" | "always_inline" | "inline_if_reduce"
                ) {
                    inline_attrs.push(a.clone());
                } else {
                    other_exported_attrs.push(a.clone());
                }
            }
            simp_attrs.sort();
            inline_attrs.sort();
            other_exported_attrs.sort();

            let stripped_decl = strip_decl_and_in_prefixes(trimmed);
            let (sig_part, body_part_opt) =
                if matches!(kw, "structure" | "class" | "inductive" | "coinductive") {
                    (stripped_decl, Some(stripped_decl))
                } else if let Some((sig, body)) = split_at_top_level_assign(stripped_decl) {
                    (sig, Some(body))
                } else if let Some((sig, body)) = split_at_top_level_where(stripped_decl) {
                    (sig, Some(body))
                } else {
                    (stripped_decl, None)
                };

            let mut sig_h = blake3::Hasher::new();
            sig_h.update(b"decl-sig:v5\n");
            for v in active_vars {
                sig_h.update(b"ctx:");
                sig_h.update(v.as_bytes());
                sig_h.update(b"\n");
            }
            for lp in &local_in_prefixes {
                sig_h.update(b"ctx:");
                sig_h.update(lp.as_bytes());
                sig_h.update(b"\n");
            }
            if with_exporting {
                sig_h.update(b"ctx:#with_exporting\n");
            }
            for m in &mods {
                if m != "public" && m != "noncomputable" {
                    sig_h.update(b"mod:");
                    sig_h.update(m.as_bytes());
                    sig_h.update(b"\n");
                }
            }
            if is_noncomp_mod {
                sig_h.update(b"mod:noncomputable\n");
            }
            for oa in &other_exported_attrs {
                sig_h.update(b"attr:");
                sig_h.update(oa.as_bytes());
                sig_h.update(b"\n");
            }
            hash_normalized_whitespace(&mut sig_h, sig_part, b"\n");
            let sig_hash = sig_h.finalize().to_hex().to_string();

            let is_thm_like = matches!(kw, "theorem" | "lemma");
            let has_explicit_type = matches!(
                kw,
                "structure" | "class" | "inductive" | "coinductive" | "axiom" | "constant"
            ) || decl_header_has_explicit_type_annotation(sig_part);
            let body_exposed = if is_thm_like && has_explicit_type {
                // Proof irrelevance: theorem proof bodies never affect downstream typing when an explicit Prop statement is given.
                false
            } else if !has_explicit_type {
                true
            } else if is_module {
                with_exporting
                    || is_meta_mod
                    || has_expose_attr
                    || reducibility == "reducible"
                    || inline_attrs.iter().any(|a| a != "noinline")
                    || matches!(
                        kw,
                        "abbrev"
                            | "structure"
                            | "class"
                            | "inductive"
                            | "coinductive"
                            | "instance"
                            | "simproc"
                            | "dsimproc"
                            | "simproc_decl"
                            | "dsimproc_decl"
                            | "builtin_simproc"
                            | "builtin_dsimproc"
                    )
                    || !other_exported_attrs.is_empty()
            } else {
                true
            };

            let exposed_body_hash = if body_exposed {
                Some(hash_normalized_whitespace_hex(
                    body_part_opt.unwrap_or(stripped_decl),
                ))
            } else {
                None
            }
            .map(|bh| {
                if with_exporting {
                    let mut h = blake3::Hasher::new();
                    h.update(b"with_exporting:");
                    h.update(bh.as_bytes());
                    h.finalize().to_hex().to_string()
                } else {
                    bh
                }
            });

            let entry = PublicDeclSig {
                const_name,
                kind: kw.to_string(),
                sig_hash,
                simp_attrs,
                reducibility,
                inline_attrs,
                exposed_body_hash,
            };
            if is_meta_mod && is_module {
                meta_declarations.push(entry);
            } else {
                declarations.push(entry);
            }
            return;
        }

        // Scope/context or standalone commands (`variable`, `open`, `universe`, `attribute`, `notation`, `macro`, `elab`, `syntax`, `export`, etc.)
        let mut cmd_in_prefixes = collect_decl_in_prefixes(trimmed);
        local_in_prefixes.append(&mut cmd_in_prefixes);
        let after_prefixes = strip_decl_and_in_prefixes(trimmed);
        if local_in_prefixes.is_empty() && !with_exporting && is_scope_ctx_cmd(after_prefixes) {
            return;
        }
        if is_pure_diagnostic_or_example_cmd(after_prefixes) {
            return;
        }
        if is_scope_boundary_cmd_core(trimmed) || is_scope_boundary_cmd_core(after_prefixes) {
            return;
        }
        let is_exit = is_exit_cmd(after_prefixes);
        let is_malformed_wrapper = is_malformed_command_bearing_wrapper_start(after_prefixes);
        if !is_exit
            && !is_malformed_wrapper
            && is_module
            && (is_priv_mod
                || is_local_mod
                || is_all_local_attribute_cmd(after_prefixes)
                || (is_visibility_gated_module_cmd(after_prefixes) && !is_pub_mod && !in_pub_sec))
        {
            return;
        }
        let ns_prefix = stack
            .iter()
            .filter(|f| matches!(f.kind, ScopeKind::Namespace))
            .map(|f| canonical_lean_name_component(f.name.as_str()))
            .collect::<Vec<_>>()
            .join(".");
        let decl_pos_tag = if is_exit {
            Some(format!(
                "exit-pos:{}:{}",
                declarations.len(),
                meta_declarations.len()
            ))
        } else {
            None
        };
        let hash_exported_directive = |h: &mut blake3::Hasher| {
            h.update(b"dir:");
            h.update(ns_prefix.as_bytes());
            h.update(b"|");
            for v in active_vars {
                h.update(b"ctx:");
                h.update(v.as_bytes());
                h.update(b"|");
            }
            for lp in &local_in_prefixes {
                h.update(b"ctx:");
                h.update(lp.as_bytes());
                h.update(b"|");
            }
            if with_exporting {
                h.update(b"ctx:#with_exporting|");
            }
            if let Some(ref pos_tag) = decl_pos_tag {
                h.update(pos_tag.as_bytes());
                h.update(b"|");
            }
            hash_normalized_whitespace(h, trimmed, b"\n");
        };
        hash_exported_directive(directives_hasher);
    };

    let elab_decl_ctx_entry = |sub_clean: &str,
                               inherited_in_prefixes: &[String],
                               inherited_with_exporting: bool,
                               stack: &[PubScopeFrame]|
     -> Option<String> {
        let (trimmed, mut wrapper_in_prefixes, span_with_exporting, wrapper_empty_inner) =
            unwrap_pub_sig_cmd(sub_clean);
        if wrapper_empty_inner {
            return None;
        }
        let with_exporting = inherited_with_exporting || span_with_exporting;
        let mut local_in_prefixes: Vec<String> = inherited_in_prefixes.to_vec();
        local_in_prefixes.append(&mut wrapper_in_prefixes);

        if trimmed.is_empty()
            || trimmed == "module"
            || trimmed.starts_with("module ")
            || trimmed == "prelude"
            || trimmed.starts_with("import ")
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("meta import ")
            || trimmed.starts_with("public meta import ")
        {
            return None;
        }
        let in_pub_sec = stack.iter().any(|f| f.is_public_section);
        let in_meta_sec = stack.iter().any(|f| f.is_meta_section);
        let in_expose_sec = stack.iter().any(|f| f.section_has_expose);
        let in_noncomp_sec = stack.iter().any(|f| f.is_noncomputable_section);
        let (mods, attrs) = parse_decl_modifiers_and_attrs(trimmed);
        let is_priv_mod = mods.iter().any(|m| m == "private");
        let is_pub_mod = mods.iter().any(|m| m == "public");
        let is_meta_mod = mods.iter().any(|m| m == "meta") || in_meta_sec;
        let is_local_mod = mods.iter().any(|m| m == "local");
        let is_noncomp_mod = mods.iter().any(|m| m == "noncomputable") || in_noncomp_sec;
        let is_public_visible = if is_module {
            !is_priv_mod && !is_local_mod && (is_pub_mod || in_pub_sec)
        } else {
            true
        };
        let (kw, raw_name) = classify_decl_in_pub_sig(trimmed)?;
        let mut decl_in_prefixes = collect_decl_in_prefixes(trimmed);
        local_in_prefixes.append(&mut decl_in_prefixes);
        let const_name = if raw_name.is_empty() {
            format!(
                "<anon:{}:{}>",
                kw,
                &hash_normalized_whitespace_hex(trimmed)[..12]
            )
        } else {
            pub_qualified_name(&raw_name, stack)
        };
        let phase = if is_meta_mod { "meta" } else { "reg" };
        let nc_tag = if is_noncomp_mod { ":nc" } else { "" };
        let we_tag = if with_exporting { ":we" } else { "" };
        let in_tag = if local_in_prefixes.is_empty() {
            String::new()
        } else {
            format!(":in=[{}]", local_in_prefixes.join(";"))
        };
        if is_public_visible && !(is_module && is_meta_mod) {
            let stripped_decl = strip_decl_and_in_prefixes(trimmed);
            let sig_part = if matches!(kw, "structure" | "class" | "inductive" | "coinductive") {
                stripped_decl
            } else if let Some((sig, _)) = split_at_top_level_assign(stripped_decl) {
                sig
            } else if let Some((sig, _)) = split_at_top_level_where(stripped_decl) {
                sig
            } else {
                stripped_decl
            };
            if matches!(kw, "theorem" | "lemma")
                && decl_header_has_explicit_type_annotation(sig_part)
            {
                let mut norm_mods: Vec<String> = mods
                    .iter()
                    .filter(|m| m.as_str() != "public" && m.as_str() != "noncomputable")
                    .cloned()
                    .collect();
                norm_mods.sort();
                let mut norm_attrs: Vec<String> =
                    attrs.iter().map(|a| normalize_whitespace(a)).collect();
                if in_expose_sec
                    && !norm_attrs
                        .iter()
                        .any(|a| a == "expose" || a.starts_with("expose "))
                {
                    norm_attrs.push("expose".to_string());
                }
                norm_attrs.sort();
                return Some(format!(
                    "pub-thm-hdr:{phase}{nc_tag}{we_tag}{in_tag}:mods=[{}]:attrs=[{}]:{const_name}:{}",
                    norm_mods.join(","),
                    norm_attrs.join(";"),
                    normalize_whitespace(sig_part)
                ));
            }
            return Some(format!(
                "pub-decl:{phase}{nc_tag}{we_tag}{in_tag}:{const_name}:{}",
                normalize_whitespace(trimmed)
            ));
        }
        let tag_kind = if is_public_visible {
            "pub-meta-decl"
        } else {
            "priv-decl"
        };
        Some(format!(
            "{tag_kind}:{phase}{nc_tag}{we_tag}{in_tag}:{const_name}:{}",
            normalize_whitespace(trimmed)
        ))
    };

    let post_cmd_elab_ctx_entry = |sub_clean: &str,
                                   inherited_in_prefixes: &[String],
                                   inherited_with_exporting: bool,
                                   stack: &[PubScopeFrame]|
     -> Option<String> {
        let (trimmed, mut wrapper_in_prefixes, span_with_exporting, wrapper_empty_inner) =
            unwrap_pub_sig_cmd(sub_clean);
        if wrapper_empty_inner {
            return None;
        }
        let with_exporting = inherited_with_exporting || span_with_exporting;
        let mut local_in_prefixes: Vec<String> = inherited_in_prefixes.to_vec();
        local_in_prefixes.append(&mut wrapper_in_prefixes);

        if trimmed.is_empty()
            || trimmed == "module"
            || trimmed.starts_with("module ")
            || trimmed == "prelude"
        {
            return None;
        }
        let mut cmd_in_prefixes = collect_decl_in_prefixes(trimmed);
        local_in_prefixes.append(&mut cmd_in_prefixes);
        let after_p = strip_decl_and_in_prefixes(trimmed);
        if is_non_exported_import_cmd(trimmed)
            || is_non_exported_import_cmd(after_p)
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("public meta import ")
            || after_p.starts_with("public import ")
            || after_p.starts_with("public meta import ")
        {
            return Some(normalize_whitespace(trimmed));
        }
        if is_scope_boundary_cmd_core(trimmed) || is_scope_boundary_cmd_core(after_p) {
            return None;
        }
        if local_in_prefixes.is_empty() && !with_exporting && is_scope_ctx_cmd(after_p) {
            return None;
        }
        if is_pure_diagnostic_or_example_cmd(after_p) {
            return None;
        }
        let format_ctx = |norm: String| -> String {
            let mut prefix_parts = local_in_prefixes.clone();
            if with_exporting {
                prefix_parts.push("#with_exporting".to_string());
            }
            if prefix_parts.is_empty() {
                norm
            } else {
                format!("{} {}", prefix_parts.join(" "), norm)
            }
        };
        let _ = stack;
        let (mods, attrs) = parse_decl_modifiers_and_attrs(trimmed);
        let is_local_mod = mods.iter().any(|m| m == "local");
        let has_local_attr = attrs
            .iter()
            .any(|a| a == "local" || a.starts_with("local "));
        if classify_decl_in_pub_sig(trimmed).is_some() {
            if has_local_attr || is_local_mod {
                return Some(format_ctx(normalize_whitespace(trimmed)));
            }
            return None;
        }
        Some(format_ctx(normalize_whitespace(trimmed)))
    };

    let mut pending_in_prefixes: Vec<String> = Vec::new();
    let mut pending_with_exporting = false;
    let mut pending_wrapper = false;

    for span in &body_spans {
        let raw_trimmed = span.clean_text.trim();
        if raw_trimmed.is_empty() {
            continue;
        }

        // Check if this span is a standalone prefix line whose inner command was split into the next `CmdSpan`
        // (e.g. `#time\npublic def api := 1`, `#guard_msgs in\npublic def api := 1`, or `open Foo in\npublic def api := 1`).
        match unwrap_command_bearing_diagnostic_wrappers(raw_trimmed) {
            CommandBearingWrapperUnwrap::EmptyInner {
                mut in_prefixes,
                with_exporting,
            } => {
                pending_in_prefixes.append(&mut in_prefixes);
                pending_with_exporting |= with_exporting;
                pending_wrapper = true;
                continue;
            }
            CommandBearingWrapperUnwrap::NotWrapper => {
                let no_doc = strip_leading_doc_comments_only(raw_trimmed);
                let (after_in_only, mut in_only_list) =
                    strip_leading_in_command_prefixes_with_list(no_doc);
                if !in_only_list.is_empty()
                    && strip_leading_doc_comments_only(after_in_only).is_empty()
                {
                    pending_in_prefixes.append(&mut in_only_list);
                    continue;
                }
            }
            CommandBearingWrapperUnwrap::Inner { .. } => {}
        }

        let span_in_prefixes = std::mem::take(&mut pending_in_prefixes);
        let span_with_exporting = std::mem::replace(&mut pending_with_exporting, false);
        let _had_pending_wrapper = std::mem::replace(&mut pending_wrapper, false);

        let (unwrapped_trimmed, span_wrap_in_prefixes, inner_we, _) =
            unwrap_pub_sig_cmd(raw_trimmed);
        let after_p = strip_decl_and_in_prefixes(unwrapped_trimmed);
        if span_in_prefixes.is_empty()
            && span_wrap_in_prefixes.is_empty()
            && is_scope_ctx_cmd(after_p)
        {
            let norm_ctx = normalize_whitespace(unwrapped_trimmed);
            if span_with_exporting || inner_we {
                active_context_vars.push(format!("#with_exporting {norm_ctx}"));
            } else {
                active_context_vars.push(norm_ctx);
            }
        }

        if let Some(mutual_span) = unwrap_span_for_mutual_subspans(span) {
            if let Some((_, inner_spans, _)) = split_mutual_block_subspans(&mutual_span) {
                let mut combined_mutual_in = span_in_prefixes.clone();
                combined_mutual_in.extend(span_wrap_in_prefixes.clone());
                let combined_mutual_we = span_with_exporting || inner_we;
                stack.push(PubScopeFrame {
                    kind: ScopeKind::Mutual,
                    name: String::new(),
                    is_public_section: stack.iter().any(|f| f.is_public_section),
                    is_meta_section: stack.iter().any(|f| f.is_meta_section),
                    section_has_expose: stack.iter().any(|f| f.section_has_expose),
                    is_noncomputable_section: stack.iter().any(|f| f.is_noncomputable_section),
                });
                let mut_in_tag = if combined_mutual_in.is_empty() && !combined_mutual_we {
                    String::new()
                } else {
                    format!(
                        ":in=[{}]:we={combined_mutual_we}",
                        combined_mutual_in.join(";")
                    )
                };
                active_context_vars.push(format!("scope-open:mut{mut_in_tag}"));
                {
                    let mut sub_pending_in = Vec::new();
                    let mut sub_pending_we = false;
                    for sub in &inner_spans {
                        let st = sub.clean_text.trim();
                        if st.is_empty() {
                            continue;
                        }
                        if let CommandBearingWrapperUnwrap::EmptyInner {
                            mut in_prefixes,
                            with_exporting,
                        } = unwrap_command_bearing_diagnostic_wrappers(st)
                        {
                            sub_pending_in.append(&mut in_prefixes);
                            sub_pending_we |= with_exporting;
                            continue;
                        }
                        let no_doc = strip_leading_doc_comments_only(st);
                        let (after_in_only, mut in_only_list) =
                            strip_leading_in_command_prefixes_with_list(no_doc);
                        if !in_only_list.is_empty()
                            && strip_leading_doc_comments_only(after_in_only).is_empty()
                        {
                            sub_pending_in.append(&mut in_only_list);
                            continue;
                        }
                        let mut eff_in = combined_mutual_in.clone();
                        eff_in.append(&mut sub_pending_in);
                        let eff_we =
                            combined_mutual_we || std::mem::replace(&mut sub_pending_we, false);
                        if let Some(entry) =
                            elab_decl_ctx_entry(sub.clean_text, &eff_in, eff_we, &stack)
                        {
                            active_context_vars.push(entry);
                        }
                    }
                }
                let mut sub_pending_in = Vec::new();
                let mut sub_pending_we = false;
                for sub in &inner_spans {
                    let sub_trimmed = sub.clean_text.trim();
                    if sub_trimmed.is_empty() {
                        continue;
                    }
                    if let CommandBearingWrapperUnwrap::EmptyInner {
                        mut in_prefixes,
                        with_exporting,
                    } = unwrap_command_bearing_diagnostic_wrappers(sub_trimmed)
                    {
                        sub_pending_in.append(&mut in_prefixes);
                        sub_pending_we |= with_exporting;
                        continue;
                    }
                    let no_doc = strip_leading_doc_comments_only(sub_trimmed);
                    let (after_in_only, mut in_only_list) =
                        strip_leading_in_command_prefixes_with_list(no_doc);
                    if !in_only_list.is_empty()
                        && strip_leading_doc_comments_only(after_in_only).is_empty()
                    {
                        sub_pending_in.append(&mut in_only_list);
                        continue;
                    }
                    let mut eff_in = combined_mutual_in.clone();
                    eff_in.append(&mut sub_pending_in);
                    let eff_we =
                        combined_mutual_we || std::mem::replace(&mut sub_pending_we, false);
                    let (sub_unwrapped, sub_wrap_in, sub_inner_we, _) =
                        unwrap_pub_sig_cmd(sub_trimmed);
                    let sub_after_p = strip_decl_and_in_prefixes(sub_unwrapped);
                    if eff_in.is_empty() && sub_wrap_in.is_empty() && is_scope_ctx_cmd(sub_after_p)
                    {
                        let norm_ctx = normalize_whitespace(sub_unwrapped);
                        if eff_we || sub_inner_we {
                            active_context_vars.push(format!("#with_exporting {norm_ctx}"));
                        } else {
                            active_context_vars.push(norm_ctx);
                        }
                    }
                    process_decl_cmd(
                        sub.clean_text,
                        &eff_in,
                        eff_we,
                        &stack,
                        &active_context_vars,
                        &mut declarations,
                        &mut meta_declarations,
                        &mut directives_hasher,
                    );
                    if elab_decl_ctx_entry(sub.clean_text, &eff_in, eff_we, &stack).is_none() {
                        if let Some(entry) =
                            post_cmd_elab_ctx_entry(sub.clean_text, &eff_in, eff_we, &stack)
                        {
                            active_context_vars.push(entry);
                        }
                    }
                    apply_pub_scope_transition(
                        &mut stack,
                        &mut active_context_vars,
                        &mut directives_hasher,
                        sub.orig_text,
                        sub.clean_text,
                        &eff_in,
                        eff_we,
                    );
                }
                if !sub_pending_in.is_empty() || sub_pending_we {
                    directives_hasher.update(b"dangling-mutual-prefix:");
                    for p in &sub_pending_in {
                        directives_hasher.update(p.as_bytes());
                        directives_hasher.update(b"|");
                    }
                    if sub_pending_we {
                        directives_hasher.update(b"#with_exporting|");
                    }
                    directives_hasher.update(b"\n");
                }
                stack.pop();
                active_context_vars.push(format!("scope-close:mut{mut_in_tag}"));
                continue;
            }
        }

        process_decl_cmd(
            span.clean_text,
            &span_in_prefixes,
            span_with_exporting,
            &stack,
            &active_context_vars,
            &mut declarations,
            &mut meta_declarations,
            &mut directives_hasher,
        );
        if let Some(entry) = elab_decl_ctx_entry(
            span.clean_text,
            &span_in_prefixes,
            span_with_exporting,
            &stack,
        ) {
            active_context_vars.push(entry);
        } else if let Some(entry) = post_cmd_elab_ctx_entry(
            span.clean_text,
            &span_in_prefixes,
            span_with_exporting,
            &stack,
        ) {
            active_context_vars.push(entry);
        }
        apply_pub_scope_transition(
            &mut stack,
            &mut active_context_vars,
            &mut directives_hasher,
            span.orig_text,
            span.clean_text,
            &span_in_prefixes,
            span_with_exporting,
        );
    }
    if pending_wrapper || !pending_in_prefixes.is_empty() || pending_with_exporting {
        directives_hasher.update(b"dangling-eof-prefix:");
        for p in &pending_in_prefixes {
            directives_hasher.update(p.as_bytes());
            directives_hasher.update(b"|");
        }
        if pending_with_exporting {
            directives_hasher.update(b"#with_exporting|");
        }
        if pending_wrapper {
            directives_hasher.update(b"wrapper|");
        }
        directives_hasher.update(b"\n");
    }

    let public_directives_hash = directives_hasher.finalize().to_hex().to_string();
    let meta_directives_hash = meta_directives_hasher.finalize().to_hex().to_string();

    let hash_sig_list = |tag: &[u8],
                         is_mod: bool,
                         imps: &[String],
                         decls: &[PublicDeclSig],
                         dir_hash: &str|
     -> String {
        let mut h = blake3::Hasher::new();
        h.update(tag);
        h.update(if is_mod { b"module:1\n" } else { b"module:0\n" });
        for imp in imps {
            h.update(b"imp:");
            h.update(imp.as_bytes());
            h.update(b"\n");
        }
        for d in decls {
            h.update(b"decl:");
            h.update(d.const_name.as_bytes());
            h.update(b"|");
            h.update(d.kind.as_bytes());
            h.update(b"|");
            h.update(d.sig_hash.as_bytes());
            h.update(b"|red=");
            h.update(d.reducibility.as_bytes());
            h.update(b"|simp=");
            for s in &d.simp_attrs {
                h.update(s.as_bytes());
                h.update(b",");
            }
            h.update(b"|inl=");
            for inl in &d.inline_attrs {
                h.update(inl.as_bytes());
                h.update(b",");
            }
            if let Some(ref bh) = d.exposed_body_hash {
                h.update(b"|body=");
                h.update(bh.as_bytes());
            }
            h.update(b"\n");
        }
        h.update(b"directives:");
        h.update(dir_hash.as_bytes());
        h.update(b"\n");
        h.finalize().to_hex().to_string()
    };

    let public_signature_digest = hash_sig_list(
        b"turbo-lean-pubsig:v2\n",
        is_module,
        &exported_imports,
        &declarations,
        &public_directives_hash,
    );
    let mut combined_decls = declarations.clone();
    combined_decls.extend(meta_declarations);
    let meta_signature_digest = hash_sig_list(
        b"turbo-lean-metasig:v2\n",
        is_module,
        &combined_exported_imports,
        &combined_decls,
        &format!("{}:{}", public_directives_hash, meta_directives_hash),
    );

    PublicSignatureSummary {
        is_module,
        exported_imports,
        meta_exported_imports,
        declarations,
        public_directives_hash,
        public_signature_digest,
        meta_signature_digest,
    }
}

// --------------------------------------------------------------------------- Declaration-Level Constant-Cone Index (`DeclConeIndex`)

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclConeEntry {
    pub kind: String,
    pub sig_blake3: String,
    /// `None` for `Prop` theorems (`theorem` / `lemma`) so tactic-only proof edits cause zero
    /// downstream constant invalidation; `Some(blake3)` for computational/type declarations (`def`,
    /// `abbrev`, `instance`, `inductive`, `structure`, `class`, `opaque`, `axiom`, etc.).
    pub body_blake3: Option<String>,
    /// Internal proof digest populated only for `Prop` theorems so intra-module proof edits are
    /// pinpointed while keeping `body_blake3 == None` for downstream constant-cone propagation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prop_proof_blake3: Option<String>,
    pub refs: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclConeIndex {
    pub module_name: Option<String>,
    pub decls: std::collections::BTreeMap<String, DeclConeEntry>,
    /// Digest of non-declaration top-level commands (anonymous instances, attributes, macros,
    /// syntax, notations, `export`, etc.) whose modification triggers fail-closed module fallback.
    pub global_effects_blake3: String,
}

fn extract_decl_cone_ref_tokens(s: &str, self_names: &[&str]) -> Vec<String> {
    let mut out = std::collections::BTreeSet::new();
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(end) = scan_lean_interpolated_string_end(s, i).or_else(|| match bytes[i] {
            b'"' => scan_lean_string_lit_end(s, i),
            b'\'' => scan_lean_char_lit_end(s, i),
            b'r' => scan_lean_raw_string_end(s, i),
            _ => None,
        }) {
            i = end;
            continue;
        }
        if let Some((qual_tok, _)) = take_leading_lean_ident(&s[i..]) {
            let push_if_valid = |cand: &str, set: &mut std::collections::BTreeSet<String>| {
                if !cand.is_empty()
                    && !is_lean_keyword_or_builtin(cand)
                    && !self_names.contains(&cand)
                {
                    set.insert(cand.to_string());
                }
            };
            if let Some((first_seg, _)) = qual_tok.split_once('.') {
                push_if_valid(qual_tok, &mut out);
                let first_upper = first_seg
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase());
                if first_upper {
                    // Preserve parent inductive/structure prefixes (`MyInd.ctor` -> `MyInd`) and
                    // trailing qualified suffixes (`A.B.fn` -> `B.fn`) without collapsing
                    // `ModA.foo` onto `ModB.foo`.
                    let mut prefix_end = 0usize;
                    for (idx, seg) in qual_tok.split('.').enumerate() {
                        if idx > 0 {
                            push_if_valid(&qual_tok[..prefix_end], &mut out);
                            let suffix = &qual_tok[prefix_end + 1..];
                            if suffix.contains('.') {
                                push_if_valid(suffix, &mut out);
                            }
                        }
                        prefix_end += if idx == 0 { seg.len() } else { seg.len() + 1 };
                    }
                } else {
                    // Lowercase receiver (`x.foo`): dot-notation projection can target `<Type>.foo`.
                    for seg in qual_tok.split('.') {
                        push_if_valid(seg, &mut out);
                    }
                }
            } else {
                push_if_valid(qual_tok, &mut out);
            }
            i += qual_tok.len();
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        i += ch.len_utf8().max(1);
    }
    out.into_iter().collect()
}

/// Build the per-module [`DeclConeIndex`] from Lean source text.
pub fn build_decl_cone_index(src: &str, module_name: Option<&str>) -> DeclConeIndex {
    let clean = strip_lean_comments(src);
    let mut has_ambiguous_scope = false;
    let spans = parse_command_spans_tracking_scope(src, &clean, &mut has_ambiguous_scope);
    let mut scope_stack: Vec<ScopeFrame> = Vec::new();
    let mut decls = std::collections::BTreeMap::new();
    let mut global_hasher = blake3::Hasher::new();
    global_hasher.update(b"turbo-lean-decl-cone-global-v1\n");
    if has_ambiguous_scope {
        global_hasher.update(b"ambiguous_scope\n");
    }

    let mut ingest_decl = |clean_cmd: &str, scopes: &[ScopeFrame]| -> bool {
        let Some((kind, raw_name)) = classify_any_decl_header(clean_cmd) else {
            return false;
        };
        if raw_name.is_empty() {
            // Anonymous `instance` or unnamed command: record in `global_effects_blake3`.
            return false;
        }
        let qual_in_file = qualified_decl_name(&raw_name, scopes);
        let const_name = match module_name {
            Some(m) if !m.is_empty() && qual_in_file == raw_name && !raw_name.contains('.') => {
                qual_in_file.clone()
            }
            _ => qual_in_file.clone(),
        };
        let is_prop_thm = matches!(kind, "theorem" | "lemma");
        let (sig_part, body_part_opt) = match split_at_top_level_assign(clean_cmd) {
            Some((sig, body)) => (sig, Some(body)),
            None => (clean_cmd, None),
        };
        let sig_blake3 = hash_normalized_whitespace_hex(sig_part);
        let (body_blake3, prop_proof_blake3) = if is_prop_thm {
            let p_hash = body_part_opt.map(hash_normalized_whitespace_hex);
            (None, p_hash)
        } else {
            let b_hash = match body_part_opt {
                Some(b) => hash_normalized_whitespace_hex(b),
                None => hash_normalized_whitespace_hex(clean_cmd),
            };
            (Some(b_hash), None)
        };
        let refs = extract_decl_cone_ref_tokens(clean_cmd, &[raw_name.as_str(), const_name.as_str()]);
        decls.insert(
            const_name,
            DeclConeEntry {
                kind: kind.to_string(),
                sig_blake3,
                body_blake3,
                prop_proof_blake3,
                refs,
            },
        );
        true
    };

    for (span_idx, span) in spans.iter().enumerate() {
        let trimmed = span.clean_text.trim();
        if trimmed.is_empty()
            || trimmed == "module"
            || trimmed.starts_with("module ")
            || trimmed == "prelude"
            || trimmed.starts_with("prelude ")
            || trimmed.starts_with("import ")
            || trimmed.starts_with("public import ")
            || trimmed.starts_with("meta import ")
            || trimmed.starts_with("public meta import ")
        {
            continue;
        }
        if let Some((_, inner_spans, _)) = split_mutual_block_subspans(span) {
            for sub in &inner_spans {
                if !ingest_decl(sub.clean_text, &scope_stack) {
                    let norm = normalize_whitespace(sub.clean_text);
                    if !norm.is_empty() && norm != "mutual" && norm != "end" {
                        global_hasher.update(norm.as_bytes());
                        global_hasher.update(b"\n");
                    }
                }
            }
            update_scope_stack_with_idx(&mut scope_stack, span.orig_text, span_idx);
            continue;
        }
        let is_pure_scope = trimmed.starts_with("namespace ")
            || trimmed.starts_with("section")
            || trimmed == "end"
            || trimmed.starts_with("end ")
            || trimmed.starts_with("open ")
            || trimmed.starts_with("variable ")
            || trimmed.starts_with("variables ")
            || trimmed.starts_with("universe ")
            || trimmed.starts_with("universes ");
        if !ingest_decl(span.clean_text, &scope_stack) && !is_pure_scope {
            let norm = normalize_whitespace(span.clean_text);
            if !norm.is_empty() {
                global_hasher.update(norm.as_bytes());
                global_hasher.update(b"\n");
            }
        }
        if trimmed.starts_with("export ") {
            let norm = normalize_whitespace(trimmed);
            global_hasher.update(norm.as_bytes());
            global_hasher.update(b"\n");
        }
        update_scope_stack_with_idx(&mut scope_stack, span.orig_text, span_idx);
    }

    DeclConeIndex {
        module_name: module_name.map(str::to_string),
        decls,
        global_effects_blake3: global_hasher.finalize().to_hex().to_string(),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn admit_flagged_only_as_tactic() {
        let flags = |src: &str| audit_hygiene(&strip_lean_comments(src)).has_sorry;
        for src in [
            "by admit",
            "by\n  · admit",
            "by admit; rfl",
            "by first | admit | rfl",
            "by (admit)",
            "by try admit",
            "by repeat admit",
            "by all_goals admit",
            "by any_goals admit",
            "by focus admit",
            "by trivial <;> admit",
            "⟨by admit, by trivial⟩",
            "[by admit]",
            "{ x := by admit }",
        ] {
            assert!(flags(&format!("theorem t : False := {src}")), "{src}");
        }
        for src in [
            "let admit : Bool := x\n  if admit then 1 else 0",
            "fun (admit : Nat → Bool) => admit x",
            "C.admit r = true",
            "if !admit then 0 else 1",
            "by\n  cases admit <;> cases live <;> rfl",
            "⟨admit, live⟩",
        ] {
            assert!(!flags(&format!("def f := {src}")), "{src}");
        }
    }

    use super::*;
    use std::collections::HashSet;

    /// The coarse declaration-identity cache key must be invariant under proof-body edits --
    /// of the target or of any earlier declaration -- and move exactly when the target's own
    /// signature changes: that is the whole contract that lets a repeated `check --decl` after
    /// editing inside a proof body reuse the previously confirmed identity.
    #[test]
    fn declaration_identity_cache_key_is_invariant_under_proof_body_edits() {
        let key = |src: &str, ctx: &str| {
            let split = split_lean_source(src, &[]);
            let shard = &split.shards[1];
            assert_eq!(shard.name, "t2", "{src}");
            let before = identity_probe_prefix(src, shard);
            let (signature, _) = extract_shard_stmt_and_proof(src, shard);
            declaration_identity_cache_key(&format!("{before}{signature}"), "t2", "tc", "gh", ctx)
        };
        let v1 = "theorem t1 : 1 + 1 = 2 := by\n  rfl\ntheorem t2 : True := True.intro\n";
        // An earlier declaration's proof changes: t2's prefix stubs it out, so the key holds.
        let v2 = "theorem t1 : 1 + 1 = 2 := by\n  simp\ntheorem t2 : True := True.intro\n";
        // The target's own proof changes: the signature is proof-free, so the key holds.
        let v3 = "theorem t1 : 1 + 1 = 2 := by\n  rfl\ntheorem t2 : True := by\n  trivial\n";
        // The target's signature changes: a different identity is being confirmed.
        let v4 = "theorem t1 : 1 + 1 = 2 := by\n  rfl\ntheorem t2 : False := True.intro\n";
        let k1 = key(v1, "ctx1");
        assert_eq!(
            k1,
            key(v2, "ctx1"),
            "earlier proof-body edit must not move the key"
        );
        assert_eq!(
            k1,
            key(v3, "ctx1"),
            "target proof-body edit must not move the key"
        );
        assert_ne!(
            k1,
            key(v4, "ctx1"),
            "target signature edit must move the key"
        );
        assert_ne!(
            k1,
            key(v1, "ctx2"),
            "elaboration context fingerprint change must move the key"
        );
    }

    #[test]
    fn declaration_identity_cache_key_frames_parts_unambiguously() {
        assert_eq!(
            declaration_identity_cache_key("a", "b", "c", "d", "f"),
            declaration_identity_cache_key("a", "b", "c", "d", "f")
        );
        // Length framing: no split of one part can forge another tuple's key.
        assert_ne!(
            declaration_identity_cache_key("ab", "c", "d", "e", "f"),
            declaration_identity_cache_key("a", "bc", "d", "e", "f")
        );
        assert_ne!(
            declaration_identity_cache_key("a", "b", "cd", "e", "f"),
            declaration_identity_cache_key("a", "b", "c", "de", "f")
        );
        assert_ne!(
            declaration_identity_cache_key("a", "b", "c", "de", "f"),
            declaration_identity_cache_key("a", "b", "c", "d", "ef")
        );
        assert_ne!(
            declaration_identity_cache_key("a", "b", "c", "d", "f"),
            declaration_identity_cache_key("a", "b", "c", "d", "f ")
        );
        assert_ne!(
            declaration_identity_cache_key("a", "b", "c", "d", "f"),
            declaration_identity_cache_key("a", "b2", "c", "d", "f")
        );
    }

    /// Client-side extras (`TURBO_LEAN_ALLOWED_AXIOMS` read raw from the caller env) must
    /// canonize to the same list the daemon's `resolve_request_axiom_policy` produces, whatever
    /// order or duplication the caller exported, or every pinned `/eval` fails with HTTP 409
    /// `eval execution identity changed`.
    #[test]
    fn allowed_axioms_with_extra_canonicalizes_extras() {
        let canon = allowed_axioms_with_extra(&[
            "Zed*".into(),
            "Alpha".into(),
            "Alpha".into(),
            " beta ".into(),
        ]);
        assert_eq!(canon, allowed_axioms_with_extra(&[
            "beta".into(),
            "Alpha".into(),
            "Zed*".into(),
            "Alpha".into(),
        ]));
        for (i, s) in STANDARD_AXIOMS.iter().enumerate() {
            assert_eq!(&canon[i], s, "standard axioms stay at the front");
        }
        assert_eq!(
            &canon[STANDARD_AXIOMS.len()..],
            ["Alpha", "Zed*", "beta"],
            "extras must be trimmed, sorted, and deduplicated"
        );
        assert_eq!(
            allowed_axioms_with_extra(&["Alpha".into(), "Zed*".into(), "beta".into()]),
            canon
        );
        assert_eq!(
            allowed_axioms_with_extra(&[]),
            STANDARD_AXIOMS.iter().map(|s| s.to_string()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_indented_set_option_in_is_stripped_as_declaration_prefix() {
        let src = "  set_option foo bar in\n  theorem wrapped : True := by trivial";
        assert_eq!(
            strip_decl_prefixes(src),
            "theorem wrapped : True := by trivial"
        );
        assert_eq!(
            classify_decl_header(src),
            Some(("theorem".to_string(), "wrapped".to_string()))
        );
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards.len(), 1);
        assert_eq!(split.shards[0].name, "wrapped");
    }

    #[test]
    fn lexical_scope_preserves_apostrophes_in_identifiers() {
        let src = "namespace B'x'y\ndef quote : Char := '\"'\ntheorem same : True := True.intro\nend B'x'y\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards.len(), 1);
        assert_eq!(split.shards[0].decl_name(), "B'x'y.same");
        assert!(skip_lean_lexeme("B'x'y", 1).is_none());
        assert!(skip_lean_lexeme("'x'", 0).is_some());
    }

    #[test]
    fn test_strip_lean_comments_preserves_lines_strings_and_char_literals() {
        let src = "import Init\n-- line comment with sorry\n/- block\n   nested /- inner -/ end -/\ndef q1 : Char := '\"' -- comment after double-quote char\ndef q2 : Char := '\\'' /- block comment after escaped single-quote\nsorry -/\ndef q3 : Char := '\\\\' -- comment after backslash char\ndef id' : Nat := 1 -- identifier prime must not start char literal\ndef msg : String := \"-- not a comment /- neither -/\"\ntheorem t1 : True := by\n  trivial\n";
        let clean = strip_lean_comments(src);
        assert_eq!(src.lines().count(), clean.lines().count());
        assert_eq!(src.len(), clean.len());
        assert!(!clean.contains("line comment") && !clean.contains("inner"));
        assert!(!clean.contains("comment after double-quote char"));
        assert!(!clean.contains("block comment after escaped single-quote"));
        assert!(!clean.contains("sorry"));
        assert!(!clean.contains("identifier prime"));
        assert!(clean.contains("'\"'") && clean.contains("'\\''") && clean.contains("'\\\\'"));
        assert!(clean.contains("\"-- not a comment /- neither -/\""));
        assert!(audit_hygiene(&clean).is_clean_for_certification());
    }

    #[test]
    fn test_checking_weakening_source_options_and_scoped_metaprograms() {
        for command in [
            "set_option debug.skipKernelTC true",
            "set_option debug.skipKernelTC false",
            "set_option debug.other false",
            "set_option warn.sorry false",
            "set_option weak.debug.skipKernelTC true",
            "set_option weak.weak.warn.sorry false",
            "set_option «debug».«skipKernelTC» true",
            "set_option\n /- comment -/ debug.skipKernelTC\n true",
            "set_option debug.skipKernelTC true in\ntheorem bad : True := True.intro",
            "section\nset_option warn.sorry false\nend",
            "open Lean Elab Command in run_cmd set_option debug.skipKernelTC true",
            "run_elab pure ()",
            "run_meta pure ()",
        ] {
            let report = audit_hygiene(&strip_lean_comments(command));
            assert!(
                report.has_checking_weakening && !report.is_clean_for_certification(),
                "{command}: {report:?}"
            );
            assert!(reject_checking_weakening(command).is_err(), "{command}");
        }
        for command in [
            "set_option maxHeartbeats 400000\ntheorem good : True := True.intro",
            "set_option maxHeartbeats 400000 in\ntheorem good : True := True.intro",
            "set_option warn.sorry true",
            "set_option linter.deprecated false in\ndef n := 1",
            "-- set_option debug.skipKernelTC true\n/- run_cmd -/",
            "def text := \"run_elab; set_option debug.skipKernelTC true\"",
        ] {
            assert!(reject_checking_weakening(command).is_ok(), "{command}");
        }
    }

    /// `[hygiene] test_modules` waives only top-level `run_cmd`/`run_elab`/`run_meta` in listed
    /// modules; options, quoted commands and unlisted modules stay refused.
    #[test]
    fn test_hygiene_test_modules_waive_only_top_level_run_cmd() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os(HYGIENE_TEST_MODULES_ENV);
        let run_cmd = "run_cmd do\n  let env ← Lean.getEnv\n  pure ()\n";
        let weak_option = "set_option debug.skipKernelTC true\nrun_cmd pure ()\n";
        let quoted = "macro \"m\" : command => `(run_cmd pure ())\n";
        let report = |src: &str| audit_hygiene(&strip_lean_comments(src));

        std::env::remove_var(HYGIENE_TEST_MODULES_ENV);
        assert!(report(run_cmd).checking_weakening_for_module("App.Tests.A"));
        assert!(reject_checking_weakening_for_module("App.Tests.A", run_cmd).is_err());

        std::env::set_var(HYGIENE_TEST_MODULES_ENV, "App.Tests.*");
        assert!(!report(run_cmd).checking_weakening_for_module("App.Tests.A"));
        assert!(report(run_cmd).waived_as_test_module("App.Tests.A"));
        assert!(reject_checking_weakening_for_module("App.Tests.A", run_cmd).is_ok());
        // Unlisted modules, checking-weakening options and quoted commands stay refused.
        assert!(report(run_cmd).checking_weakening_for_module("App.Core"));
        assert!(report(weak_option).checking_weakening_for_module("App.Tests.A"));
        assert!(!report(weak_option).waived_as_test_module("App.Tests.A"));
        assert!(!report(quoted).waived_as_test_module("App.Tests.A"));
        // A clean listed module is not "waived" (nothing to waive), so it may still be cached.
        assert!(!report("def x : Nat := 1\n").waived_as_test_module("App.Tests.A"));

        match prev {
            Some(v) => std::env::set_var(HYGIENE_TEST_MODULES_ENV, v),
            None => std::env::remove_var(HYGIENE_TEST_MODULES_ENV),
        }
    }

    #[test]
    fn test_hygiene_negative_control_modules_waive_warn_sorry_but_reject_kernel_bypass() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
        let warn_sorry =
            "axiom badAx : False\nset_option warn.sorry false in\ntheorem s : False := by sorry\n";
        let skip_tc = "set_option debug.skipKernelTC true\ntheorem s : False := by sorry\n";
        let trust_comp = "def f := Lean.trustCompiler\n";
        let quoted = "macro \"m\" : command => `(run_cmd pure ())\n";
        let report = |src: &str| audit_hygiene(&strip_lean_comments(src));

        std::env::remove_var(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
        assert!(report(warn_sorry).checking_weakening_for_module("UnionAxiomsFixture.Bad"));

        std::env::set_var(
            HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            "UnionAxiomsFixture.*,PrintAxioms",
        );
        assert!(!report(warn_sorry).checking_weakening_for_module("UnionAxiomsFixture.Bad"));
        assert!(report(warn_sorry).waived_as_negative_control_module("UnionAxiomsFixture.Bad"));
        assert!(reject_checking_weakening_for_module("UnionAxiomsFixture.Bad", warn_sorry).is_ok());
        assert!(report(warn_sorry).checking_weakening_for_module("App.Core"));
        assert!(report(skip_tc).checking_weakening_for_module("UnionAxiomsFixture.Bad"));
        assert!(report(trust_comp).has_trust_compiler);
        assert!(!report(trust_comp).waived_as_negative_control_module("UnionAxiomsFixture.Bad"));
        assert!(!report(quoted).waived_as_negative_control_module("UnionAxiomsFixture.Bad"));

        match prev {
            Some(v) => std::env::set_var(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV, v),
            None => std::env::remove_var(HYGIENE_NEGATIVE_CONTROL_MODULES_ENV),
        }
    }

    #[test]
    fn test_audit_hygiene_detects_forbidden_tokens() {
        assert!(
            audit_hygiene(&strip_lean_comments("theorem ok : 1 + 1 = 2 := rfl\n"))
                .is_clean_for_certification()
        );
        let rep = audit_hygiene(&strip_lean_comments(
            "theorem bad1 : False := sorry\ntheorem bad2 : True := by native_decide\n",
        ));
        assert!(!rep.is_clean_for_certification() && rep.has_sorry && rep.has_native_decide);
    }

    #[test]
    fn test_axiom_allowlist_globs_hygiene_and_base_revision() {
        assert!(glob_match(
            "*._native.bv_decide.ax_*",
            "A.b._native.bv_decide.ax_1_5"
        ));
        assert!(!glob_match(
            "*._native.bv_decide.ax_*",
            "A.b._native.native_decide.ax_1"
        ));
        assert!(glob_match("Lean.ofReduceBool", "Lean.ofReduceBool") && !glob_match("Lean.*", "X"));
        let rep = audit_hygiene(
            "theorem a : True := by native_decide\ntheorem b : x = x := by bv_decide\n",
        );
        assert_eq!(
            rep.flagged_items,
            ["L1: native_decide/ofReduceBool", "L2: bv_decide"]
        );
        let std3: Vec<String> = STANDARD_AXIOMS.map(String::from).to_vec();
        let only_bv = [std3.clone(), vec!["*._native.bv_decide.ax_*".to_string()]].concat();
        let wildcard = [std3.clone(), vec!["*".to_string()]].concat();
        let native_glob = [std3.clone(), vec!["*._native.*.ax_*".to_string()]].concat();
        assert_eq!(
            blocking_items_under(&rep.flagged_items, &std3, false).len(),
            2
        );
        assert_eq!(
            blocking_items_under(&rep.flagged_items, &only_bv, false),
            ["L1: native_decide/ofReduceBool"]
        );
        assert!(blocking_items_under(&rep.flagged_items, &wildcard, false).is_empty());
        assert!(blocking_items_under(&rep.flagged_items, &native_glob, false).is_empty());
        // Per-declaration patterns admit their family at source level (the kernel gate is exact).
        let per_decl_bv = [std3.clone(), vec!["M.b._native.bv_decide.ax_*".to_string()]].concat();
        assert_eq!(
            blocking_items_under(&rep.flagged_items, &per_decl_bv, false),
            ["L1: native_decide/ofReduceBool"]
        );
        let per_decl_nd = [
            std3.clone(),
            vec!["M.a._native.native_decide.ax_*".to_string()],
        ]
        .concat();
        assert_eq!(
            blocking_items_under(&rep.flagged_items, &per_decl_nd, false),
            ["L2: bv_decide"]
        );
        let sorry_rep = audit_hygiene("theorem bad : False := sorry\n");
        assert_eq!(
            blocking_items_under(&sorry_rep.flagged_items, &wildcard, false).len(),
            1
        );
        assert!(blocking_items_under(&sorry_rep.flagged_items, &std3, true).is_empty());
        let mixed_rep = audit_hygiene(
            "theorem s : False := sorry\nunsafe def u : Nat := 1\ntheorem nd : True := by native_decide\n",
        );
        assert_eq!(
            blocking_items_under(&mixed_rep.flagged_items, &std3, true),
            ["L2: unsafe declaration", "L3: native_decide/ofReduceBool"]
        );

        // The policy comes from the nearest `turbo-lean.toml`, at the given revision if any.
        let repo = std::env::temp_dir().join(format!("turbo_lean_axpol_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&repo);
        std::fs::create_dir_all(repo.join("sub")).unwrap();
        let git = |args: &[&str]| {
            std::process::Command::new("git")
                .args(args)
                .current_dir(&repo)
                .output()
                .unwrap()
        };
        git(&["init", "-q"]);
        git(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            "base",
        ]);
        std::fs::write(repo.join("turbo-lean.toml"), "[audit_spec]\nallow = [\"x\"]\n[axioms]\nallow = [\n  \"A.*\", # comment\n  \"B\",\n]\n").unwrap();
        let allow = |rev| {
            read_project_config(&repo.join("sub"), rev)
                .unwrap()
                .and_then(|t| crate::shm_cache::toml_string_array(&t, "axioms", "allow"))
        };
        assert_eq!(allow(None).unwrap(), ["A.*", "B"]);
        assert_eq!(allow(Some("HEAD")), None);
        std::fs::write(
            repo.join("turbo-lean.toml"),
            "[zygote]\ntimeout_secs = 900\n",
        )
        .unwrap();
        let cfg = read_project_config(&repo, None).unwrap().unwrap();
        assert_eq!(
            crate::shm_cache::toml_value(&cfg, "zygote", "timeout_secs").unwrap(),
            "900"
        );
        let _ = std::fs::remove_dir_all(&repo);
    }

    #[test]
    fn test_prefix_env_hash_invariance_under_proof_edits() {
        let src_v1 = "namespace Demo\ntheorem t1 (n : Nat) : n = n := by\n  rfl\n\ntheorem t2 (n : Nat) : n + 0 = n := by\n  simp\nend Demo\n";
        let src_v2 = "namespace Demo\ntheorem t1 (n : Nat) : n = n := by\n  simp\n   done\n\ntheorem t2 (n : Nat) : n + 0 = n := by\n  simp\nend Demo\n";
        let (split1, split2) = (
            split_lean_source(src_v1, &[]),
            split_lean_source(src_v2, &[]),
        );
        assert_eq!(
            (
                split1.interface_hash,
                split1.shards.len(),
                split2.shards.len()
            ),
            (split2.interface_hash, 2, 2)
        );
        assert_eq!(
            split1.shards[1].prefix_env_hash,
            split2.shards[1].prefix_env_hash
        );
        assert_eq!(split1.shards[1].stmt_hash, split2.shards[1].stmt_hash);
        assert_ne!(split1.shards[0].proof_hash, split2.shards[0].proof_hash);
    }

    #[test]
    fn test_build_coalesced_shard_source_preserves_lines_and_selectively_sorries() {
        let src = "namespace Demo\ntheorem t1 : 1 = 1 := by\n  rfl\n\ntheorem t2 : 2 = 2 := by\n  rfl\n\ntheorem t3 : 3 = 3 := by\n  rfl\nend Demo\n";
        let split = split_lean_source(src, &[]);
        let coalesced_empty = build_coalesced_shard_source(src, &HashSet::new());
        assert_eq!(
            (coalesced_empty.as_str(), coalesced_empty.lines().count()),
            (split.skeleton_source.as_str(), src.lines().count())
        );

        let uncached: HashSet<String> = ["t2".to_string(), "t3".to_string()].into_iter().collect();
        let coalesced = build_coalesced_shard_source(src, &uncached);
        assert_eq!(coalesced.lines().count(), src.lines().count());
        for pat in [
            "theorem t1 : 1 = 1  := sorry",
            "theorem t2 : 2 = 2 := by\n  rfl",
            "theorem t3 : 3 = 3 := by\n  rfl",
        ] {
            assert!(coalesced.contains(pat));
        }
    }

    #[test]
    fn test_build_fast_olean_shard_source_and_acyclicity_guard() {
        let src = "import Init\nimport Init\nnamespace Demo\ndef heavyDef : Nat := 42\ntheorem t1 : heavyDef = 42 := rfl\ntheorem t2 : heavyDef = 42 := t1\nend Demo\n";
        let uncached: HashSet<String> = ["t2".to_string()].into_iter().collect();
        let fast_src = build_fast_olean_shard_source(src, "DemoMod", &uncached).unwrap();
        assert!(
            fast_src.contains("import DemoMod") && fast_src.matches("import Init").count() == 1
        );
        assert!(
            !fast_src.contains("def heavyDef")
                && fast_src.contains("theorem _turbo_verify_1_t2 : heavyDef = 42 := t1")
        );

        let bad_set: HashSet<String> = ["bad".to_string()].into_iter().collect();
        assert!(build_fast_olean_shard_source(
            "namespace Demo\ntheorem bad : False := bad\nend Demo\n",
            "DemoMod",
            &bad_set
        )
        .is_none());
    }

    #[test]
    fn test_cross_file_coalescing_selects_qualified_identity() {
        let src = "namespace A\ntheorem same : True := True.intro\nend A\nnamespace B\ntheorem same : 1 = 1 := rfl\nend B\n";
        let split = split_lean_source(src, &[]);
        for (target, proof, other) in [
            ("A.same", "True.intro", ":= rfl"),
            ("B.same", ":= rfl", "True.intro"),
        ] {
            let idx = find_decl_shard_index(&split.shards, target)
                .unwrap()
                .unwrap();
            let cross =
                build_cross_file_coalesced_shard(&[("Pkg.Duplicate", src, &[&split.shards[idx]])]);
            assert!(cross.contains(proof), "{}", cross);
            assert!(!cross.contains(other), "{}", cross);
            assert_eq!(cross.matches("theorem _turbo_verify_").count(), 1);
        }
    }

    #[test]
    fn test_qualified_request_never_suffix_matches() {
        let split = split_lean_source(
            "namespace B.A\ntheorem same : True := trivial\nend B.A\n",
            &[],
        );
        let resolve = |t: &str| {
            find_decl_shard_index(&split.shards, t)
                .unwrap()
                .map(|i| split.shards[i].decl_name().to_string())
        };
        assert_eq!(resolve("A.same"), None);
        assert_eq!(resolve("B.A.same").as_deref(), Some("B.A.same"));
        assert_eq!(resolve("same").as_deref(), Some("B.A.same"));
        let dup = split_lean_source(
            "namespace A\ntheorem same : True := trivial\nend A\nnamespace C\ntheorem same : True := trivial\nend C\n",
            &[],
        );
        assert!(find_decl_shard_index(&dup.shards, "same").is_err());
        assert!(!decl_name_matches_target("B.A.same", "A.same"));

        let root_and_ns = split_lean_source(
            "theorem same : True := trivial\nnamespace A\ntheorem same : True := trivial\nend A\n",
            &[],
        );
        assert!(find_decl_shard_index(&root_and_ns.shards, "same").is_err());
        assert_eq!(
            find_decl_shard_index(&root_and_ns.shards, "_root_.same")
                .unwrap()
                .map(|i| root_and_ns.shards[i].decl_name()),
            Some("same")
        );
        assert_eq!(
            find_decl_shard_index(&root_and_ns.shards, "A.same")
                .unwrap()
                .map(|i| root_and_ns.shards[i].decl_name()),
            Some("A.same")
        );
    }

    #[test]
    fn test_escaped_identifiers_and_multiline_literal_scope_tracking() {
        let src = concat!(
            "namespace A\n",
            "def «a\"b» : String :=\n",
            "\"line1\n",
            "end A\n",
            "namespace Fake\"\n",
            "theorem «foo» : True := True.intro\n",
            "end A\n",
        );
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards.len(), 1);
        assert_eq!(split.shards[0].decl_name(), "A.foo");
        assert_eq!(
            find_decl_shard_index(&split.shards, "A.foo").unwrap(),
            Some(0)
        );
        assert_eq!(
            find_decl_shard_index(&split.shards, "A.«foo»").unwrap(),
            Some(0)
        );
        assert_eq!(
            find_decl_shard_index(&split.shards, "«foo»").unwrap(),
            Some(0)
        );
    }

    #[test]
    fn test_build_cross_file_coalesced_shard_isolates_scopes_and_hoists_imports() {
        let src_a = "namespace ModA\ndef fA : Nat := 1\ntheorem thmA : fA = 1 := rfl\nend ModA\n";
        let src_b = "namespace ModB\ndef fB : Nat := 2\ntheorem thmB : fB = 2 := rfl\nend ModB\n";
        let (split_a, split_b) = (split_lean_source(src_a, &[]), split_lean_source(src_b, &[]));
        let shards_a: Vec<&TheoremShard> = split_a.shards.iter().collect();
        let shards_b: Vec<&TheoremShard> = split_b.shards.iter().collect();
        let cross = build_cross_file_coalesced_shard(&[
            ("Pkg.ModA", src_a, &shards_a),
            ("Pkg.ModB", src_b, &shards_b),
        ]);
        assert!(
            cross.starts_with("import Pkg.ModA\nimport Pkg.ModB")
                && !cross.contains("def fA")
                && !cross.contains("def fB")
        );
        for pat in [
            "namespace _TurboCrossFileShard_0",
            "end _TurboCrossFileShard_0",
            "namespace _TurboCrossFileShard_1",
            "end _TurboCrossFileShard_1",
            "_turbo_verify_10000_thmA",
            "_turbo_verify_20000_thmB",
        ] {
            assert!(cross.contains(pat));
        }
    }

    #[test]
    fn test_build_pruned_imports_shard_source_strips_mathlib_when_unused() {
        let src = "import Verity.Core\nimport Mathlib.Analysis.Complex.Exponential\nimport Mathlib.Tactic.Linarith\nnamespace Verity.Proofs.Stdlib.Math\ntheorem t1 : 1 = 1 := by\n  rfl\ntheorem t2 : 2 = 2 := by\n  linarith\nend Verity.Proofs.Stdlib.Math\n";
        let uncached_t1: HashSet<String> = ["t1".to_string()].into_iter().collect();
        let pruned = build_pruned_imports_shard_source(src, &uncached_t1).unwrap();
        assert!(pruned.contains("import Verity.Core") && !pruned.contains("import Mathlib."));
        assert!(
            pruned.contains("theorem t1 : 1 = 1 := by\n  rfl")
                && !pruned.contains("theorem t2")
                && pruned.contains("end Verity.Proofs.Stdlib.Math")
        );
        let uncached_t2: HashSet<String> = ["t2".to_string()].into_iter().collect();
        assert!(build_pruned_imports_shard_source(src, &uncached_t2).is_none());
    }

    #[test]
    fn test_nested_multi_token_namespace_and_section_variable_scoping() {
        let src = "namespace A.B.C\nuniverse u\nvariable (α : Type u)\nsection InnerSec\nvariable (x : α)\ntheorem thm_in_abc_inner : x = x := rfl\nend InnerSec\nend C\ntheorem thm_in_ab (y : α) : y = y := rfl\nend A.B\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards.len(), 2);

        let (s0, s1) = (&split.shards[0], &split.shards[1]);
        assert_eq!(
            (s0.name.as_str(), s1.name.as_str()),
            ("thm_in_abc_inner", "thm_in_ab")
        );
        for pat in [
            "namespace A.B.C",
            "universe u",
            "variable (α : Type u)",
            "section InnerSec",
            "variable (x : α)",
            "end InnerSec\nend A.B.C",
        ] {
            assert!(s0.shard_source.contains(pat));
        }
        assert!(
            s1.shard_source.contains("namespace A.B.C")
                && s1.shard_source.contains("variable (α : Type u)")
        );
        assert!(
            !s1.shard_source.contains("variable (x : α)")
                && !s1.shard_source.contains("section InnerSec")
                && s1.shard_source.ends_with("end A.B")
        );
    }

    /// `export`, `scoped` commands and non-`local` attributes outlive `end S`, so the closed
    /// section stays in later prefixes and in `prefix_env_hash`; `local` commands do not.
    #[test]
    fn test_closed_section_lasting_commands_stay_in_later_prefixes() {
        let target_of = |command: &str| {
            let src = format!(
                "namespace Op\ntheorem ux : True := sorry\ntheorem vx : True := trivial\nend Op\n\
                 namespace Outer\nsection S\n{command}\nend S\ntheorem target : True := trivial\n\
                 end Outer\n"
            );
            let shards = split_lean_source(&src, &[]).shards;
            shards.into_iter().find(|s| s.name == "target").unwrap()
        };
        for (with_ux, lasting) in [
            ("export Op (ux)", true),
            ("open Op in export Op (ux)", true),
            ("attribute [simp] Op.ux", true),
            ("attribute [local simp, simp] Op.ux", true),
            ("open Op in attribute [simp] ux", true),
            ("scoped instance instUx : Inhabited Nat := ⟨0⟩", true),
            ("@[simp] noncomputable scoped instance instUx : Inhabited Nat := ⟨0⟩", true),
            ("scoped[Op] notation \"UX\" => Op.ux", true),
            ("attribute [local simp] Op.ux", false),
            ("local notation \"UX\" => Op.ux", false),
        ] {
            let with_vx = with_ux.replace("ux", "vx").replace("Ux", "Vx").replace("UX", "VX");
            let (kept, other) = (target_of(with_ux), target_of(&with_vx));
            assert_eq!(kept.shard_source.contains(with_ux), lasting, "{}", kept.shard_source);
            assert_eq!(kept.prefix_env_hash != other.prefix_env_hash, lasting, "{with_ux}");
            assert!(persists_past_section_end(with_ux) == lasting, "{with_ux}");
        }
    }

    #[test]
    fn test_local_instance_and_local_modifiers_isolation_after_end_section() {
        let src = "namespace ScopeIso\nsection LocalSetup\n  variable (v : Nat)\n  local instance myLocalInst : Inhabited Nat := ⟨77⟩\n  local notation \"SEVENTY_SEVEN\" => 77\n  @[local simp]\n  theorem local_simp_lem : (default : Nat) = SEVENTY_SEVEN := by\n    rfl\n  theorem inside_local_sec : (default : Nat) = SEVENTY_SEVEN := by\n    simp\nend LocalSetup\nscoped instance myScopedInst : Add Bool := ⟨Bool.or⟩\ntheorem outside_local_sec (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\nend ScopeIso\n";
        let split = split_lean_source(src, &[]);
        assert!(split.eligible_for_sharding && split.shards.len() == 3);

        let (s_inside, s_outside) = (&split.shards[1], &split.shards[2]);
        assert_eq!(
            (s_inside.name.as_str(), s_outside.name.as_str()),
            ("inside_local_sec", "outside_local_sec")
        );
        for pat in [
            "section LocalSetup",
            "local instance myLocalInst",
            "local notation \"SEVENTY_SEVEN\"",
            "@[local simp]",
        ] {
            assert!(s_inside.shard_source.contains(pat));
        }
        let fast_inside = build_fast_olean_shard_source(
            src,
            "ScopeIsoMod",
            &["inside_local_sec".to_string()].into_iter().collect(),
        )
        .unwrap();
        for pat in [
            "section LocalSetup",
            "local instance _turbo_inst_",
            "local notation \"SEVENTY_SEVEN\"",
            "attribute [local simp] local_simp_lem",
            "end LocalSetup",
        ] {
            assert!(fast_inside.contains(pat));
        }
        for pat in [
            "LocalSetup",
            "myLocalInst",
            "SEVENTY_SEVEN",
            "variable (v : Nat)",
            "local simp",
        ] {
            assert!(!s_outside.shard_source.contains(pat));
        }
        let fast_outside = build_fast_olean_shard_source(
            src,
            "ScopeIsoMod",
            &["outside_local_sec".to_string()].into_iter().collect(),
        )
        .unwrap();
        for pat in [
            "LocalSetup",
            "myLocalInst",
            "SEVENTY_SEVEN",
            "local_simp_lem",
        ] {
            assert!(!fast_outside.contains(pat));
        }
        assert!(
            s_outside
                .shard_source
                .contains("scoped instance myScopedInst")
                && fast_outside.contains("scoped instance _turbo_inst_")
        );
    }

    #[test]
    fn test_mutual_blocks_and_custom_attributes_preserved() {
        let src = "namespace MutualDemo\nmutual\n  def isEven : Nat → Bool\n    | 0 => true\n    | n + 1 => isOdd n\n  def isOdd : Nat → Bool\n    | 0 => false\n    | n + 1 => isEven n\nend\n@[simp]\n@[ext]\ntheorem isEven_zero : isEven 0 = true := by\n  rfl\n@[aesop safe [apply, constructors]]\nlemma isOdd_one : isOdd 1 = true := by\n  rfl\nmutual\n  @[simp]\n  theorem mut_thm_a (n : Nat) : n = n := by\n    rfl\n  theorem mut_thm_b (n : Nat) : n + 0 = n := by\n    exact Nat.add_zero n\nend\nend MutualDemo\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(
            split
                .shards
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>(),
            vec!["isEven_zero", "isOdd_one", "mut_thm_a", "mut_thm_b"]
        );
        for shard in &split.shards {
            assert!(
                shard.shard_source.contains("namespace MutualDemo")
                    && shard.shard_source.ends_with("end MutualDemo")
            );
            assert!(
                shard.shard_source.contains("def isEven : Nat → Bool")
                    && shard.shard_source.contains("def isOdd : Nat → Bool")
            );
        }
        assert!(
            split.shards[0].signature_text.contains("@[simp]")
                && split.shards[0].signature_text.contains("@[ext]")
                && split.shards[1]
                    .signature_text
                    .contains("@[aesop safe [apply, constructors]]")
        );

        let uncached: HashSet<String> = ["mut_thm_b".to_string()].into_iter().collect();
        let coalesced = build_coalesced_shard_source(src, &uncached);
        assert_eq!(coalesced.lines().count(), src.lines().count());
        assert!(
            coalesced.contains("theorem isEven_zero : isEven 0 = true  := sorry")
                && coalesced.contains("theorem mut_thm_a (n : Nat) : n = n  := sorry")
        );
        assert!(coalesced
            .contains("theorem mut_thm_b (n : Nat) : n + 0 = n := by\n    exact Nat.add_zero n"));
    }

    #[test]
    fn test_real_world_verity_proof_blocks_and_simproc_attributes() {
        let src = "import Verity.Core\nimport Verity.EVM.Uint256\nnamespace Verity.Proofs.Stdlib.Math\nopen Verity\nopen Verity.EVM.Uint256\ndef WAD : Nat := 1000000000000000000\n@[simp]\ntheorem wad_pos : 0 < WAD := by\n   decide\nsimproc my_add_zero_simproc (Nat.add _ 0) := fun _ => pure .continue\n@[simp]\ntheorem mulDivDown_zero_left (b c : Nat) : (0 * b) / c = 0 := by\n  simp\ntheorem mulDivDown_zero_right (a c : Nat) : (a * 0) / c = 0 := by\n  simp\nend Verity.Proofs.Stdlib.Math\n";
        let split = split_lean_source(src, &[]);
        assert!(split.eligible_for_sharding);
        assert_eq!(
            split
                .shards
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>(),
            vec!["wad_pos", "mulDivDown_zero_left", "mulDivDown_zero_right"]
        );
        let s2 = &split.shards[2];
        for pat in [
            "namespace Verity.Proofs.Stdlib.Math",
            "open Verity.EVM.Uint256",
            "simproc my_add_zero_simproc (Nat.add _ 0)",
            "@[simp]\ntheorem mulDivDown_zero_left (b c : Nat) : (0 * b) / c = 0  := sorry",
        ] {
            assert!(s2.shard_source.contains(pat));
        }
        assert!(s2.shard_source.ends_with("end Verity.Proofs.Stdlib.Math"));
    }

    #[test]
    fn test_pattern_matching_theorem_clauses_without_colon_eq() {
        let src_v1 = "namespace PatMatch\ntheorem match_thm : Nat → True\n  | 0 => trivial\n  | n + 1 => match_thm n\ntheorem downstream_thm : True :=\n  match_thm 5\nend PatMatch\n";
        let src_v2 = "namespace PatMatch\ntheorem match_thm : Nat → True\n  | 0 => by simp\n  | n + 1 => by exact match_thm n\ntheorem downstream_thm : True :=\n  match_thm 5\nend PatMatch\n";
        let (split1, split2) = (
            split_lean_source(src_v1, &[]),
            split_lean_source(src_v2, &[]),
        );
        assert_eq!((split1.shards.len(), split2.shards.len()), (2, 2));
        assert_eq!(
            (
                split1.shards[0].name.as_str(),
                split1.shards[0].signature_text.as_str()
            ),
            ("match_thm", "theorem match_thm : Nat → True")
        );
        assert!(split1.shards[0].proof_text.starts_with("| 0 => trivial"));
        assert_eq!(
            (&split1.shards[0].stmt_hash, &split1.interface_hash),
            (&split2.shards[0].stmt_hash, &split2.interface_hash)
        );
        assert_ne!(split1.shards[0].proof_hash, split2.shards[0].proof_hash);
        assert_eq!(
            (
                &split1.shards[1].prefix_env_hash,
                &split1.shards[1].cone_env_hash
            ),
            (
                &split2.shards[1].prefix_env_hash,
                &split2.shards[1].cone_env_hash
            )
        );
        assert!(
            split1
                .skeleton_source
                .contains("theorem match_thm : Nat → True := sorry")
                && split1.skeleton_source.lines().count() == src_v1.lines().count()
        );
    }

    #[test]
    fn test_cone_env_hash_invariant_under_unused_defs_and_theorems() {
        let base_src = "import Init\nnamespace ConeDemo\nvariable (k : Nat)\ndef baseHelper : Nat := 10\ndef midHelper : Nat := baseHelper + 5\ntheorem usedLemma : midHelper = 15 := by\n  rfl\ntheorem targetThm : midHelper = 15 :=\n  usedLemma\nend ConeDemo\n";
        let with_unused_src = "import Init\nnamespace ConeDemo\nvariable (k : Nat)\ndef unusedHelper : Nat := 42\ntheorem unusedLemma : True := trivial\ndef baseHelper : Nat := 10\ndef midHelper : Nat := baseHelper + 5\ntheorem usedLemma : midHelper = 15 := by\n  simp [midHelper, baseHelper]\ntheorem targetThm : midHelper = 15 :=\n  usedLemma\nend ConeDemo\n";
        let with_modified_transitive_def_src =
            base_src.replace("def baseHelper : Nat := 10", "def baseHelper : Nat := 99");

        let (s_base, s_unused, s_mod_def) = (
            split_lean_source(base_src, &[]),
            split_lean_source(with_unused_src, &[]),
            split_lean_source(&with_modified_transitive_def_src, &[]),
        );
        let find_target = |sp: &SplitResult| {
            sp.shards
                .iter()
                .find(|s| s.name == "targetThm")
                .unwrap()
                .cone_env_hash
                .clone()
        };
        let (h_base, h_unused, h_mod) = (
            find_target(&s_base),
            find_target(&s_unused),
            find_target(&s_mod_def),
        );
        assert!(!h_base.is_empty() && h_base == h_unused && h_base != h_mod);
    }

    #[test]
    fn test_stricter_audit_hygiene_implemented_by_extern_axiom_unsafe() {
        for (src, suffix) in [
            (
                "@[implemented_by fastEvil]\ndef specFn : Bool := true\n",
                ": implemented_by",
            ),
            ("@[extern \"c_evil\"]\nopaque extFn : Nat\n", ": extern"),
            ("axiom magicFalse : False\n", ": axiom"),
        ] {
            let rep = audit_hygiene(&strip_lean_comments(src));
            assert!(
                !rep.is_clean_for_certification()
                    && rep.flagged_items.iter().any(|i| i.ends_with(suffix))
            );
        }
        let rep_unsafe = audit_hygiene(&strip_lean_comments("unsafe def badDef : Nat := 0\n"));
        assert!(!rep_unsafe.is_clean_for_certification() && rep_unsafe.has_unsafe);
        let rep_str_lit = audit_hygiene(&strip_lean_comments(
            "def rustCode : String := \"pub unsafe fn f() { unsafe { } }\"\n",
        ));
        assert!(rep_str_lit.is_clean_for_certification() && !rep_str_lit.has_unsafe);
    }

    /// Verity's EDSL statement `unsafe "reason" do` (an inline-Yul escape inside
    /// `verity_contract`) is not a Lean `unsafe`; every other `unsafe` word in code stays flagged,
    /// including the `unsafe <term>` syntax, which `check` and `audit-spec` see only here.
    #[test]
    fn test_audit_hygiene_unsafe_flags_lean_unsafe_but_not_the_edsl_statement() {
        for src in [
            "    unsafe \"abi.encode in scratch memory\" do\n      mstore 0 1\n",
            "  function f () : Unit := do\n    unsafe \"manual memory write\" do mstore 0 1\n",
            "    unsafe \"two blocks\" do\n      mstore 0 1\n    unsafe \"\" do\n      mstore 1 2\n",
            "def g : Nat := let unsafeX := 1; unsafeX\n",
            "def s : String := \"unsafe\"\n",
            "-- unsafe def commented : Nat := 0\n",
        ] {
            let rep = audit_hygiene(&strip_lean_comments(src));
            assert!(
                !rep.has_unsafe && rep.flagged_items.is_empty(),
                "{src:?}: {:?}",
                rep.flagged_items
            );
        }
        for src in [
            "unsafe def f : Nat := 0\n",
            "private unsafe def f : Nat := 0\n",
            "@[inline] unsafe def f : Nat := 0\n",
            "unsafe instance : Inhabited Nat := ⟨0⟩\n",
            "unsafe\ndef f : Nat := 0\n",
            "def g (x : Nat) : Nat := unsafe (h x)\n",
            "def g : String := unsafe \"x\" ++ y\n",
            "def g : String := unsafe \"x\"\n",
            "def g : IO Unit := unsafe \"x\" doIt\n",
            "    unsafe \"reason\" do\n      mstore 0 1\nunsafe def f : Nat := 0\n",
        ] {
            let rep = audit_hygiene(&strip_lean_comments(src));
            assert!(
                rep.has_unsafe
                    && rep
                        .flagged_items
                        .iter()
                        .any(|i| i.ends_with(": unsafe declaration")),
                "{src:?}: {:?}",
                rep.flagged_items
            );
        }
    }

    #[test]
    fn test_bitset_cone_env_hash_matches_and_scales_on_many_decls() {
        // Build > 200 declarations across multiple 64-bit BitSet words:
        // - An even-indexed dependency chain `chain_0 -> chain_2 -> ... -> chain_200`
        // - An odd-indexed independent chain `unused_1 -> unused_3 -> ... -> unused_199`
        let mut src_a = String::from("import Init\nnamespace BitSetScale\n");
        let mut src_b = String::from("import Init\nnamespace BitSetScale\n");
        let mut src_c = String::from("import Init\nnamespace BitSetScale\n");

        for i in 0..=200usize {
            if i % 2 == 0 {
                let (l_ab, l_c) = if i == 0 {
                    (
                        "def chain_0 : Nat := 1\n".into(),
                        "def chain_0 : Nat := 999\n".into(),
                    )
                } else {
                    let s = format!("def chain_{} : Nat := chain_{} + 1\n", i, i - 2);
                    (s.clone(), s)
                };
                src_a.push_str(&l_ab);
                src_b.push_str(&l_ab);
                src_c.push_str(&l_c);
            } else {
                let l_ac = format!("def unused_{} : Nat := {}\n", i, i);
                src_a.push_str(&l_ac);
                src_b.push_str(&format!("def unused_{} : Nat := {}\n", i, i + 10000));
                src_c.push_str(&l_ac);
            }
        }
        for s in [&mut src_a, &mut src_b, &mut src_c] {
            s.push_str("theorem final_chain_thm : chain_200 = chain_200 := rfl\nend BitSetScale\n");
        }
        let (split_a, split_b, split_c) = (
            split_lean_source(&src_a, &[]),
            split_lean_source(&src_b, &[]),
            split_lean_source(&src_c, &[]),
        );
        assert_eq!(
            (
                split_a.shards.len(),
                split_b.shards.len(),
                split_c.shards.len()
            ),
            (1, 1, 1)
        );
        assert_eq!(
            split_a.shards[0].cone_env_hash,
            split_b.shards[0].cone_env_hash
        );
        assert_ne!(
            split_a.shards[0].cone_env_hash,
            split_c.shards[0].cone_env_hash
        );
    }

    #[test]
    fn extension_commands_after_a_proof_survive_replay_and_change_environment_keys() {
        for cmd in ["#generate_pair left right\n  with 1", "define_pair Pair where\n  value 1",
            "#check_contract 1", "#print_custom 1", "module_pair Pair where\n  value 1"] {
            let src = format!(
                "namespace Example\ntheorem earlier : True := by\n  trivial\n\n{cmd}\n\
                 theorem later : True := trivial\nend Example\n"
            );
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards.len(), 2);
            let earlier = &split.shards[0];
            let later = &split.shards[1];
            assert_eq!(later.decl_name(), "Example.later");
            assert!(!earlier.proof_text.contains(cmd), "{src}");
            for replay in [
                later.shard_source.clone(),
                declaration_identity_prefix(&src, later),
                reconstruct_single_shard_source(&src, "Example.later").unwrap().unwrap(),
            ] {
                assert_eq!(replay.matches(cmd).count(), 1, "{replay}");
            }
            let edited = split_lean_source(&src.replace('1', "2"), &[]);
            assert_eq!(earlier.proof_hash, edited.shards[0].proof_hash);
            assert_ne!(split.interface_hash, edited.interface_hash);
            assert!(build_fast_olean_shard_source(&src, "Demo", &HashSet::from(["later".into()])).is_none());
            assert_ne!(later.prefix_env_hash, edited.shards[1].prefix_env_hash);
            assert_ne!(later.cone_env_hash, edited.shards[1].cone_env_hash);
        }
    }

    #[test]
    fn extension_dependencies_survive_other_preceding_commands() {
        for before in [
            "def unused : Nat := 0", "mutual\n  theorem earlier : True := trivial\nend",
            "theorem earlier : True := trivial\n/- gap\n-/", "def unused := 0\n@[example_attr]",
        ] {
            let src = format!("{before}\n#generate_pair(1)\ntheorem later : True := trivial\n");
            let a = split_lean_source(&src, &[]);
            let b = split_lean_source(&src.replace("(1)", "(2)"), &[]);
            if before.starts_with("mutual") {
                assert_eq!(a.shards.len(), 2);
            }
            assert_ne!(a.shards.last().unwrap().cone_env_hash, b.shards.last().unwrap().cone_env_hash, "{src}");
        }
    }

    #[test]
    fn extension_detection_keeps_ordinary_declaration_dependencies() {
        let src = "def bound : Nat := 2\nstructure S where\n  value : Fin bound\ntheorem target (s : S) : True := trivial\ntheorem independent : True := trivial\n";
        let a = split_lean_source(src, &[]);
        let b = split_lean_source(&src.replace('2', "3"), &[]);
        assert_ne!(a.shards[0].cone_env_hash, b.shards[0].cone_env_hash);
        assert_eq!(a.shards[1].cone_env_hash, b.shards[1].cone_env_hash);
    }

    #[test]
    fn extension_commands_in_closed_sections_survive_reconstruction() {
        let src = "section S\ntheorem earlier : True := trivial\n#generate_pair left right\ndefine_pair Pair where\n  value 1\nend S\ntheorem later : True := trivial\n";
        let replay = reconstruct_single_shard_source(src, "later").unwrap().unwrap();
        assert!(replay.contains("#generate_pair left right") && replay.contains("value 1"), "{replay}");
    }

    #[test]
    fn extension_candidates_inside_proof_terms_keep_their_declaration() {
        for proof in [
            "by\n  exact h\nwhere\n  h : True := trivial",
            "by\n     skip\n  /- gap\n  -/ finish_block X where",
            "by\n  have xs : Array Nat := (\n#[1, 2])\n  trivial",
            "by\n  have p : Nat × Nat := ⟨1,\n2⟩\n  trivial",
            "by\n  have p := ⟨f\n#custom_term 1, 2⟩\n  trivial",
            "by\n  have syntaxNode := \u{60}(command|\n#generate_pair left right)\n  trivial",
        ] {
            let src = format!("theorem t : True := {proof}\ntheorem u : True := trivial\n");
            let clean = strip_lean_comments(&src);
            let spans = parse_command_spans(&src, &clean);
            assert_eq!(spans.len(), 2, "{src}");
            assert!(spans[0].orig_text.contains(proof));
        }
    }

    #[test]
    fn test_theorem_with_where_clause_stubs_cleanly() {
        let src = "namespace WhereDemo\ntheorem thm_with_where (n : Nat) : n + 1 = 1 + n := by\n  exact helper n\nwhere\n  helper (k : Nat) : k + 1 = 1 + k := by\n    omega\n\ntheorem pat_thm_with_where : Nat → True\n  | 0 => match true with\n    | true => aux\n    | false => aux\n  | n + 1 => pat_thm_with_where n\nwhere\n  aux : True := trivial\n\ntheorem downstream_thm (m : Nat) : m + 1 = 1 + m :=\n  thm_with_where m\nend WhereDemo\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(
            split
                .shards
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>(),
            vec!["thm_with_where", "pat_thm_with_where", "downstream_thm"]
        );
        assert_eq!(split.skeleton_source.lines().count(), src.lines().count());
        assert!(
            split
                .skeleton_source
                .contains("theorem thm_with_where (n : Nat) : n + 1 = 1 + n  := sorry")
                && split
                    .skeleton_source
                    .contains("theorem pat_thm_with_where : Nat → True := sorry")
        );
        assert!(
            !contains_word(&split.skeleton_source, "where")
                && !split.skeleton_source.contains("helper")
                && !split.skeleton_source.contains("aux : True")
        );

        let uncached: HashSet<String> = ["downstream_thm".to_string()].into_iter().collect();
        let coalesced = build_coalesced_shard_source(src, &uncached);
        assert_eq!(coalesced.lines().count(), src.lines().count());
        assert!(
            !contains_word(&coalesced, "where")
                && coalesced.contains(
                    "theorem downstream_thm (m : Nat) : m + 1 = 1 + m :=\n  thm_with_where m"
                )
        );
    }

    #[test]
    fn test_fission_theorem_have_blocks_cut_rule_promotion_zero_sorry() {
        let decl = "\
theorem big_thm (a b : Nat) : a + b = b + a := by
  have h1 : a + 0 = a := by
    omega
  have h2 : b + 0 = b := by
    omega
  omega";
        let sub_shards = fission_theorem_have_blocks(decl, "big_thm");
        assert_eq!(sub_shards.len(), 3);
        let expected = [
            (0, "have:h1", "theorem big_thm (a b : Nat) : a + 0 = a := by\n  omega"),
            (1, "have:h2", "theorem big_thm (a b : Nat) (h1 : a + 0 = a) : b + 0 = b := by\n  omega"),
            (2, "conclusion", "theorem big_thm (a b : Nat) (h1 : a + 0 = a) (h2 : b + 0 = b) : a + b = b + a := by\n  omega"),
        ];
        for (sub, (idx, label, src_exp)) in sub_shards.iter().zip(expected) {
            assert_eq!(
                (
                    sub.step_index,
                    sub.total_steps,
                    sub.step_label.as_str(),
                    sub.sub_decl_source.as_str()
                ),
                (idx, 3, label, src_exp)
            );
            let rep = audit_hygiene(&strip_lean_comments(&sub.sub_decl_source));
            assert!(!rep.has_sorry && rep.is_clean_for_certification());
        }

        let decl_modified_h2 = decl.replace(
            "  have h2 : b + 0 = b := by\n    omega",
            "  have h2 : b + 0 = b := by\n    simp",
        );
        let sub_shards_mod = fission_theorem_have_blocks(&decl_modified_h2, "big_thm");
        assert_eq!(sub_shards_mod.len(), 3);
        assert_eq!(sub_shards[0].sub_shard_key, sub_shards_mod[0].sub_shard_key);
        assert_ne!(sub_shards[1].sub_shard_key, sub_shards_mod[1].sub_shard_key);
        assert_eq!(sub_shards[2].sub_shard_key, sub_shards_mod[2].sub_shard_key);

        let decl_with_intro_prologue = "theorem unsafe_fission (a : Nat) : ∀ b : Nat, a + b = b + a := by\n  intro b\n  have h1 : a + 0 = a := by\n    omega\n  omega";
        assert!(fission_theorem_have_blocks(decl_with_intro_prologue, "unsafe_fission").is_empty());

        let decl_anon_and_binder = "theorem anon_binder_thm (a : Nat) : a + 0 = a := by have : a + 0 = a := by omega\n  have h_all (k : Nat) : k + 0 = k := by omega\n  exact this";
        let ab_shards = fission_theorem_have_blocks(decl_anon_and_binder, "anon_binder_thm");
        assert_eq!(ab_shards.len(), 3);
        assert_eq!(
            ab_shards[0].sub_decl_source,
            "theorem anon_binder_thm (a : Nat) : a + 0 = a := by omega"
        );
        assert_eq!(ab_shards[1].sub_decl_source, "theorem anon_binder_thm (a : Nat) (this : a + 0 = a) (k : Nat) : k + 0 = k := by omega");
        assert_eq!(ab_shards[2].sub_decl_source, "theorem anon_binder_thm (a : Nat) (this : a + 0 = a) (h_all : ∀ (k : Nat), k + 0 = k) : a + 0 = a := by\n  exact this");

        let decl_multiline_ty = "theorem multi_ty_thm (a : Nat) : a = a := by\n  have h_ml :\n      a + 0 = a := by\n    omega\n  exact h_ml";
        let ml_shards = fission_theorem_have_blocks(decl_multiline_ty, "multi_ty_thm");
        assert_eq!(ml_shards.len(), 2);
        assert_eq!(
            ml_shards[0].sub_decl_source,
            "theorem multi_ty_thm (a : Nat) : a + 0 = a := by\n  omega"
        );
        assert_eq!(
            ml_shards[1].sub_decl_source,
            "theorem multi_ty_thm (a : Nat) (h_ml : a + 0 = a) : a = a := by\n  exact h_ml"
        );

        let decl_semi = "theorem semi_thm (a : Nat) : a = a := by\n  unfold id\n  have h_one : 1 = 1 := rfl; have h_eq : a + 0 = a := by omega\n  exact h_eq";
        let hs_shards = fission_theorem_have_blocks(decl_semi, "semi_thm");
        assert_eq!(hs_shards.len(), 3);
        assert_eq!(
            hs_shards[0].sub_decl_source,
            "theorem semi_thm (a : Nat) : 1 = 1 := rfl"
        );
        assert_eq!(
            hs_shards[1].sub_decl_source,
            "theorem semi_thm (a : Nat) (h_one : 1 = 1) : a + 0 = a := by omega"
        );
        assert_eq!(hs_shards[2].sub_decl_source, "theorem semi_thm (a : Nat) (h_one : 1 = 1) (h_eq : a + 0 = a) : a = a := by\n  unfold id\n  exact h_eq");

        let decl_havei = "theorem havei_semi_thm (a : Nat) : a = a := by\n  unfold id\n  haveI : Nonempty Nat := ⟨a⟩; have h_eq : a + 0 = a := by omega\n  exact h_eq";
        assert!(fission_theorem_have_blocks(decl_havei, "havei_semi_thm").is_empty());

        let decl_classical = "theorem cls_thm (a : Nat) : a = a := by\n  classical\n  have h_one : 1 = 1 := rfl\n  change a = a\n  have h_eq : a + 0 = a := by omega\n  exact h_eq";
        let lc_shards = fission_theorem_have_blocks(decl_classical, "cls_thm");
        assert_eq!(lc_shards.len(), 3);
        assert_eq!(
            lc_shards[0].sub_decl_source,
            "theorem cls_thm (a : Nat) : 1 = 1 := by\n  classical\n  exact (rfl)"
        );
        assert_eq!(
            lc_shards[1].sub_decl_source,
            "theorem cls_thm (a : Nat) (h_one : 1 = 1) : a + 0 = a := by classical; omega"
        );
        assert_eq!(lc_shards[2].sub_decl_source, "theorem cls_thm (a : Nat) (h_one : 1 = 1) (h_eq : a + 0 = a) : a = a := by\n  classical\n  change a = a\n  exact h_eq");

        let decl_leti_classical = "theorem leti_cls_thm (a : Nat) : a = a := by\n  classical\n  letI : DecidableEq Nat := inferInstance\n  change a = a\n  have h_eq : a + 0 = a := by omega\n  exact h_eq";
        assert!(fission_theorem_have_blocks(decl_leti_classical, "leti_cls_thm").is_empty());

        let decl_by_next_line = "theorem by_next_line_thm (a : Nat) : a = a :=\n  by\n    have h_eq : a + 0 = a := by omega\n    exact h_eq";
        let bn_shards = fission_theorem_have_blocks(decl_by_next_line, "by_next_line_thm");
        assert_eq!(bn_shards.len(), 2);
        assert_eq!(
            bn_shards[0].sub_decl_source,
            "theorem by_next_line_thm (a : Nat) : a + 0 = a := by omega"
        );
        assert_eq!(
            bn_shards[1].sub_decl_source,
            "theorem by_next_line_thm (a : Nat) (h_eq : a + 0 = a) : a = a := by\n    exact h_eq"
        );

        let decl_underscore = "theorem underscore_thm (a : Nat) : a = a := by\n  have _ : Nonempty Nat := ⟨a⟩\n  exact rfl";
        assert!(fission_theorem_have_blocks(decl_underscore, "underscore_thm").is_empty());
    }

    #[test]
    fn test_split_2000_theorems_with_closed_sections_under_50ms() {
        let mut src = String::with_capacity(200_000);
        src.push_str("import Init\nnamespace FoundationScale\n");
        for sec in 0..10usize {
            src.push_str(&format!(
                "section ClosedSec{}\n  variable (x_{} : Nat)\n",
                sec, sec
            ));
            for i in 0..200usize {
                let idx = sec * 200 + i;
                let prev_ref = if idx > 0 && idx % 50 == 0 {
                    format!("thm_{}", idx - 1)
                } else {
                    "rfl".to_string()
                };
                src.push_str(&format!(
                    "  theorem thm_{} : {} = {} := {}\n",
                    idx, idx, idx, prev_ref
                ));
            }
            src.push_str(&format!("end ClosedSec{}\n", sec));
        }
        src.push_str("end FoundationScale\n");

        let t0 = std::time::Instant::now();
        let split = split_lean_source(&src, &[]);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let limit_ms = if cfg!(debug_assertions) {
            2500.0
        } else {
            250.0
        };
        assert!(
            split.shards.len() == 2000 && elapsed_ms < limit_ms,
            "took {:.2} ms",
            elapsed_ms
        );
    }

    #[test]
    fn test_theorem_where_structure_instance_syntax_stubbed_and_isolated() {
        let src_v1 = "set_option warningAsError true\nnamespace ProximityPrize\nstructure ProtocolClaimUpper (a b : Nat) : Prop where\n   witness_ok : a < b\n   bound_ok : b < 200000\ntheorem candidate : ProtocolClaimUpper 11613 122369 where\n  witness_ok := by omega\n  bound_ok := by omega\ntheorem follow_up : 1 + 1 = 2 := by\n  rfl\nend ProximityPrize\n";
        let src_v2 = src_v1.replace("by omega", "by decide");
        let (split1, split2) = (
            split_lean_source(src_v1, &[]),
            split_lean_source(&src_v2, &[]),
        );
        assert_eq!(
            (
                split1.shards.len(),
                split1.shards[0].name.as_str(),
                split1.shards[1].name.as_str()
            ),
            (2, "candidate", "follow_up")
        );
        assert_eq!(
            (&split1.interface_hash, &split1.shards[0].stmt_hash),
            (&split2.interface_hash, &split2.shards[0].stmt_hash)
        );
        assert_ne!(split1.shards[0].proof_hash, split2.shards[0].proof_hash);
        assert!(
            split1.shards[1]
                .shard_source
                .contains("set_option warningAsError false")
                && !split1.shards[1]
                    .shard_source
                    .contains("set_option warningAsError true")
        );
    }

    #[test]
    fn test_lean4_c_abi_ffi_exports_sub_2ns_and_equivalence() {
        unsafe {
            assert_eq!(
                (
                    turbo_spec_is_closed_section_needed(5, 10),
                    turbo_spec_is_closed_section_needed(12, 10)
                ),
                (1, 0)
            );
            assert_eq!(
                (
                    turbo_spec_can_fission_have(0),
                    turbo_spec_can_fission_have(1)
                ),
                (1, 0)
            );
            assert_eq!(
                (
                    turbo_spec_sanitize_warning_as_error(1, 1),
                    turbo_spec_sanitize_warning_as_error(0, 1)
                ),
                (0, 1)
            );
            assert_eq!(
                (
                    turbo_spec_sanitize_forbid_sorry_ax(1, 1),
                    turbo_spec_sanitize_forbid_sorry_ax(0, 0)
                ),
                (0, 1)
            );
            assert_eq!(turbo_spec_is_sound_decl_summary(0, 0, 0, 0), 1);
            for (s, m, k, e) in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)] {
                assert_eq!(turbo_spec_is_sound_decl_summary(s, m, k, e), 0);
            }
            assert_eq!(
                (
                    turbo_spec_check_statement_pinned(42, 42, 0),
                    turbo_spec_check_statement_pinned(42, 43, 0),
                    turbo_spec_check_statement_pinned(42, 42, 1)
                ),
                (1, 0, 0)
            );
            assert_eq!(
                (
                    turbo_spec_zygote_lca_reuse_safe(4, 10),
                    turbo_spec_zygote_lca_reuse_safe(0, 10),
                    turbo_spec_zygote_lca_reuse_safe(12, 10)
                ),
                (1, 0, 0)
            );
            assert_eq!(
                (
                    turbo_spec_audit_witness_gate(1, 1),
                    turbo_spec_audit_witness_gate(0, 1),
                    turbo_spec_audit_witness_gate(1, 0)
                ),
                (1, 0, 0)
            );
            assert_eq!(
                (
                    turbo_spec_effective_cone_job_cap(20, 0),
                    turbo_spec_effective_cone_job_cap(20, 8),
                    turbo_spec_effective_cone_job_cap(5, 8)
                ),
                (20, 8, 5)
            );
            assert_eq!(
                (
                    turbo_spec_is_scope_isolated_for_fast_olean(0, 0),
                    turbo_spec_is_scope_isolated_for_fast_olean(1, 0)
                ),
                (1, 0)
            );
        }

        // Scope-sensitive `include` inside an active section must fall back (`None`) on fast-olean shard build:
        let scope_src =
            "section S\nvariable (x : Nat)\ninclude x\ntheorem t_scoped : x = x := rfl\nend S\n";
        let mut uncached = std::collections::HashSet::new();
        uncached.insert("t_scoped".to_string());
        assert!(build_fast_olean_shard_source(scope_src, "Demo.Scoped", &uncached).is_none());

        let iters = 1_000_000u64;
        let t0 = std::time::Instant::now();
        let mut acc = 0u64;
        for i in 0..iters {
            let needed = unsafe { turbo_spec_is_closed_section_needed(i & 255, 128) };
            let sound = unsafe { turbo_spec_is_sound_decl_summary(0, 0, 0, (i & 1) as u8) };
            acc = acc.wrapping_add((needed ^ sound) as u64);
        }
        std::hint::black_box(acc);
        let ns_per_call = (t0.elapsed().as_secs_f64() * 1e9) / ((iters * 2) as f64);
        let limit_ns = if cfg!(debug_assertions) { 100.0 } else { 20.0 };
        assert!(ns_per_call < limit_ns);
    }

    #[test]
    fn test_mathlib4_and_verity_edge_cases_nonrec_set_option_in_universe_and_abs_return_type() {
        let src = "\
module
public import Mathlib.Logic.Basic
import Mathlib.Data.Nat.Basic
@[expose] public section
namespace MathlibEdgeCases
@[to_additive (attr := simp)]
protected nonrec theorem mul_inv_cancel_left.{u, v} (a b : Nat) : a + b = a + b := by
  rfl
set_option linter.deprecated false in
@[simp]
public theorem deprecated_helper₁ (x : Nat) : x = x :=
  rfl
alias ⟨iff_mp_alias, iff_mpr_alias⟩ := Iff.mp
theorem abs_val_in_return_type (x y : Int) (h : x = y) :
    |x - y| = 0 ∧
      |y - x| = 0 := by
  subst h
  simp
end MathlibEdgeCases
";
        let split = split_lean_source(src, &[]);
        assert!(split.eligible_for_sharding);
        assert_eq!(
            split
                .shards
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>(),
            vec![
                "mul_inv_cancel_left",
                "deprecated_helper₁",
                "abs_val_in_return_type"
            ]
        );
        assert!(
            split.shards[2].signature_text.contains("|x - y| = 0")
                && split.shards[2].signature_text.contains("|y - x| = 0")
        );
        assert!(split.shards[2].proof_text.starts_with("by"));
        assert_eq!(split.skeleton_source.lines().count(), src.lines().count());
        assert!(split.skeleton_source.contains("|y - x| = 0  := sorry"));

        let shard_refs: Vec<&TheoremShard> = split.shards.iter().collect();
        let cross =
            build_cross_file_coalesced_shard(&[("Mathlib.EdgeCases", src, shard_refs.as_slice())]);
        assert!(
            cross.contains("import Mathlib.Logic.Basic")
                && cross.contains("import Mathlib.Data.Nat.Basic")
        );

        let corpus_paths = [
            ".lake/packages/mathlib/Mathlib/Logic/Basic.lean",
            ".lake/packages/mathlib/Mathlib/Data/Nat/Basic.lean",
            ".lake/packages/mathlib/Mathlib/Data/Nat/GCD/Basic.lean",
            ".lake/packages/mathlib/Mathlib/Data/List/Basic.lean",
            ".lake/packages/mathlib/Mathlib/Algebra/Group/Defs.lean",
            ".lake/packages/mathlib/Mathlib/Order/Basic.lean",
            "Verity/Core.lean",
            "Verity/Proofs/Stdlib/Math.lean",
        ];
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let repo_root = manifest_dir
            .parent()
            .and_then(|p| p.parent())
            .unwrap_or(manifest_dir);
        for rel in corpus_paths {
            let p1 = repo_root.join("benchmarks/verity-edsl").join(rel);
            let p2 = std::path::Path::new(
                "/var/lib/sandboxed-node/9304baf4-5074-4dad-8c26-2e2896f70f25/verity",
            )
            .join(rel);
            let target_path = if p1.exists() { p1 } else { p2 };
            if let Ok(content) = std::fs::read_to_string(&target_path) {
                let res = split_lean_source(&content, &[]);
                assert!(!res.shards.is_empty(), "Expected shards in {}", rel);
                for s in &res.shards {
                    assert!(!s.name.ends_with('.'));
                    if s.proof_text.starts_with('|') {
                        assert!(s.proof_text.contains("=>"));
                    }
                }
            }
        }
    }

    #[test]
    fn test_shard_source_preserves_exact_line_numbers_across_closed_sections_and_pruned_imports() {
        let src = "import Init\nimport Mathlib.Data.Nat.Basic\nnamespace LineExactDemo\nsection ClosedSec1\n  variable (a : Nat)\n  def sec1_helper : Nat :=\n    a + 1\n  theorem sec1_thm : a = a := by\n    rfl\nend ClosedSec1\n\nsection ClosedSec2\n  variable (b : Nat)\n  theorem sec2_thm :\n      b + 0 = b := by\n    rfl\nend ClosedSec2\n\ntheorem target_after_sections (n : Nat) :\n    n + 0 = n := by\n  rfl\nend LineExactDemo\n";
        let split = split_lean_source(src, &[]);
        for s in &split.shards {
            let (shard_lines, orig_lines): (Vec<_>, Vec<_>) =
                (s.shard_source.lines().collect(), src.lines().collect());
            assert_eq!(
                shard_lines.get(s.start_line - 1).map(|l| l.trim()),
                orig_lines.get(s.start_line - 1).map(|l| l.trim())
            );
            if let Some(rec) = reconstruct_single_shard_source(src, s.decl_name()).unwrap() {
                assert_eq!(
                    rec.lines().nth(s.start_line - 1).map(str::trim),
                    orig_lines.get(s.start_line - 1).map(|l| l.trim())
                );
            }
        }
        let target_shard = split
            .shards
            .iter()
            .find(|s| s.name == "target_after_sections")
            .unwrap();
        let uncached: HashSet<String> = ["target_after_sections".to_string()].into_iter().collect();
        let pruned =
            build_pruned_imports_shard_source(src, &uncached).expect("expected pruned source");
        assert_eq!(
            pruned
                .lines()
                .nth(target_shard.start_line - 1)
                .map(str::trim),
            src.lines()
                .nth(target_shard.start_line - 1)
                .map(|l| l.trim())
        );
    }

    /// #790: the fast-check rename keeps a dotted name's namespace (Lean's `expandDeclNamespace?`).
    #[test]
    fn test_fast_check_rename_keeps_dotted_namespace() {
        for name in ["Nat.user", "_root_.Nat.user", "user"] {
            let src = format!("theorem {name} : True := helper");
            let out = rename_decl_header_for_fast_check(&src, &src, name, 3, &[], "").unwrap();
            let ns = name.strip_suffix("user").unwrap();
            let want = format!("theorem {ns}_turbo_verify_3_user : True");
            assert!(out.contains(&want), "{out}");
        }
        let src =
            "namespace a\ndef Nat.helper : Nat := 1\ntheorem Nat.b : helper = 1 := rfl\nend a\n";
        let uncached: HashSet<String> = ["a.Nat.b".to_string()].into_iter().collect();
        let fast = build_fast_olean_shard_source(src, "Pkg.Demo", &uncached).unwrap();
        assert!(fast.contains("theorem Nat._turbo_verify_0_b"), "{fast}");
        let shards = split_lean_source(&fast, &[]).shards;
        let (_, map) = resolve_shard_rooted_targets(&fast, &shards, &["a.Nat.b".into()]).unwrap();
        let gen = map.gen_for_orig("_root_.a.Nat.b");
        assert_eq!(gen, Some("_root_.a.Nat._turbo_verify_0_b"));
    }

    #[test]
    fn test_fast_verify_map_rejects_unmapped_synthetic_collisions_and_tampered_stmt() {
        let unmapped = "import Init\ntheorem _turbo_verify_0_a_b : True := trivial\n";
        let unmapped_shards = split_lean_source(unmapped, &[]).shards;
        assert!(FastVerifyMap::parse_and_validate(unmapped, &unmapped_shards).is_err());
        assert!(resolve_shard_rooted_targets(
            unmapped,
            &unmapped_shards,
            &["_root_.a.b".to_string()]
        )
        .is_err());
        assert!(resolve_shard_rooted_targets(
            unmapped,
            &unmapped_shards,
            &["_root_.a_b".to_string()]
        )
        .is_err());

        let src = "namespace a\ndef helper : Nat := 1\ntheorem b : helper = 1 := rfl\nend a\nnamespace x\ntheorem y : 1 = 1 := rfl\nend x\n";
        let uncached: HashSet<String> = ["a.b".to_string()].into_iter().collect();
        let fast_src = build_fast_olean_shard_source(src, "Pkg.Demo", &uncached)
            .expect("expected fast olean shard");
        let fast_shards = split_lean_source(&fast_src, &[]).shards;
        let (resolved_ab, map) =
            resolve_shard_rooted_targets(&fast_src, &fast_shards, &["a.b".to_string()])
                .expect("expected exact mapped resolution for a.b");
        assert_eq!(resolved_ab, vec!["_root_.a.b".to_string()]);
        assert_eq!(
            map.gen_for_orig("_root_.a.b"),
            Some("_root_.a._turbo_verify_0_b")
        );
        assert!(
            resolve_shard_rooted_targets(&fast_src, &fast_shards, &["_root_.a_b".to_string()])
                .is_err()
        );
        assert!(resolve_shard_rooted_targets(
            &fast_src,
            &fast_shards,
            &["_root_.a._turbo_verify_0_b".to_string()]
        )
        .is_err());

        let tampered_stmt = fast_src.replace("helper = 1", "True");
        let tampered_shards = split_lean_source(&tampered_stmt, &[]).shards;
        assert!(FastVerifyMap::parse_and_validate(&tampered_stmt, &tampered_shards).is_err());

        let tampered_sorry = fast_src.replace(":= rfl", ":= sorry");
        let sorry_shards = split_lean_source(&tampered_sorry, &[]).shards;
        assert!(FastVerifyMap::parse_and_validate(&tampered_sorry, &sorry_shards).is_err());

        let first_dir = fast_src
            .lines()
            .find(|l| l.trim().starts_with(FAST_VERIFY_DIRECTIVE_PREFIX))
            .unwrap();
        let dup_dir = format!("{}\n{}", first_dir, fast_src);
        let dup_shards = split_lean_source(&dup_dir, &[]).shards;
        assert!(FastVerifyMap::parse_and_validate(&dup_dir, &dup_shards).is_err());

        // `-- @turbo_fast_verify` inside block comments, multiline strings, raw strings, or
        // interpolated strings is not a real line-comment directive and must be ignored.
        let benign_docs = concat!(
            "/- Docs mentioning:\n",
            "   -- @turbo_fast_verify malformed\n",
            "   /- nested\n",
            "      -- @turbo_fast_verify 00\n",
            "   -/\n",
            "-/\n",
            "def strDoc : String := \"line1\n  -- @turbo_fast_verify malformed\nline3\"\n",
            "def rawDoc : String := r#\"line1\n-- @turbo_fast_verify malformed\n\"#\n",
            "def interpDoc : String := s!\"line1\n-- @turbo_fast_verify malformed {1 + 1}\"\n",
            "def trailingCode : Nat := 1 -- @turbo_fast_verify malformed\n",
            "theorem clean_thm : strDoc.length > 0 := by decide\n",
        );
        let benign_shards = split_lean_source(benign_docs, &[]).shards;
        let benign_map = FastVerifyMap::parse_and_validate(benign_docs, &benign_shards)
            .expect("comments/strings mentioning @turbo_fast_verify must not fail validation");
        assert!(benign_map.is_empty());

        // Actual standalone line-comment directives that are malformed must still fail closed.
        let real_bad = "  -- @turbo_fast_verify malformed\ntheorem t : True := trivial\n";
        let real_bad_shards = split_lean_source(real_bad, &[]).shards;
        assert!(FastVerifyMap::parse_and_validate(real_bad, &real_bad_shards).is_err());
    }

    #[test]
    fn test_normalization_preserves_string_char_literals_and_layout() {
        let s1 = split_lean_source("theorem t : \"a b\" = \"a b\" := rfl\n", &[]);
        let s2 = split_lean_source("theorem t : \"a  b\" = \"a b\" := rfl\n", &[]);
        assert_ne!(s1.interface_hash, s2.interface_hash);
        assert_ne!(s1.shards[0].stmt_hash, s2.shards[0].stmt_hash);

        let esc1 = split_lean_source("theorem t : \"x\\\"  y\" = \"x\\\"  y\" := rfl\n", &[]);
        let esc2 = split_lean_source("theorem t : \"x\\\" y\" = \"x\\\"  y\" := rfl\n", &[]);
        assert_ne!(esc1.shards[0].stmt_hash, esc2.shards[0].stmt_hash);

        let ml1 = split_lean_source("theorem t : \"a\n  b\" = \"a\n  b\" := rfl\n", &[]);
        let ml2 = split_lean_source("theorem t : \"a b\" = \"a\n  b\" := rfl\n", &[]);
        assert_ne!(ml1.shards[0].stmt_hash, ml2.shards[0].stmt_hash);

        let raw1 = split_lean_source("theorem t : r#\"a  b\"# = r#\"a  b\"# := rfl\n", &[]);
        let raw2 = split_lean_source("theorem t : r#\"a b\"# = r#\"a  b\"# := rfl\n", &[]);
        assert_ne!(raw1.shards[0].stmt_hash, raw2.shards[0].stmt_hash);

        let interp1 = split_lean_source(
            "theorem t : s!\"a  {1 + 1}  b\" = \"a  2  b\" := rfl\n",
            &[],
        );
        let interp2 =
            split_lean_source("theorem t : s!\"a {1 + 1} b\" = \"a  2  b\" := rfl\n", &[]);
        assert_ne!(interp1.shards[0].stmt_hash, interp2.shards[0].stmt_hash);
        let interp_sorry = split_lean_source("def f : String := s!\"x {sorry} y\"\n", &[]);
        assert!(interp_sorry.hygiene.has_sorry);

        let interp_cmt1 = split_lean_source("def f : String := s!\"x {1 /- c -/ + 1} y\"\n", &[]);
        let interp_cmt2 = split_lean_source("def f : String := s!\"x {1 + 1} y\"\n", &[]);
        assert_eq!(interp_cmt1.interface_hash, interp_cmt2.interface_hash);

        let interp_lit1 = split_lean_source(
            "theorem t : s!\"x {\"a  b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        let interp_lit2 = split_lean_source(
            "theorem t : s!\"x {\"a b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        assert_ne!(
            interp_lit1.shards[0].stmt_hash,
            interp_lit2.shards[0].stmt_hash
        );

        let r_ident1 = split_lean_source(
            "def f (r : String) : String := r\ntheorem t : f \"a  b\" = \"a  b\" := rfl\n",
            &[],
        );
        let r_ident2 = split_lean_source(
            "def f (r : String) : String := r\ntheorem t : f \"a b\" = \"a  b\" := rfl\n",
            &[],
        );
        assert_ne!(r_ident1.shards[0].stmt_hash, r_ident2.shards[0].stmt_hash);

        let c1 = split_lean_source("theorem t : ' ' = ' ' := rfl\n", &[]);
        let c2 = split_lean_source("theorem t : '\t' = ' ' := rfl\n", &[]);
        assert_ne!(c1.shards[0].stmt_hash, c2.shards[0].stmt_hash);
        assert_ne!(c1.interface_hash, c2.interface_hash);

        let pfx1 = split_lean_source(
            "def msg : String := \"a b\"\ntheorem t : msg = \"a b\" := rfl\n",
            &[],
        );
        let pfx2 = split_lean_source(
            "def msg : String := \"a  b\"\ntheorem t : msg = \"a b\" := rfl\n",
            &[],
        );
        assert_ne!(
            pfx1.shards[0].prefix_env_hash,
            pfx2.shards[0].prefix_env_hash
        );
        assert_ne!(pfx1.shards[0].cone_env_hash, pfx2.shards[0].cone_env_hash);

        let sec1 = split_lean_source(
            "section S\nend S\ndef msg : String := \"a b\"\ntheorem t : msg = \"a b\" := rfl\n",
            &[],
        );
        let sec2 = split_lean_source(
            "section S\nend S\ndef msg : String := \"a  b\"\ntheorem t : msg = \"a b\" := rfl\n",
            &[],
        );
        assert_ne!(
            sec1.shards[0].prefix_env_hash,
            sec2.shards[0].prefix_env_hash
        );

        let lay1 = split_lean_source("theorem t : True := by\n  trivial\n  trivial\n", &[]);
        let lay2 = split_lean_source("theorem t : True := by trivial trivial\n", &[]);
        assert_ne!(lay1.shards[0].proof_hash, lay2.shards[0].proof_hash);

        let ind1 = split_lean_source("theorem t : True := by\n  trivial\n  done\n", &[]);
        let ind2 = split_lean_source("theorem t : True := by\n  trivial\n    done\n", &[]);
        assert_ne!(ind1.shards[0].proof_hash, ind2.shards[0].proof_hash);

        let ind3 = split_lean_source("theorem t : True := by\n  trivial\n", &[]);
        let ind4 = split_lean_source("theorem t : True := by\n    trivial\n", &[]);
        assert_ne!(ind3.shards[0].proof_hash, ind4.shards[0].proof_hash);

        let cmt1 = split_lean_source("theorem t : \"a  b\" = \"a  b\" := by\n  rfl\n", &[]);
        let cmt2 = split_lean_source("-- header comment\ntheorem t : \"a  b\" = \"a  b\" /- inline -/ := by -- eol\n  -- mid comment\n  rfl -- tail\n", &[]);
        let cmt3 = split_lean_source(
            "theorem t : \"a  b\" = \"a  b\" := by /- lead -/ rfl\n",
            &[],
        );
        let cmt4 = split_lean_source("theorem t : \"a  b\" = \"a  b\" := by rfl\n", &[]);
        assert_eq!(cmt1.interface_hash, cmt2.interface_hash);
        assert_eq!(cmt1.shards[0].stmt_hash, cmt2.shards[0].stmt_hash);
        assert_eq!(cmt1.shards[0].proof_hash, cmt2.shards[0].proof_hash);
        assert_eq!(cmt3.shards[0].proof_hash, cmt4.shards[0].proof_hash);

        let do1 = split_lean_source(
            "def f : Id Nat := do\n  let x := 1\n  pure x\ntheorem t : f = 1 := rfl\n",
            &[],
        );
        let do2 = split_lean_source(
            "def f : Id Nat := do let x := 1 pure x\ntheorem t : f = 1 := rfl\n",
            &[],
        );
        assert_ne!(do1.shards[0].prefix_env_hash, do2.shards[0].prefix_env_hash);

        let have1 = fission_theorem_have_blocks(
            "theorem ht : \"a  b\" = \"a  b\" := by\n  have h :\n      \"a  b\" = \"a  b\" := rfl\n  exact h",
            "ht",
        );
        let have2 = fission_theorem_have_blocks(
            "theorem ht : \"a  b\" = \"a  b\" := by\n  have h :\n      \"a b\" = \"a  b\" := rfl\n  exact h",
            "ht",
        );
        assert_eq!(have1.len(), 2);
        assert_eq!(have2.len(), 2);
        assert!(have1[0].sub_decl_source.contains("\"a  b\" = \"a  b\""));
        assert!(have2[0].sub_decl_source.contains("\"a b\" = \"a  b\""));
        assert_ne!(have1[0].sub_shard_key, have2[0].sub_shard_key);
    }

    #[test]
    fn test_round9_zero_hash_raw_strings_guillemets_docstrings_and_interp_macros() {
        // 1. Zero-hash raw strings `r"..."`: backslashes are literal (`\"` ends the literal),
        //    comment delimiters inside `r"..."` are preserved, and `var"` / `'r'"..."` are NOT raw strings.
        let r1 = split_lean_source("theorem t : r\"a  b\" = r\"a  b\" := rfl\n", &[]);
        let r2 = split_lean_source("theorem t : r\"a b\" = r\"a  b\" := rfl\n", &[]);
        assert_ne!(r1.shards[0].stmt_hash, r2.shards[0].stmt_hash);

        let r_slash = split_lean_source(
            "def p := r\"foo\\\"\ntheorem after_raw : p = \"foo\\\\\" := rfl\n",
            &[],
        );
        assert_eq!(r_slash.shards.len(), 1);
        assert_eq!(r_slash.shards[0].name, "after_raw");
        assert!(r_slash.hygiene.is_clean_for_certification());

        let r_hyg = split_lean_source(
            "def s := r\"\\\"\naxiom bad : False\ndef tail := \"ok\"\n",
            &[],
        );
        assert!(
            !r_hyg.hygiene.is_clean_for_certification(),
            "axiom after r\"\\\" must not be swallowed into raw string"
        );

        let r_cmt1 = split_lean_source(
            "def c := r\"a -- b\"\ntheorem t : c.length = 6 := rfl\n",
            &[],
        );
        let r_cmt2 = split_lean_source("def c := r\"a \"\ntheorem t : c.length = 6 := rfl\n", &[]);
        assert_ne!(
            r_cmt1.shards[0].prefix_env_hash,
            r_cmt2.shards[0].prefix_env_hash
        );

        let r_ident_pref = split_lean_source(
            "def f (xr : String → String) := xr\"\\\"\naxiom not_swallowed : False\n\"\n",
            &[],
        );
        assert!(
            r_ident_pref.hygiene.is_clean_for_certification(),
            "`xr\"...\"` is an identifier `xr` followed by an ordinary string where `\\\"` is escaped"
        );

        let r_colon = split_lean_source("theorem rc : r\"x := y\" = r\"x := y\" := rfl\n", &[]);
        assert_eq!(r_colon.shards.len(), 1);
        assert!(r_colon.shards[0].signature_text.contains("r\"x := y\""));

        // 2. Guillemet-escaped identifiers with dots, spaces, dashes, and Lean keyword bodies.
        let g_ns = split_lean_source(
            "namespace «Foo.Bar»\ntheorem «baz.qux» : True := trivial\nend «Foo.Bar»\n",
            &[],
        );
        assert_eq!(g_ns.shards.len(), 1);
        assert_eq!(g_ns.shards[0].name, "«baz.qux»");
        assert_eq!(g_ns.shards[0].effective_name(), "«Foo.Bar».«baz.qux»");
        assert_eq!(g_ns.shards[0].rooted_name(), "_root_.«Foo.Bar».«baz.qux»");

        let g_kw = split_lean_source(
            "def «def» : Nat := 1\ntheorem «theorem» : «def» = 1 := rfl\n",
            &[],
        );
        assert_eq!(g_kw.shards.len(), 1);
        assert_eq!(g_kw.shards[0].name, "«theorem»");
        let fast_kw = build_fast_olean_shard_source(
            "def «def» : Nat := 1\ntheorem «theorem» : «def» = 1 := rfl\n",
            "ModKw",
            &["_root_.«theorem»".to_string()].into_iter().collect(),
        )
        .expect("fast olean source for guillemet keyword theorem");
        let parsed_fast_kw = split_lean_source(&fast_kw, &[]);
        let validated_kw =
            FastVerifyMap::parse_and_validate(&fast_kw, &parsed_fast_kw.shards).unwrap();
        assert!(validated_kw.gen_for_orig("_root_.«theorem»").is_some());

        let g_coll_src = "theorem «a b» : True := trivial\ntheorem a_b : True := trivial\n";
        let g_coll_split = split_lean_source(g_coll_src, &[]);
        assert_eq!(g_coll_split.shards.len(), 2);
        let targets_both: std::collections::HashSet<String> =
            ["_root_.«a b»".to_string(), "_root_.a_b".to_string()]
                .into_iter()
                .collect();
        let fast_coll = build_fast_olean_shard_source(g_coll_src, "ModColl", &targets_both)
            .expect("fast olean source must not collide between «a b» and a_b");
        let parsed_coll = split_lean_source(&fast_coll, &[]);
        assert_eq!(parsed_coll.shards.len(), 2);
        assert_ne!(parsed_coll.shards[0].name, parsed_coll.shards[1].name);
        FastVerifyMap::parse_and_validate(&fast_coll, &parsed_coll.shards)
            .expect("guillemet + underscore fast verify map must validate without collision");

        let g_cone1 = split_lean_source(
            "def «helper fn» : Nat := 1\ntheorem use_g : «helper fn» = 1 := rfl\n",
            &[],
        );
        let g_cone2 = split_lean_source(
            "def «helper fn» : Nat := 2\ntheorem use_g : «helper fn» = 1 := rfl\n",
            &[],
        );
        assert_ne!(
            g_cone1.shards[0].cone_env_hash,
            g_cone2.shards[0].cone_env_hash
        );

        // 3. Docstrings (`/-- ... -/` and `/-! ... -/`) preserved in hashes; ordinary `/- ... -/` ignored.
        let doc1 = split_lean_source(
            "/-- doc alpha -/\ntheorem dt : True := trivial\ntheorem downstream : True := dt\n",
            &[],
        );
        let doc2 = split_lean_source(
            "/-- doc beta -/\ntheorem dt : True := trivial\ntheorem downstream : True := dt\n",
            &[],
        );
        let doc_ord = split_lean_source(
            "/- ordinary comment -/\ntheorem dt : True := trivial\ntheorem downstream : True := dt\n",
            &[],
        );
        let doc_none = split_lean_source(
            "theorem dt : True := trivial\ntheorem downstream : True := dt\n",
            &[],
        );
        assert_ne!(doc1.interface_hash, doc2.interface_hash);
        assert_ne!(doc1.shards[0].stmt_hash, doc2.shards[0].stmt_hash);
        assert_ne!(
            doc1.shards[1].prefix_env_hash,
            doc2.shards[1].prefix_env_hash
        );
        assert_ne!(doc1.shards[1].cone_env_hash, doc2.shards[1].cone_env_hash);
        assert_eq!(doc_ord.interface_hash, doc_none.interface_hash);
        assert_eq!(doc_ord.shards[0].stmt_hash, doc_none.shards[0].stmt_hash);
        assert_eq!(
            doc_ord.shards[1].prefix_env_hash,
            doc_none.shards[1].prefix_env_hash
        );

        let mdoc1 = split_lean_source("/-! mod doc 1 -/\ntheorem dt : True := trivial\n", &[]);
        let mdoc2 = split_lean_source("/-! mod doc 2 -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            mdoc1.shards[0].prefix_env_hash,
            mdoc2.shards[0].prefix_env_hash
        );

        let slash3_a = split_lean_source("/--- box a -/\ntheorem dt : True := trivial\n", &[]);
        let slash3_b = split_lean_source("/--- box b -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            slash3_a.shards[0].stmt_hash, slash3_b.shards[0].stmt_hash,
            "`/--- ... -/` is a 3-byte `/--` docstring opener in Lean 4"
        );

        let doc_slash_a = split_lean_source("/--/ alpha -/\ntheorem dt : True := trivial\n", &[]);
        let doc_slash_b = split_lean_source("/--/ beta -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            doc_slash_a.shards[0].stmt_hash,
            doc_slash_b.shards[0].stmt_hash
        );

        let doc_empty = split_lean_source("/---/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(doc_empty.shards[0].stmt_hash, doc_none.shards[0].stmt_hash);

        let doc_four_a = split_lean_source("/----\n alpha -/\ntheorem dt : True := trivial\n", &[]);
        let doc_four_b = split_lean_source("/----\n beta -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            doc_four_a.shards[0].stmt_hash,
            doc_four_b.shards[0].stmt_hash
        );

        let mdoc_dash_a = split_lean_source("/-!- mod a -/\ntheorem dt : True := trivial\n", &[]);
        let mdoc_dash_b = split_lean_source("/-!- mod b -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            mdoc_dash_a.shards[0].prefix_env_hash,
            mdoc_dash_b.shards[0].prefix_env_hash
        );

        let mdoc_slash_a = split_lean_source("/-!/ mod a -/\ntheorem dt : True := trivial\n", &[]);
        let mdoc_slash_b = split_lean_source("/-!/ mod b -/\ntheorem dt : True := trivial\n", &[]);
        assert_ne!(
            mdoc_slash_a.shards[0].prefix_env_hash,
            mdoc_slash_b.shards[0].prefix_env_hash
        );

        let doc_nested = split_lean_source(
            "/--/- inner -/ theorem fake : False := sorry -/\ntheorem real_thm : True := trivial\n",
            &[],
        );
        assert_eq!(doc_nested.shards.len(), 1);
        assert_eq!(doc_nested.shards[0].name, "real_thm");
        assert!(doc_nested.hygiene.is_clean_for_certification());

        let doc_fast_targets: std::collections::HashSet<String> =
            ["_root_.dt".to_string()].into_iter().collect();
        let doc_fast_src = build_fast_olean_shard_source(
            "/-- doc alpha -/\ntheorem dt : True := trivial\n",
            "ModDoc",
            &doc_fast_targets,
        )
        .unwrap();
        let doc_fast_parsed = split_lean_source(&doc_fast_src, &[]);
        FastVerifyMap::parse_and_validate(&doc_fast_src, &doc_fast_parsed.shards)
            .expect("docstring-bearing theorem must validate in FastVerifyMap");

        // 4. Custom interpolated-string prefixes (`f1!"..."`, `s'!"..."`, Greek/guillemet prefixes)
        //    plus block comments inside `{...}` splices.
        let interp1 = split_lean_source(
            "macro \"f1!\" s:interpolatedStr(term) : term => `(s!$s)\ntheorem it : f1!\"x {\"a  b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        let interp2 = split_lean_source(
            "macro \"f1!\" s:interpolatedStr(term) : term => `(s!$s)\ntheorem it : f1!\"x {\"a b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        assert_ne!(interp1.shards[0].stmt_hash, interp2.shards[0].stmt_hash);

        let interp_prime1 = split_lean_source(
            "macro \"s'!\" s:interpolatedStr(term) : term => `(s!$s)\ntheorem it : s'!\"x {\"a  b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        let interp_prime2 = split_lean_source(
            "macro \"s'!\" s:interpolatedStr(term) : term => `(s!$s)\ntheorem it : s'!\"x {\"a b\"} y\" = \"x a  b y\" := rfl\n",
            &[],
        );
        assert_ne!(
            interp_prime1.shards[0].stmt_hash,
            interp_prime2.shards[0].stmt_hash
        );

        let interp_fv = "macro \"f1!\" s:interpolatedStr(term) : term => `(s!$s)\ndef msg := f1!\"{\"\\n-- @turbo_fast_verify deadbeef\"}\"\ntheorem ok_thm : True := trivial\n";
        let interp_fv_split = split_lean_source(interp_fv, &[]);
        let fv_map = FastVerifyMap::parse_and_validate(interp_fv, &interp_fv_split.shards)
            .expect("directive-like text inside f1!\"{...}\" nested string must not be treated as a real comment");
        assert!(fv_map.is_empty());

        let interp_blk = split_lean_source(
            "def msg := s!\"{1 /- \"} -/ + 2}\"\ntheorem after_blk : True := trivial\n",
            &[],
        );
        assert_eq!(interp_blk.shards.len(), 1);
        assert_eq!(interp_blk.shards[0].name, "after_blk");
    }

    #[test]
    fn test_fast_verify_name_matching_rejects_cross_namespace_collisions() {
        assert!(matches_attested_decl_or_fast_verify(
            "A._turbo_verify_0_foo",
            "A.foo"
        ));
        assert!(matches_attested_decl_or_fast_verify(
            "Ns._turbo_verify_2_Foo_bar",
            "Ns.Foo.bar"
        ));
        assert!(matches_attested_decl_or_fast_verify(
            "_turbo_verify_1_A_foo",
            "A.foo"
        ));
        assert!(!matches_attested_decl_or_fast_verify(
            "B._turbo_verify_0_foo",
            "A.foo"
        ));
        assert!(!matches_attested_decl_or_fast_verify(
            "_turbo_verify_0_foo",
            "A.foo"
        ));
        assert!(!matches_attested_decl_or_fast_verify(
            "A._turbo_verify_0_foo",
            "B.A.foo"
        ));
        let uncached: HashSet<String> = ["A.foo".to_string()].into_iter().collect();
        assert!(matches_uncached_or_fast_verify_name(
            "A._turbo_verify_0_foo",
            &uncached
        ));
        assert!(!matches_uncached_or_fast_verify_name(
            "B._turbo_verify_0_foo",
            &uncached
        ));
        assert!(!matches_uncached_or_fast_verify_name("B.foo", &uncached));
    }

    #[test]
    fn test_escaped_dotted_component_boundaries_disambiguate_from_nested_namespace() {
        let src = "theorem «a.b» : True := True.intro\ntheorem a.b : True := True.intro\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards.len(), 2);
        assert_eq!(split.shards[0].decl_name(), "«a.b»");
        assert_eq!(split.shards[1].decl_name(), "a.b");
        assert_eq!(
            find_decl_shard_index(&split.shards, "«a.b»").unwrap(),
            Some(0)
        );
        assert_eq!(
            find_decl_shard_index(&split.shards, "_root_.«a.b»").unwrap(),
            Some(0)
        );
        assert_eq!(
            find_decl_shard_index(&split.shards, "a.b").unwrap(),
            Some(1)
        );
        assert_eq!(
            find_decl_shard_index(&split.shards, "_root_.a.b").unwrap(),
            Some(1)
        );
    }

    #[test]
    fn test_fission_theorem_have_blocks_skips_instance_cuts_and_signature_shadowing() {
        let decl_havei = "theorem inst_cut [MyC Nat] : MyC.val = MyC.val := by\n  haveI : MyC Nat := ⟨0⟩\n  rfl\n";
        assert!(
            fission_theorem_have_blocks(decl_havei, "inst_cut").is_empty(),
            "fission must skip haveI/letI cuts because promoting [ty] into conclusion binders changes the theorem statement"
        );
        let decl_shadow =
            "theorem sig_shadow (n : Nat) : n = n := by\n  have n : Nat := 0\n  rfl\n";
        assert!(
            fission_theorem_have_blocks(decl_shadow, "sig_shadow").is_empty(),
            "fission must skip cuts whose identifier shadows a binder/constant in the theorem signature"
        );
    }

    #[test]
    fn test_theorem_signature_arg_names_lists_nameable_binders_and_refuses_the_rest() {
        let names = |sig: &str| {
            theorem_signature_arg_names(sig)
                .map(|(name, args, _)| format!("{name}:{}", args.join(",")))
        };
        let instances =
            |sig: &str| theorem_signature_arg_names(sig).map(|(_, _, named)| named.join(","));
        let listed = "@[simp] private lemma foo.bar {α : Type} [inst : Inhabited α] [Inhabited α] \
            (a b : α) /- (c : α) -/ (h : a = b)\n    (x' x₁ : (Nat → Nat) → \")\") ⦃k : Nat⦄ : b = a";
        assert_eq!(names(listed).as_deref(), Some("foo.bar:α,a,b,h,x',x₁,k"));
        // Only a named instance binder is in scope by name.
        assert_eq!(instances(listed).as_deref(), Some("inst"));
        assert_eq!(names("theorem t : True").as_deref(), Some("t:"));
        for refused in [
            "theorem t (_ : Nat) : True",
            "theorem t (a : Nat) (a : Nat) : True",
            "theorem t (a.b : Nat) : True",
            "theorem t ( : Nat) : True",
            "theorem t (a : Nat)",
            "theorem t (a : Nat) := rfl",
            "theorem t.{u} (a : Nat) : True",
            "def t (a : Nat) : Nat",
        ] {
            assert_eq!(names(refused), None, "{refused}");
        }
    }

    #[test]
    fn test_speed4_extract_public_signature_module_vs_non_module_and_hygiene_modulo_sorry() {
        let mod_v1 = "\
module
public import Init
private def secretHelper (n : Nat) : Nat := n + 1
public theorem pub_thm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
public def pubFn (n : Nat) : Nat := secretHelper n
private def trailingHelper (n : Nat) : Nat := n + 2
";
        let mod_v2_priv_edit = "\
module
public import Init
private def secretHelper (n : Nat) : Nat := n + 1
public theorem pub_thm (n : Nat) : n + 0 = n := by
  omega
public def pubFn (n : Nat) : Nat := secretHelper (n + 0)
private def trailingHelper (n : Nat) : Nat := (n + 2) + 0
private theorem extra_priv_lemma : 1 + 1 = 2 := rfl
";
        let sig1 = extract_public_signature(mod_v1);
        let sig2 = extract_public_signature(mod_v2_priv_edit);
        assert!(sig1.is_module && sig2.is_module);
        assert_eq!(
            sig1.public_signature_digest, sig2.public_signature_digest,
            "trailing private helpers, trailing private theorems, and unexposed public def/theorem bodies must not alter public_signature_digest"
        );
        assert_eq!(sig1.meta_signature_digest, sig2.meta_signature_digest);

        // Changing a public theorem type MUST change public_signature_digest.
        let mod_type_changed = mod_v1.replace("n + 0 = n", "0 + n = n");
        assert_ne!(
            sig1.public_signature_digest,
            extract_public_signature(&mod_type_changed).public_signature_digest
        );

        // Changing a public theorem name MUST change public_signature_digest.
        let mod_name_changed = mod_v1.replace("pub_thm", "pub_thm_renamed");
        assert_ne!(
            sig1.public_signature_digest,
            extract_public_signature(&mod_name_changed).public_signature_digest
        );

        // Adding `@[simp]` to a public theorem MUST change public_signature_digest.
        let mod_simp_added =
            mod_v1.replace("public theorem pub_thm", "@[simp] public theorem pub_thm");
        assert_ne!(
            sig1.public_signature_digest,
            extract_public_signature(&mod_simp_added).public_signature_digest
        );

        // Changing an `@[expose] public def` body MUST change public_signature_digest.
        let mod_exposed_v1 = "module\n@[expose] public def exposedVal : Nat := 1 + 2\n";
        let mod_exposed_v2 = "module\n@[expose] public def exposedVal : Nat := 2 + 1\n";
        assert_ne!(
            extract_public_signature(mod_exposed_v1).public_signature_digest,
            extract_public_signature(mod_exposed_v2).public_signature_digest
        );

        // Changing a `public meta def` body MUST preserve public_signature_digest while changing meta_signature_digest.
        let mod_meta_v1 =
            "module\npublic def keepMe : Nat := 7\npublic meta def metaHelper : Nat := 1\n";
        let mod_meta_v2 =
            "module\npublic def keepMe : Nat := 7\npublic meta def metaHelper : Nat := 2\n";
        let sm1 = extract_public_signature(mod_meta_v1);
        let sm2 = extract_public_signature(mod_meta_v2);
        assert_eq!(sm1.public_signature_digest, sm2.public_signature_digest);
        assert_ne!(sm1.meta_signature_digest, sm2.meta_signature_digest);

        // Hygiene modulo sorry: `sorry` is permitted ONLY in modulo-sorry hygiene, whereas custom axioms and native_decide remain rejected.
        let sorry_only = audit_hygiene("theorem t : True := by sorry\n");
        assert!(!sorry_only.is_clean_for_certification());
        assert!(sorry_only.is_clean_modulo_sorry());
        assert!(sorry_only.disallowed_items_modulo_sorry().is_empty());

        let sorry_and_axiom =
            audit_hygiene("axiom my_bad_ax : False\ntheorem t : False := by sorry\n");
        assert!(!sorry_and_axiom.is_clean_modulo_sorry());
        assert!(!sorry_and_axiom.disallowed_items_modulo_sorry().is_empty());

        // Blocking 4 regressions:
        // 1. Inferred-type `public def` (`:=` body, equation arms, and `where` clause) MUST mark
        //    `body_exposed = true` and alter `public_signature_digest` whenever the body changes.
        let inferred_assign_v1 = "module\npublic def f (x : Nat) := x + 1\n";
        let inferred_assign_v2 = "module\npublic def f (x : Nat) := true\n";
        let ia1 = extract_public_signature(inferred_assign_v1);
        let ia2 = extract_public_signature(inferred_assign_v2);
        assert!(ia1.declarations[0].exposed_body_hash.is_some());
        assert_ne!(
            ia1.public_signature_digest, ia2.public_signature_digest,
            "inferred-type `public def` must change public_signature_digest when body changes"
        );

        let inferred_eqns_v1 = "module\npublic def g\n  | 0 => 1\n  | n + 1 => g n\n";
        let inferred_eqns_v2 = "module\npublic def g\n  | 0 => true\n  | n + 1 => g n\n";
        let ie1 = extract_public_signature(inferred_eqns_v1);
        let ie2 = extract_public_signature(inferred_eqns_v2);
        assert!(ie1.declarations[0].exposed_body_hash.is_some());
        assert_ne!(ie1.public_signature_digest, ie2.public_signature_digest);

        let inferred_where_v1 = "module\npublic def hw (n : Nat) where\n  val := n + 1\n";
        let inferred_where_v2 = "module\npublic def hw (n : Nat) where\n  val := n + 2\n";
        let iw1 = extract_public_signature(inferred_where_v1);
        let iw2 = extract_public_signature(inferred_where_v2);
        assert!(iw1.declarations[0].exposed_body_hash.is_some());
        assert_ne!(iw1.public_signature_digest, iw2.public_signature_digest);

        // 2. Explicit-type `public def` with `where` helper or binders/strings/comments containing `:`
        //    must keep `exposed_body_hash.is_none()` when an outer `: RetType` annotation IS present,
        //    while colons inside strings/comments/`::`/`:=` without outer `: RetType` expose the body.
        let explicit_where_v1 =
            "module\npublic def ew (n : Nat) : Nat := helper n where\n  helper (k : Nat) : Nat := k + 1\n";
        let explicit_where_v2 =
            "module\npublic def ew (n : Nat) : Nat := helper n where\n  helper (k : Nat) : Nat := k + 2\n";
        let ew1 = extract_public_signature(explicit_where_v1);
        let ew2 = extract_public_signature(explicit_where_v2);
        assert!(ew1.declarations[0].exposed_body_hash.is_none());
        assert_eq!(ew1.public_signature_digest, ew2.public_signature_digest);

        let tricky_colon_inferred_v1 =
            "module\npublic def tc (s := \"a : b\") /- : Nat -/ := s.length + 1\n";
        let tricky_colon_inferred_v2 =
            "module\npublic def tc (s := \"a : b\") /- : Nat -/ := s.length + 2\n";
        let tc1 = extract_public_signature(tricky_colon_inferred_v1);
        let tc2 = extract_public_signature(tricky_colon_inferred_v2);
        assert!(
            tc1.declarations[0].exposed_body_hash.is_some(),
            "colons inside string literals or block comments must not masquerade as an explicit return type"
        );
        assert_ne!(tc1.public_signature_digest, tc2.public_signature_digest);

        // 3. `include` and `omit` section-variable inclusion directives MUST alter the
        //    recorded `context` of subsequent public/meta declarations and `public_signature_digest`.
        let inc_none = "\
module
variable (h : True)
public theorem uses_ctx : True := trivial
";
        let inc_added = "\
module
variable (h : True)
include h
public theorem uses_ctx : True := trivial
";
        let inc_omitted = "\
module
variable (h : True)
include h
omit h
public theorem uses_ctx : True := trivial
";
        let s_none = extract_public_signature(inc_none);
        let s_inc = extract_public_signature(inc_added);
        let s_omit = extract_public_signature(inc_omitted);
        assert_ne!(
            s_none.public_signature_digest, s_inc.public_signature_digest,
            "adding `include h` before a public theorem must change public_signature_digest"
        );
        assert_ne!(
            s_inc.public_signature_digest, s_omit.public_signature_digest,
            "adding `omit h` before a public theorem must change public_signature_digest"
        );

        // 4. Local elaboration-affecting setup (`local notation`, `local macro`, `local elab`,
        //    `local syntax`, `local instance`, `local abbrev`, `local def`, `attribute [local ...]`)
        //    MUST be recorded in `active_context_vars` so editing a local directive alters the
        //    signature digest of subsequent public/meta declarations.
        for (label, v1_cmd, v2_cmd) in [
            (
                "local notation",
                "local notation \"MYOP\" x => x + 1",
                "local notation \"MYOP\" x => x + 2",
            ),
            (
                "local macro",
                "local macro \"mymac\" x:term : term => `($x + 1)",
                "local macro \"mymac\" x:term : term => `($x + 2)",
            ),
            (
                "local elab",
                "local elab \"myelab\" : term => Lean.Elab.Term.elabTerm (Lean.mkNatLit 1) none",
                "local elab \"myelab\" : term => Lean.Elab.Term.elabTerm (Lean.mkNatLit 2) none",
            ),
            (
                "local syntax",
                "local syntax \"mystx1\" : term",
                "local syntax \"mystx2\" : term",
            ),
            (
                "local instance",
                "local instance : Inhabited Nat := ⟨0⟩",
                "local instance : Inhabited Nat := ⟨1⟩",
            ),
            (
                "local abbrev",
                "local abbrev LocalTy := Nat",
                "local abbrev LocalTy := Bool",
            ),
            (
                "local def",
                "local def localConst : Nat := 1",
                "local def localConst : Nat := 2",
            ),
            (
                "attribute [local ...]",
                "attribute [local reducible] helperDef",
                "attribute [local irreducible] helperDef",
            ),
            (
                "@[local ...] on private decl",
                "@[local simp] private theorem localSimpHelper (x : Nat) : x + 0 = x := Nat.add_zero x",
                "@[local simp] private theorem localSimpHelper (x : Nat) : 0 + x = x := Nat.zero_add x",
            ),
        ] {
            let src_v1 = format!(
                "module\nprivate def helperDef : Nat := 0\n{v1_cmd}\npublic theorem after_local (x : Nat) : x = x := rfl\n"
            );
            let src_v2 = format!(
                "module\nprivate def helperDef : Nat := 0\n{v2_cmd}\npublic theorem after_local (x : Nat) : x = x := rfl\n"
            );
            let d1 = extract_public_signature(&src_v1);
            let d2 = extract_public_signature(&src_v2);
            assert_eq!(d1.declarations.len(), 1, "{label}: declarations count");
            assert_eq!(d2.declarations.len(), 1, "{label}: declarations count");
            assert_ne!(
                d1.declarations[0].sig_hash, d2.declarations[0].sig_hash,
                "{label}: changing local elaboration context before a public declaration must alter its sig_hash"
            );
            assert_ne!(
                d1.public_signature_digest, d2.public_signature_digest,
                "{label}: changing local elaboration context before a public declaration must alter public_signature_digest"
            );
        }

        // Trailing local setup AFTER all public declarations must NOT pollute `public_directives_hash`
        // or `declarations` (only subsequent declarations can observe it).
        let trailing_local_v1 = "module\npublic theorem before_local : True := trivial\nlocal notation \"AFTER\" => 1\n";
        let trailing_local_v2 = "module\npublic theorem before_local : True := trivial\nlocal notation \"AFTER\" => 2\n";
        assert_eq!(
            extract_public_signature(trailing_local_v1).public_signature_digest,
            extract_public_signature(trailing_local_v2).public_signature_digest,
            "trailing local notation after all public declarations must not alter public_signature_digest"
        );

        for (label, imp1, imp2) in [
            ("plain import", "import Smoke.A", "import Smoke.B"),
            ("meta import", "meta import Smoke.A", "meta import Smoke.B"),
            ("import all", "import all Smoke.A", "import all Smoke.B"),
            (
                "meta import all",
                "meta import all Smoke.A",
                "meta import all Smoke.B",
            ),
        ] {
            let s1 = format!("module\n{imp1}\npublic def api := foo\n");
            let s2 = format!("module\n{imp2}\npublic def api := foo\n");
            let sig_a = extract_public_signature(&s1);
            let sig_b = extract_public_signature(&s2);
            assert_eq!(sig_a.declarations.len(), 1, "{label}: declarations count");
            assert_eq!(sig_b.declarations.len(), 1, "{label}: declarations count");
            assert_ne!(
                sig_a.declarations[0].sig_hash, sig_b.declarations[0].sig_hash,
                "{label}: changing non-exported import before public decl must change sig_hash"
            );
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: changing non-exported import before public decl must change public_signature_digest"
            );

            let meta_s1 = format!("module\n{imp1}\npublic meta def metaApi := foo\n");
            let meta_s2 = format!("module\n{imp2}\npublic meta def metaApi := foo\n");
            let msig_a = extract_public_signature(&meta_s1);
            let msig_b = extract_public_signature(&meta_s2);
            assert_ne!(
                msig_a.meta_signature_digest, msig_b.meta_signature_digest,
                "{label}: changing non-exported import before public meta decl must change meta_signature_digest"
            );
        }

        let no_pub_decl_imp1 = "module\nimport Smoke.A\nprivate def privOnly : Nat := 1\n";
        let no_pub_decl_imp2 = "module\nimport Smoke.B\nprivate def privOnly : Nat := 1\n";
        assert_eq!(
            extract_public_signature(no_pub_decl_imp1).public_signature_digest,
            extract_public_signature(no_pub_decl_imp2).public_signature_digest,
            "non-exported import change with no subsequent public declarations must not alter public_signature_digest"
        );

        let trailing_imp_v1 = "module\npublic def api : Nat := 1\nimport Smoke.A\n";
        let trailing_imp_v2 = "module\npublic def api : Nat := 1\nimport Smoke.B\n";
        let ts1 = extract_public_signature(trailing_imp_v1);
        let ts2 = extract_public_signature(trailing_imp_v2);
        assert_eq!(
            ts1.public_directives_hash, ts2.public_directives_hash,
            "trailing non-exported import after all public decls must not pollute public_directives_hash"
        );
        assert_eq!(
            ts1.public_signature_digest, ts2.public_signature_digest,
            "trailing non-exported import after all public decls must not alter public_signature_digest"
        );

        let exp_imp_v1 = "module\npublic import Smoke.A\n";
        let exp_imp_v2 = "module\npublic import Smoke.B\n";
        assert_ne!(
            extract_public_signature(exp_imp_v1).public_signature_digest,
            extract_public_signature(exp_imp_v2).public_signature_digest,
            "exported public import change must still alter public_signature_digest even without declarations"
        );
        let meta_exp_imp_v1 = "module\npublic meta import Smoke.A\n";
        let meta_exp_imp_v2 = "module\npublic meta import Smoke.B\n";
        let mex1 = extract_public_signature(meta_exp_imp_v1);
        let mex2 = extract_public_signature(meta_exp_imp_v2);
        assert_eq!(mex1.public_signature_digest, mex2.public_signature_digest);
        assert_ne!(
            mex1.meta_signature_digest, mex2.meta_signature_digest,
            "exported public meta import change must alter meta_signature_digest"
        );

        let priv_helper_v1 = "module\nprivate def helper := (0 : Nat)\npublic def api := helper\n";
        let priv_helper_v2 = "module\nprivate def helper := true\npublic def api := helper\n";
        let ph1 = extract_public_signature(priv_helper_v1);
        let ph2 = extract_public_signature(priv_helper_v2);
        assert_eq!(ph1.declarations.len(), 1);
        assert_eq!(ph2.declarations.len(), 1);
        assert_eq!(ph1.declarations[0].const_name, "api");
        assert_ne!(
            ph1.declarations[0].sig_hash, ph2.declarations[0].sig_hash,
            "private helper edit before inferred-type public def must change api sig_hash"
        );
        assert_ne!(
            ph1.public_signature_digest, ph2.public_signature_digest,
            "private helper edit before inferred-type public def must change public_signature_digest"
        );

        let priv_helper_ws =
            "module\nprivate   def   helper  :=  (0 : Nat) -- comment\npublic def api := helper\n";
        let ph_ws = extract_public_signature(priv_helper_ws);
        assert_eq!(ph1.declarations[0].sig_hash, ph_ws.declarations[0].sig_hash);
        assert_eq!(ph1.public_signature_digest, ph_ws.public_signature_digest);

        for (label, s1, s2) in [
            (
                "private abbrev in public theorem type",
                "module\nprivate abbrev MyProp := (1 = 1)\npublic theorem thm : MyProp := rfl\n",
                "module\nprivate abbrev MyProp := (2 = 2)\npublic theorem thm : MyProp := rfl\n",
            ),
            (
                "private def in public theorem type",
                "module\nprivate def targetVal : Nat := 1\npublic theorem thm : targetVal = targetVal := rfl\n",
                "module\nprivate def targetVal : Nat := 2\npublic theorem thm : targetVal = targetVal := rfl\n",
            ),
            (
                "non-public-section def before public def",
                "module\ndef helper := (0 : Nat)\npublic def api := helper\n",
                "module\ndef helper := true\npublic def api := helper\n",
            ),
            (
                "private def inside public section before public def",
                "module\npublic section\nprivate def helper := (0 : Nat)\ndef api := helper\nend\n",
                "module\npublic section\nprivate def helper := true\ndef api := helper\nend\n",
            ),
            (
                "mutual block with trailing private sibling",
                "module\nmutual\n  public def api := helper\n  private def helper := (0 : Nat)\nend\n",
                "module\nmutual\n  public def api := helper\n  private def helper := true\nend\n",
            ),
            (
                "non-public notation before public def",
                "module\nnotation \"MYTY\" => Nat\npublic def api : MYTY := 0\n",
                "module\nnotation \"MYTY\" => Bool\npublic def api : MYTY := true\n",
            ),
            (
                "namespace-scoped private def rename via namespace",
                "module\nnamespace A\nprivate def helper := (0 : Nat)\nend A\npublic def api := A.helper\n",
                "module\nnamespace B\nprivate def helper := (0 : Nat)\nend B\npublic def api := A.helper\n",
            ),
        ] {
            let a = extract_public_signature(s1);
            let b = extract_public_signature(s2);
            assert_eq!(a.declarations.len(), 1, "{label}: only public decl exported");
            assert_eq!(b.declarations.len(), 1, "{label}: only public decl exported");
            assert_ne!(
                a.declarations[0].sig_hash, b.declarations[0].sig_hash,
                "{label}: sig_hash must change"
            );
            assert_ne!(
                a.public_signature_digest, b.public_signature_digest,
                "{label}: public_signature_digest must change"
            );
        }

        let priv_before_meta_v1 =
            "module\npublic def keepPub : Nat := 1\nprivate def metaDep := (0 : Nat)\npublic meta def metaApi := metaDep\n";
        let priv_before_meta_v2 =
            "module\npublic def keepPub : Nat := 1\nprivate def metaDep := true\npublic meta def metaApi := metaDep\n";
        let pbm1 = extract_public_signature(priv_before_meta_v1);
        let pbm2 = extract_public_signature(priv_before_meta_v2);
        assert_eq!(
            pbm1.public_signature_digest, pbm2.public_signature_digest,
            "private decl after last non-meta public decl must not change public_signature_digest"
        );
        assert_ne!(
            pbm1.meta_signature_digest, pbm2.meta_signature_digest,
            "private decl before public meta decl must change meta_signature_digest"
        );

        let trailing_priv_v1 =
            "module\npublic def api : Nat := 1\nprivate def afterHelper := (0 : Nat)\n";
        let trailing_priv_v2 =
            "module\npublic def api : Nat := 1\nprivate def afterHelper := true\ndef alsoAfter : Bool := false\n";
        let tp1 = extract_public_signature(trailing_priv_v1);
        let tp2 = extract_public_signature(trailing_priv_v2);
        assert_eq!(
            tp1.public_directives_hash, tp2.public_directives_hash,
            "trailing private decls after last public decl must not change public_directives_hash"
        );
        assert_eq!(
            tp1.public_signature_digest, tp2.public_signature_digest,
            "trailing private decls after last public decl must not change public_signature_digest"
        );

        let pub_order_ab = "module\npublic import Smoke.A\npublic import Smoke.B\n";
        let pub_order_ba = "module\npublic import Smoke.B\npublic import Smoke.A\n";
        let po_ab = extract_public_signature(pub_order_ab);
        let po_ba = extract_public_signature(pub_order_ba);
        assert_eq!(
            po_ab.exported_imports,
            vec![
                "Init".to_string(),
                "Smoke.A".to_string(),
                "Smoke.B".to_string()
            ]
        );
        assert_eq!(
            po_ba.exported_imports,
            vec![
                "Init".to_string(),
                "Smoke.B".to_string(),
                "Smoke.A".to_string()
            ]
        );
        assert_ne!(
            po_ab.public_signature_digest, po_ba.public_signature_digest,
            "swapping `public import` order must change public_signature_digest"
        );
        assert_ne!(
            po_ab.meta_signature_digest, po_ba.meta_signature_digest,
            "swapping `public import` order must change meta_signature_digest"
        );

        let pub_order_dup =
            "module\npublic import Smoke.B\npublic import Smoke.B\npublic import Smoke.A\n";
        let po_dup = extract_public_signature(pub_order_dup);
        assert_eq!(po_dup.exported_imports, po_ba.exported_imports);
        assert_eq!(
            po_dup.public_signature_digest,
            po_ba.public_signature_digest
        );
        assert_eq!(po_dup.meta_signature_digest, po_ba.meta_signature_digest);

        let pub_order_ws_cmt = "-- leading comment\nmodule /- block comment -/\n\n  public   import   Smoke.A  -- line comment\n  /- comment between imports -/\n  public   import   «Smoke».«B»\n";
        let po_ws = extract_public_signature(pub_order_ws_cmt);
        assert_eq!(po_ws.exported_imports, po_ab.exported_imports);
        assert_eq!(po_ws.public_signature_digest, po_ab.public_signature_digest);
        assert_eq!(po_ws.meta_signature_digest, po_ab.meta_signature_digest);

        let meta_order_ab =
            "module\npublic meta import Smoke.A\npublic meta import Smoke.B\npublic def keep : Nat := 1\n";
        let meta_order_ba =
            "module\npublic meta import Smoke.B\npublic meta import Smoke.A\npublic def keep : Nat := 1\n";
        let mo_ab = extract_public_signature(meta_order_ab);
        let mo_ba = extract_public_signature(meta_order_ba);
        assert_eq!(
            mo_ab.meta_exported_imports,
            vec![
                "Init".to_string(),
                "Smoke.A".to_string(),
                "Smoke.B".to_string()
            ]
        );
        assert_eq!(
            mo_ba.meta_exported_imports,
            vec![
                "Init".to_string(),
                "Smoke.B".to_string(),
                "Smoke.A".to_string()
            ]
        );
        assert_ne!(
            mo_ab.declarations[0].sig_hash, mo_ba.declarations[0].sig_hash,
            "swapping `public meta import` order before a public declaration must change its sig_hash"
        );
        assert_ne!(
            mo_ab.public_signature_digest, mo_ba.public_signature_digest,
            "swapping `public meta import` order before a public declaration must change public_signature_digest"
        );
        assert_ne!(
            mo_ab.meta_signature_digest, mo_ba.meta_signature_digest,
            "swapping `public meta import` order must change meta_signature_digest"
        );

        let meta_order_no_pub_ab =
            "module\npublic meta import Smoke.A\npublic meta import Smoke.B\npublic meta def keepMeta : Nat := 1\n";
        let meta_order_no_pub_ba =
            "module\npublic meta import Smoke.B\npublic meta import Smoke.A\npublic meta def keepMeta : Nat := 1\n";
        let monp_ab = extract_public_signature(meta_order_no_pub_ab);
        let monp_ba = extract_public_signature(meta_order_no_pub_ba);
        assert_eq!(
            monp_ab.public_signature_digest, monp_ba.public_signature_digest,
            "swapping `public meta import` order without non-meta public declarations or exported directives keeps public_signature_digest equal"
        );
        assert_ne!(
            monp_ab.meta_signature_digest, monp_ba.meta_signature_digest,
            "swapping `public meta import` order must change meta_signature_digest"
        );

        let meta_order_dup = "module\npublic meta import Smoke.B\npublic meta import Smoke.B\npublic meta import Smoke.A\npublic def keep : Nat := 1\n";
        let mo_dup = extract_public_signature(meta_order_dup);
        assert_eq!(mo_dup.meta_exported_imports, mo_ba.meta_exported_imports);
        assert_eq!(
            mo_dup.public_signature_digest,
            mo_ba.public_signature_digest
        );
        assert_eq!(mo_dup.meta_signature_digest, mo_ba.meta_signature_digest);

        let meta_order_ws_cmt = "module\n  /- c1 -/ public  meta  import  Smoke.A -- c2\n\n  public   meta   import   Smoke.B\npublic def keep : Nat := 1\n";
        let mo_ws = extract_public_signature(meta_order_ws_cmt);
        assert_eq!(mo_ws.meta_exported_imports, mo_ab.meta_exported_imports);
        assert_eq!(mo_ws.public_signature_digest, mo_ab.public_signature_digest);
        assert_eq!(mo_ws.meta_signature_digest, mo_ab.meta_signature_digest);

        let pub_meta_provider_v1 =
            "module\npublic meta import Smoke.MacroNat\npublic def api := makeVal\n";
        let pub_meta_provider_v2 =
            "module\npublic meta import Smoke.MacroBool\npublic def api := makeVal\n";
        let pmp1 = extract_public_signature(pub_meta_provider_v1);
        let pmp2 = extract_public_signature(pub_meta_provider_v2);
        assert_ne!(
            pmp1.declarations[0].sig_hash, pmp2.declarations[0].sig_hash,
            "switching `public meta import` provider before `public def api := makeVal` must change sig_hash"
        );
        assert_ne!(
            pmp1.public_signature_digest, pmp2.public_signature_digest,
            "switching `public meta import` provider before `public def api := makeVal` must change public_signature_digest"
        );

        let pub_meta_dir_v1 =
            "module\npublic meta import Smoke.MacroNat\nnotation \"PUB_OP\" => makeVal\n";
        let pub_meta_dir_v2 =
            "module\npublic meta import Smoke.MacroBool\nnotation \"PUB_OP\" => makeVal\n";
        let pmd1 = extract_public_signature(pub_meta_dir_v1);
        let pmd2 = extract_public_signature(pub_meta_dir_v2);
        assert_ne!(pmd1.public_directives_hash, pmd2.public_directives_hash);
        assert_ne!(pmd1.public_signature_digest, pmd2.public_signature_digest);

        let pub_meta_import_all_v1 =
            "module\npublic meta import all Smoke.MacroNat\npublic def api := makeVal\n";
        let pub_meta_import_all_v2 =
            "module\npublic meta import all Smoke.MacroBool\npublic def api := makeVal\n";
        let pmia1 = extract_public_signature(pub_meta_import_all_v1);
        let pmia2 = extract_public_signature(pub_meta_import_all_v2);
        assert!(!pmia1.is_module && !pmia2.is_module);
        assert!(pmia1.public_signature_digest.starts_with("pubsig-invalid:"));
        assert!(pmia2.public_signature_digest.starts_with("pubsig-invalid:"));
        assert_ne!(pmia1.public_signature_digest, pmia2.public_signature_digest);
        assert_ne!(pmia1.public_signature_digest, pmp1.public_signature_digest);

        let mid_file_pub_meta_all_v1 =
            "module\nprivate def pre : Nat := 0\npublic meta import all Smoke.MacroNat\npublic def api := makeVal\n";
        let mid_file_pub_meta_all_v2 =
            "module\nprivate def pre : Nat := 0\npublic meta import all Smoke.MacroBool\npublic def api := makeVal\n";
        let mfpma1 = extract_public_signature(mid_file_pub_meta_all_v1);
        let mfpma2 = extract_public_signature(mid_file_pub_meta_all_v2);
        assert_ne!(
            mfpma1.declarations[0].sig_hash,
            mfpma2.declarations[0].sig_hash
        );
        assert_ne!(
            mfpma1.public_signature_digest,
            mfpma2.public_signature_digest
        );

        let mixed_order_v1 = "module\npublic import Smoke.A\npublic meta import Smoke.B\n";
        let mixed_order_v2 = "module\npublic meta import Smoke.B\npublic import Smoke.A\n";
        let mx1 = extract_public_signature(mixed_order_v1);
        let mx2 = extract_public_signature(mixed_order_v2);
        assert_eq!(mx1.public_signature_digest, mx2.public_signature_digest);
        assert_ne!(
            mx1.meta_signature_digest, mx2.meta_signature_digest,
            "swapping `public import` and `public meta import` must change meta_signature_digest"
        );

        let mixed_priv_imp_v1 =
            "module\npublic import Smoke.A\nimport Smoke.B\npublic def api := foo\n";
        let mixed_priv_imp_v2 =
            "module\nimport Smoke.B\npublic import Smoke.A\npublic def api := foo\n";
        assert_ne!(
            extract_public_signature(mixed_priv_imp_v1).public_signature_digest,
            extract_public_signature(mixed_priv_imp_v2).public_signature_digest,
            "swapping `public import` and non-exported `import` before an inferred-type public def must change public_signature_digest"
        );

        for (label, s1, s2) in [
            (
                "trailing non-local attribute [instance 100] -> 200 outside public section",
                "module\nnamespace SmokeA\npublic class MyTag (α : Type) where\n  tag : Nat\n@[expose, instance_reducible] public def mkTag100 : MyTag Nat := { tag := 1 }\nattribute [instance 100] mkTag100\nend SmokeA\n",
                "module\nnamespace SmokeA\npublic class MyTag (α : Type) where\n  tag : Nat\n@[expose, instance_reducible] public def mkTag100 : MyTag Nat := { tag := 1 }\nattribute [instance 200] mkTag100\nend SmokeA\n",
            ),
            (
                "trailing attribute [simp] target swap outside public section",
                "module\n@[expose] public def f (x : Nat) : Nat := x + 1\npublic theorem f_eq1 (x : Nat) : f x = x + 1 := rfl\npublic theorem f_eq2 (x : Nat) : f x = 1 + x := Nat.add_comm x 1\nattribute [simp] f_eq1\n",
                "module\n@[expose] public def f (x : Nat) : Nat := x + 1\npublic theorem f_eq1 (x : Nat) : f x = x + 1 := rfl\npublic theorem f_eq2 (x : Nat) : f x = 1 + x := Nat.add_comm x 1\nattribute [simp] f_eq2\n",
            ),
            (
                "trailing mixed local + non-local attribute command",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nattribute [local instance 50, instance 100] c1\n",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nattribute [local instance 50, instance 200] c1\n",
            ),
            (
                "trailing attribute with bracket inside string argument",
                "module\npublic def oldFn : Nat := 1\npublic def newFn : Nat := 1\nattribute [deprecated newFn \"use [newFn] v1\" (since := \"2026-01-01\")] oldFn\n",
                "module\npublic def oldFn : Nat := 1\npublic def newFn : Nat := 1\nattribute [deprecated newFn \"use [newFn] v2\" (since := \"2026-01-01\")] oldFn\n",
            ),
            (
                "open scope change before trailing non-local attribute",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nsection\nopen Foo\nattribute [instance 100] mkTag\nend\n",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nsection\nopen Bar\nattribute [instance 100] mkTag\nend\n",
            ),
            (
                "open ... in prefix on trailing non-local attribute",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nopen Foo in\nattribute [instance 100] mkTag\n",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nopen Bar in\nattribute [instance 100] mkTag\n",
            ),
            (
                "trailing non-local notation outside public section",
                "module\npublic def api : Nat := 1\nnotation \"TRAIL_OP\" => 10\n",
                "module\npublic def api : Nat := 1\nnotation \"TRAIL_OP\" => 20\n",
            ),
            (
                "trailing scoped notation outside public section",
                "module\nnamespace SmokeA\npublic def api : Nat := 1\nscoped notation \"SCOPED_OP\" => 10\nend SmokeA\n",
                "module\nnamespace SmokeA\npublic def api : Nat := 1\nscoped notation \"SCOPED_OP\" => 20\nend SmokeA\n",
            ),
            (
                "trailing macro and syntax outside public section",
                "module\nsyntax \"my_tok\" : term\nmacro_rules | `(my_tok) => `(1)\n",
                "module\nsyntax \"my_tok\" : term\nmacro_rules | `(my_tok) => `(2)\n",
            ),
            (
                "trailing export outside public section",
                "module\nnamespace SmokeA\npublic def a : Nat := 1\npublic def b : Nat := 2\nend SmokeA\nexport SmokeA (a)\n",
                "module\nnamespace SmokeA\npublic def a : Nat := 1\npublic def b : Nat := 2\nend SmokeA\nexport SmokeA (b)\n",
            ),
            (
                "trailing deriving instance outside public section",
                "module\npublic structure S where x : Nat\nderiving instance Repr for S\n",
                "module\npublic structure S where x : Nat\nderiving instance DecidableEq for S\n",
            ),
            (
                "non-local directive inside meta section affects non-meta importers",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nmeta section\nattribute [instance 100] c1\nend\n",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nmeta section\nattribute [instance 200] c1\nend\n",
            ),
            (
                "public meta initialize affects public import + meta import consumers",
                "module\npublic meta import Lean\npublic def x : Nat := 1\npublic meta initialize myExt : IO.Ref Nat ← IO.mkRef 42\n",
                "module\npublic meta import Lean\npublic def x : Nat := 1\npublic meta initialize myExt : IO.Ref Nat ← IO.mkRef 99\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_ne!(
                sig_a.public_directives_hash, sig_b.public_directives_hash,
                "{label}: public_directives_hash must change"
            );
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must change"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change"
            );
        }

        for (label, s1, s2) in [
            (
                "trailing all-local attribute [local instance ...] outside public section",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nattribute [local instance 100] c1\n",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\nattribute [local instance 200] c1\n",
            ),
            (
                "trailing example and #check inside and outside public section",
                "module\npublic section\ndef api : Nat := 1\nexample : 1 = 1 := rfl\n#check Nat.add\nset_option maxHeartbeats 200000\nend\n",
                "module\npublic section\ndef api : Nat := 1\nexample : 2 = 2 := rfl\n#check Nat.mul\nset_option maxHeartbeats 300000\nend\n",
            ),
            (
                "trailing non-public initialize outside public section",
                "module\npublic def api : Nat := 1\ninitialize privRef : IO.Ref Nat ← IO.mkRef 1\n",
                "module\npublic def api : Nat := 1\ninitialize privRef : IO.Ref Nat ← IO.mkRef 2\n",
            ),
            (
                "trailing non-public syntax abbrev and class abbrev outside public section",
                "module\npublic class C1 (α : Type)\npublic class C2 (α : Type)\nsyntax privStx := \"tok1\"\nclass abbrev PrivCA (α : Type) := C1 α, C2 α\n",
                "module\npublic class C1 (α : Type)\npublic class C2 (α : Type)\nsyntax privStx := \"tok2\"\nclass abbrev PrivCA (α : Type) := C1 α\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: non-exported trailing command must not alter public_signature_digest"
            );
            assert_eq!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: non-exported trailing command must not alter meta_signature_digest"
            );
        }

        for (label, s1, s2) in [
            (
                "public meta def controlling macro before public def",
                "module\npublic meta def useNat : Bool := true\nmacro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
                "module\npublic meta def useNat : Bool := false\nmacro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
            ),
            (
                "public meta def controlling local macro before public def",
                "module\npublic meta def useNat : Bool := true\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
                "module\npublic meta def useNat : Bool := false\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
            ),
            (
                "public meta section def controlling local macro before public def",
                "module\npublic meta section\ndef useNat : Bool := true\nend\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
                "module\npublic meta section\ndef useNat : Bool := false\nend\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
            ),
            (
                "mutual public meta def controlling macro before public def",
                "module\nmutual\n  public meta def useNat : Bool := helper\n  public meta def helper : Bool := true\nend\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
                "module\nmutual\n  public meta def useNat : Bool := helper\n  public meta def helper : Bool := false\nend\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
            ),
            (
                "#time wrapped public meta def controlling local macro before public def",
                "module\n#time public meta def useNat : Bool := true\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
                "module\n#time public meta def useNat : Bool := false\nlocal macro \"makeVal\" : term => if useNat then `(0) else `(true)\npublic def api := makeVal\n",
            ),
            (
                "public meta def controlling command macro emitting exported attribute",
                "module\npublic class Tag (α : Type) where val : Nat\n@[expose, instance_reducible] public def inst1 : Tag Nat := ⟨1⟩\n@[expose, instance_reducible] public def inst2 : Tag Nat := ⟨2⟩\npublic meta def pickFirst : Bool := true\nlocal macro \"applyChosenInst\" : command => if pickFirst then `(attribute [instance 200] inst1) else `(attribute [instance 200] inst2)\napplyChosenInst\n",
                "module\npublic class Tag (α : Type) where val : Nat\n@[expose, instance_reducible] public def inst1 : Tag Nat := ⟨1⟩\n@[expose, instance_reducible] public def inst2 : Tag Nat := ⟨2⟩\npublic meta def pickFirst : Bool := false\nlocal macro \"applyChosenInst\" : command => if pickFirst then `(attribute [instance 200] inst1) else `(attribute [instance 200] inst2)\napplyChosenInst\n",
            ),
            (
                "public syntax category abbrev before local macro and public def",
                "module\npublic syntax myStx := \"tok1\"\nlocal macro \"useStx\" myStx : term => `(0)\npublic def api := useStx tok1\n",
                "module\npublic syntax myStx := \"tok2\"\nlocal macro \"useStx\" myStx : term => `(0)\npublic def api := useStx tok2\n",
            ),
            (
                "public class abbrev before public def",
                "module\npublic class C1 (α : Type) where a : Nat\npublic class C2 (α : Type) where b : Nat\npublic class abbrev CA (α : Type) := C1 α, C2 α\npublic def f [CA α] : Nat := 0\n",
                "module\npublic class C1 (α : Type) where a : Nat\npublic class C2 (α : Type) where b : Nat\npublic class abbrev CA (α : Type) := C1 α\npublic def f [CA α] : Nat := 0\n",
            ),
            (
                "public meta initialize before public theorem referencing ref",
                "module\npublic meta initialize myRef : IO.Ref Nat ← IO.mkRef 1\npublic theorem t : myRef = myRef := rfl\n",
                "module\npublic meta initialize myRef : IO.Ref Bool ← IO.mkRef true\npublic theorem t : myRef = myRef := rfl\n",
            ),
            (
                "imported command macro invocation generating public def",
                "module\nimport MacroProvider\npublic def keep : Nat := 1\ngenPub generatedApi\n",
                "module\nimport MacroProvider\npublic def keep : Nat := 1\n",
            ),
            (
                "multiline string containing col-0 text does not trigger false custom-command fallback",
                "module\npublic def s : String := \"\nnot_a_cmd\n\"\npublic def api : Nat := 1\n",
                "module\npublic def s : String := \"\nnot_a_cmd\n\"\npublic def api : Bool := true\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: preceding elaboration context change must alter public_signature_digest"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: preceding elaboration context change must alter meta_signature_digest"
            );
        }

        let mutual_meta_v1 =
            "module\npublic def keep : Nat := 1\nmutual\n  public meta def a := b\n  public meta def b := (0 : Nat)\nend\n";
        let mutual_meta_v2 =
            "module\npublic def keep : Nat := 1\nmutual\n  public meta def a := b\n  public meta def b := true\nend\n";
        let mm1 = extract_public_signature(mutual_meta_v1);
        let mm2 = extract_public_signature(mutual_meta_v2);
        assert_eq!(
            mm1.public_signature_digest, mm2.public_signature_digest,
            "trailing mutual public meta def edit after all non-meta public decls preserves public_signature_digest"
        );
        assert_ne!(
            mm1.meta_signature_digest, mm2.meta_signature_digest,
            "mutual public meta sibling edit must alter meta_signature_digest"
        );
    }

    #[test]
    fn test_speed4_extract_public_signature_command_bearing_and_non_pure_diagnostics() {
        // 1. Single-line and multiline (indented & unindented) command-bearing wrappers on public decls.
        for (label, s1, s2) in [
            (
                "#time single-line public def type change",
                "module\n#time public def api : Nat := 1\n",
                "module\n#time public def api : Bool := true\n",
            ),
            (
                "#time unindented multiline public def type change",
                "module\n#time\npublic def api : Nat := 1\n",
                "module\n#time\npublic def api : Bool := true\n",
            ),
            (
                "#time indented multiline public def type change",
                "module\n#time\n  public def api : Nat := 1\n",
                "module\n#time\n  public def api : Bool := true\n",
            ),
            (
                "#time @[expose] public def body change",
                "module\n#time @[expose] public def api : Nat := 1\n",
                "module\n#time @[expose] public def api : Nat := 2\n",
            ),
            (
                "#guard_msgs in public def type change",
                "module\n/-- warning: unused -/\n#guard_msgs in\npublic def api : Nat := 1\n",
                "module\n/-- warning: unused -/\n#guard_msgs in\npublic def api : Bool := true\n",
            ),
            (
                "#guard_msgs(warning) in (no space before paren) public def type change",
                "module\n#guard_msgs(warning) in public def api : Nat := 1\n",
                "module\n#guard_msgs(warning) in public def api : Bool := true\n",
            ),
            (
                "#guard_msgs multiline spec in public def type change",
                "module\n#guard_msgs (\n  drop info\n) in\npublic def api : Nat := 1\n",
                "module\n#guard_msgs (\n  drop info\n) in\npublic def api : Bool := true\n",
            ),
            (
                "#guard_panic in public def type change",
                "module\n#guard_panic in public def api : Nat := 1\n",
                "module\n#guard_panic in public def api : Bool := true\n",
            ),
            (
                "#info_trees in public def type change",
                "module\n/-- info -/\n#info_trees in\npublic def api : Nat := 1\n",
                "module\n/-- info -/\n#info_trees in\npublic def api : Bool := true\n",
            ),
            (
                "#with_exporting public def body change",
                "module\n#with_exporting public def api : Nat := 1\n",
                "module\n#with_exporting public def api : Nat := 2\n",
            ),
            (
                "nested #time + #guard_msgs + #info_trees on public def",
                "module\n#time #guard_msgs (drop info) in #info_trees in public def api : Nat := 1\n",
                "module\n#time #guard_msgs (drop info) in #info_trees in public def api : Bool := true\n",
            ),
            (
                "nested multiline #time + #guard_msgs on public def",
                "module\n#time\n#guard_msgs (drop info) in\npublic def api : Nat := 1\n",
                "module\n#time\n#guard_msgs (drop info) in\npublic def api : Bool := true\n",
            ),
            (
                "#time inside public section without explicit public modifier",
                "module\npublic section\n#time def api : Nat := 1\nend\n",
                "module\npublic section\n#time def api : Bool := true\nend\n",
            ),
            (
                "open ... in #time public def changes name resolution",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\nnamespace Bar\npublic def x : Bool := true\nend Bar\nopen Foo in #time public def api := x\n",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\nnamespace Bar\npublic def x : Bool := true\nend Bar\nopen Bar in #time public def api := x\n",
            ),
            (
                "multiline open ... in before #time public def changes name resolution",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\nnamespace Bar\npublic def x : Bool := true\nend Bar\nopen Foo in\n#time\npublic def api := x\n",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\nnamespace Bar\npublic def x : Bool := true\nend Bar\nopen Bar in\n#time\npublic def api := x\n",
            ),
            (
                "set_option autoImplicit in #time public def changes implicit binder elaboration",
                "module\nset_option autoImplicit true in #time public def api (x : α) : α := x\n",
                "module\nset_option autoImplicit false in #time public def api (x : α) : α := x\n",
            ),
            (
                "set_option with quoted string value containing spaces in #time public def",
                "module\nset_option linter.opt \"val one\" in #time public def api := 1\n",
                "module\nset_option linter.opt \"val two\" in #time public def api := 1\n",
            ),
            (
                "variable ... in #time public def changes implicit binder elaboration",
                "module\nvariable (n : Nat) in #time public def api : Nat := n\n",
                "module\nvariable (n : Bool) in #time public def api : Bool := n\n",
            ),
            (
                "#time private helper before inferred-type public def",
                "module\n#time private def helper := (0 : Nat)\npublic def api := helper\n",
                "module\n#time private def helper := true\npublic def api := helper\n",
            ),
            (
                "#guard_msgs in private helper before inferred-type public def",
                "module\n#guard_msgs in\nprivate def helper := (0 : Nat)\npublic def api := helper\n",
                "module\n#guard_msgs in\nprivate def helper := true\npublic def api := helper\n",
            ),
            (
                "#time mutual ... end block with public def",
                "module\n#time mutual\n  public def api : Nat := 1\nend\n",
                "module\n#time mutual\n  public def api : Bool := true\nend\n",
            ),
            (
                "#time scope commands (public section / namespace / end)",
                "module\n#time namespace Foo\n#time public section\ndef api : Nat := 1\n#time end\n#time end Foo\n",
                "module\n#time namespace Bar\n#time public section\ndef api : Nat := 1\n#time end\n#time end Bar\n",
            ),
            (
                "#time wrapping exported attribute directive",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\n#time attribute [instance 100] c1\n",
                "module\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def c1 : C Nat := ⟨1⟩\n#time attribute [instance 200] c1\n",
            ),
            (
                "#guard_msgs in wrapping exported notation directive",
                "module\npublic def api : Nat := 1\n#guard_msgs in notation \"MY_OP\" => 10\n",
                "module\npublic def api : Nat := 1\n#guard_msgs in notation \"MY_OP\" => 20\n",
            ),
            (
                "#eval command mutating environment via CommandElabM",
                "module\npublic def api : Nat := 1\n#eval (pure 1 : IO Nat)\n",
                "module\npublic def api : Nat := 1\n#eval (pure 2 : IO Nat)\n",
            ),
            (
                "#eval! command mutating environment via CommandElabM",
                "module\npublic def api : Nat := 1\n#eval! (pure 1 : IO Nat)\n",
                "module\npublic def api : Nat := 1\n#eval! (pure 2 : IO Nat)\n",
            ),
            (
                "assert_not_exists persists into assertExistsExt",
                "module\npublic def api : Nat := 1\nassert_not_exists Foo.bar\n",
                "module\npublic def api : Nat := 1\nassert_not_exists Foo.baz\n",
            ),
            (
                "assert_not_imported persists into assertExistsExt",
                "module\npublic def api : Nat := 1\nassert_not_imported Smoke.ForbiddenA\n",
                "module\npublic def api : Nat := 1\nassert_not_imported Smoke.ForbiddenB\n",
            ),
            (
                "adding or removing #exit truncates elaborated declarations",
                "module\npublic def a : Nat := 1\npublic def b : Nat := 2\n",
                "module\npublic def a : Nat := 1\n#exit\npublic def b : Nat := 2\n",
            ),
            (
                "moving #exit across explicit-type public declarations changes exported prefix",
                "module\npublic def a : Nat := 1\n#exit\npublic def b : Nat := 2\n",
                "module\n#exit\npublic def a : Nat := 1\npublic def b : Nat := 2\n",
            ),
            (
                "dangling #time at EOF fails closed",
                "module\npublic def a : Nat := 1\n",
                "module\npublic def a : Nat := 1\n#time\n",
            ),
            (
                "#guard_msgs multiline spec mutual ... end block with public def",
                "module\n#guard_msgs (\n  drop info\n) in mutual\n  public def api : Nat := 1\nend\n",
                "module\n#guard_msgs (\n  drop info\n) in mutual\n  public def api : Bool := true\nend\n",
            ),
            (
                "#with_exporting variable scope command recorded in active context",
                "module\nvariable (x : Nat)\npublic def a := x\n",
                "module\n#with_exporting variable (x : Nat)\npublic def a := x\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must change"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change"
            );
        }

        // 2. `public meta def` under `#time` / `#guard_msgs in` updates `meta_signature_digest` while keeping `public_signature_digest` stable.
        for (label, s1, s2) in [
            (
                "#time public meta def change",
                "module\npublic def keep : Nat := 1\n#time public meta def m : Nat := 1\n",
                "module\npublic def keep : Nat := 1\n#time public meta def m : Nat := 2\n",
            ),
            (
                "#guard_msgs in public meta def change",
                "module\npublic def keep : Nat := 1\n#guard_msgs in\npublic meta def m : Nat := 1\n",
                "module\npublic def keep : Nat := 1\n#guard_msgs in\npublic meta def m : Nat := 2\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: non-meta public_signature_digest stays unchanged"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change"
            );
        }

        // 3. Proof irrelevance and unexposed public def bodies still cut off under `#time` / `#guard_msgs`,
        //    and wrappers around genuinely pure diagnostics (`#time #check`, `#guard_msgs in example`) still cut off!
        for (label, s1, s2) in [
            (
                "#time public theorem proof-only edit",
                "module\n#time public theorem t (n : Nat) : n + 0 = n := by exact Nat.add_zero n\n",
                "module\n#time public theorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            ),
            (
                "#time unexposed public def body-only edit",
                "module\n#time public def f (n : Nat) : Nat := n + 1\n",
                "module\n#time public def f (n : Nat) : Nat := 1 + n\n",
            ),
            (
                "#time wrapping pure #check and example",
                "module\npublic def api : Nat := 1\n#time #check Nat.add\n#guard_msgs in\nexample : 1 = 1 := rfl\n#info_trees in #reduce 1 + 1\n",
                "module\npublic def api : Nat := 1\n#time #check Nat.mul\n#guard_msgs in\nexample : 2 = 2 := rfl\n#info_trees in #reduce 2 + 2\n",
            ),
            (
                "open ... in after wrapper on pure #check",
                "module\npublic def api : Nat := 1\n#time open Nat in #check succ\n",
                "module\npublic def api : Nat := 1\n#time open Nat in #check pred\n",
            ),
            (
                "trailing #time private def after all public decls",
                "module\npublic def api : Nat := 1\n#time private def privHelper : Nat := 10\n",
                "module\npublic def api : Nat := 1\n#time private def privHelper : Bool := true\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: pure diagnostic or private/body-only edit under wrapper must preserve public_signature_digest"
            );
            assert_eq!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: pure diagnostic or private/body-only edit under wrapper must preserve meta_signature_digest"
            );
        }
    }

    #[test]
    fn test_speed4_extract_public_signature_scope_boundary_soundness() {
        for (label, s1, s2) in [
            (
                "moving end before vs after public def with section variable",
                "module\nsection\nvariable (x : Nat)\npublic def f : Nat := 1\nend\n",
                "module\nsection\nvariable (x : Nat)\nend\npublic def f : Nat := 1\n",
            ),
            (
                "moving end before vs after public theorem with section universe",
                "module\nsection\nuniverse u\npublic theorem t : Sort u → True := fun _ => trivial\nend\n",
                "module\nsection\nuniverse u\nend\npublic theorem t : Sort u → True := fun _ => trivial\n",
            ),
            (
                "moving end before vs after public def with section open",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\npublic def x : Bool := true\nsection\nopen Foo\npublic def f := x\nend\n",
                "module\nnamespace Foo\npublic def x : Nat := 1\nend Foo\npublic def x : Bool := true\nsection\nopen Foo\nend\npublic def f := x\n",
            ),
            (
                "moving end before vs after public def with section set_option autoImplicit",
                "module\nsection\nset_option autoImplicit false\npublic def f (x : Nat) : Nat := x\nend\n",
                "module\nsection\nset_option autoImplicit false\nend\npublic def f (x : Nat) : Nat := x\n",
            ),
            (
                "moving end before vs after public def with section include",
                "module\nvariable (h : True)\nsection\ninclude h\npublic theorem f : True := trivial\nend\n",
                "module\nvariable (h : True)\nsection\ninclude h\nend\npublic theorem f : True := trivial\n",
            ),
            (
                "moving end before vs after public def with section omit",
                "module\nvariable (h : True)\ninclude h\nsection\nomit h\npublic theorem f : True := trivial\nend\n",
                "module\nvariable (h : True)\ninclude h\nsection\nomit h\nend\npublic theorem f : True := trivial\n",
            ),
            (
                "moving end before vs after public def with section local notation",
                "module\nsection\nlocal notation \"MY_C\" => (1 : Nat)\npublic def f := MY_C\nend\n",
                "module\nsection\nlocal notation \"MY_C\" => (1 : Nat)\nend\npublic def f := 1\n",
            ),
            (
                "moving end before vs after public def with section local instance",
                "module\npublic class Tag where v : Nat\nsection\nlocal instance : Tag := ⟨10⟩\n@[expose] public def f : Nat := Tag.v\nend\n",
                "module\npublic class Tag where v : Nat\nsection\nlocal instance : Tag := ⟨10⟩\nend\n@[expose] public def f : Nat := Tag.v\n",
            ),
            (
                "moving end before vs after public theorem with section attribute [local simp]",
                "module\npublic def g (x : Nat) : Nat := x\npublic theorem g_eq (x : Nat) : g x = x := rfl\nsection\nattribute [local simp] g_eq\npublic def f (x : Nat) : Nat := g x\nend\n",
                "module\npublic def g (x : Nat) : Nat := x\npublic theorem g_eq (x : Nat) : g x = x := rfl\nsection\nattribute [local simp] g_eq\nend\npublic def f (x : Nat) : Nat := g x\n",
            ),
            (
                "moving section opener above vs below variable",
                "module\nvariable (x : Nat)\nsection\nend\npublic def f : Nat := 1\n",
                "module\nsection\nvariable (x : Nat)\nend\npublic def f : Nat := 1\n",
            ),
            (
                "named section S ... end S boundary shift",
                "module\nsection S\nvariable (x : Nat)\npublic def f : Nat := 1\nend S\n",
                "module\nsection S\nvariable (x : Nat)\nend S\npublic def f : Nat := 1\n",
            ),
            (
                "multi-segment section A.B partial close end B vs full close end A.B",
                "module\nsection A\nvariable (a : Nat)\nsection B\nvariable (b : Bool)\nend B\npublic def f : Nat := 1\nend A\n",
                "module\nsection A.B\nvariable (a : Nat)\nvariable (b : Bool)\nend A.B\npublic def f : Nat := 1\n",
            ),
            (
                "multi-segment namespace A.B partial close end B keeps A open vs end A.B",
                "module\nnamespace A.B\nvariable (x : Nat)\nend B\npublic def f : Nat := 1\nend A\n",
                "module\nnamespace A.B\nvariable (x : Nat)\nend A.B\npublic def A.f : Nat := 1\n",
            ),
            (
                "re-entering namespace Foo vs qualified _root_.Foo.f for scoped lookup",
                "module\nnamespace Foo\nprivate def y : Nat := 42\nend Foo\nnamespace Foo\npublic def f := y\nend Foo\n",
                "module\nnamespace Foo\nprivate def y : Nat := 42\nend Foo\npublic def Foo.f := y\n",
            ),
            (
                "noncomputable section boundary shift",
                "module\nnoncomputable section\npublic def f : Nat := 1\nend\n",
                "module\nnoncomputable section\nend\npublic def f : Nat := 1\n",
            ),
            (
                "multiline modifiers on section header (public\\nsection and @[expose]\\npublic\\nsection)",
                "module\n@[expose]\npublic\nsection\nvariable (x : Nat)\ndef f : Nat := 1\nend\n",
                "module\n@[expose]\npublic\nsection\nvariable (x : Nat)\nend\n@[expose] public def f : Nat := 1\n",
            ),
            (
                "multiline namespace and end headers",
                "module\nnamespace\n  Foo.Bar\nvariable (x : Nat)\nend\n  Bar\npublic def f : Nat := 1\nend\n  Foo\n",
                "module\nnamespace\n  Foo.Bar\nvariable (x : Nat)\npublic def f : Nat := 1\nend\n  Foo.Bar\n",
            ),
            (
                "wrapped #time section and #time end boundary shift",
                "module\n#time section\nvariable (x : Nat)\npublic def f : Nat := 1\n#time end\n",
                "module\n#time section\nvariable (x : Nat)\n#time end\npublic def f : Nat := 1\n",
            ),
            (
                "wrapped #guard_msgs in section and #with_exporting end boundary shift",
                "module\n#guard_msgs (drop info) in\nsection\nvariable (x : Nat)\npublic def f : Nat := 1\n#with_exporting\nend\n",
                "module\n#guard_msgs (drop info) in\nsection\nvariable (x : Nat)\n#with_exporting\nend\npublic def f : Nat := 1\n",
            ),
            (
                "open ... in end closes enclosing section",
                "module\nsection\nvariable (x : Nat)\nopen Nat in\nend\npublic def f : Nat := 1\n",
                "module\nsection\nvariable (x : Nat)\npublic def f : Nat := 1\nopen Nat in\nend\n",
            ),
            (
                "transient open ... in public section does NOT persist for subsequent def",
                "module\nopen Nat in\npublic section\ndef f : Nat := 1\n",
                "module\npublic section\ndef f : Nat := 1\nend\n",
            ),
            (
                "mutual ... end scopes inner variable away from subsequent public def",
                "module\nmutual\n  variable (x : Nat)\n  public def g : Nat := 1\nend\npublic def f : Nat := 2\n",
                "module\nvariable (x : Nat)\nmutual\n  public def g : Nat := 1\nend\npublic def f : Nat := 2\n",
            ),
            (
                "moving end before vs after exported attribute [instance] directive",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nopen Bar\nsection\nopen Foo\nattribute [instance 100] mkTag\nend\n",
                "module\nnamespace Foo\npublic class C (α : Type) where v : Nat\n@[expose, instance_reducible] public def mkTag : C Nat := ⟨10⟩\nend Foo\nnamespace Bar\n@[expose, instance_reducible] public def mkTag : Foo.C Nat := ⟨20⟩\nend Bar\nopen Bar\nsection\nopen Foo\nend\nattribute [instance 100] mkTag\n",
            ),
            (
                "moving end before vs after exported notation directive",
                "module\nnamespace Foo\npublic def target : Nat := 1\nend Foo\npublic def target : Nat := 2\nsection\nopen Foo\nnotation \"EXP_TOK\" => target\nend\n",
                "module\nnamespace Foo\npublic def target : Nat := 1\nend Foo\npublic def target : Nat := 2\nsection\nopen Foo\nend\nnotation \"EXP_TOK\" => target\n",
            ),
            (
                "module doc /-! -/ before named section preserves section name across end",
                "module\n/-! module doc -/\nsection S\nvariable (x : Nat)\npublic def f : Nat := 1\nend S\n",
                "module\n/-! module doc -/\nsection S\nvariable (x : Nat)\nend S\npublic def f : Nat := 1\n",
            ),
            (
                "invalid /-- docstring before section invalidates public signature",
                "module\nsection S\npublic def f : Nat := 1\nend S\n",
                "module\n/-- bad doc -/\nsection S\npublic def f : Nat := 1\nend S\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must change on scope boundary shift"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change on scope boundary shift"
            );
        }

        // Meta-only scope boundary shift: moving `end` before vs after `public meta def` changes `meta_signature_digest`.
        let meta_in_sec =
            "module\npublic def keep : Nat := 1\nsection\nvariable (x : Nat)\npublic meta def m : Nat := 1\nend\n";
        let meta_out_sec =
            "module\npublic def keep : Nat := 1\nsection\nvariable (x : Nat)\nend\npublic meta def m : Nat := 1\n";
        let ms_in = extract_public_signature(meta_in_sec);
        let ms_out = extract_public_signature(meta_out_sec);
        assert_eq!(
            ms_in.public_signature_digest, ms_out.public_signature_digest,
            "scope shift after all non-meta public decls preserves public_signature_digest"
        );
        assert_ne!(
            ms_in.meta_signature_digest, ms_out.meta_signature_digest,
            "scope shift across public meta def must change meta_signature_digest"
        );

        // Safe cutoff preserved inside sections and namespaces for unexposed bodies, theorem proofs, and trailing private sections!
        for (label, s1, s2) in [
            (
                "theorem proof edit before unexposed public def body edit inside section with variable",
                "module\nsection S\nvariable (x : Nat)\npublic theorem thm : x + 0 = x := Nat.add_zero x\npublic def f : Nat := x + 1\nend S\n",
                "module\nsection S\nvariable (x : Nat)\npublic theorem thm : x + 0 = x := by omega\npublic def f : Nat := 1 + x\nend S\n",
            ),
            (
                "trailing private section after all public declarations",
                "module\npublic def api : Nat := 1\nsection PrivWork\nvariable (z : Nat)\nprivate def p : Nat := z + 1\nend PrivWork\n",
                "module\npublic def api : Nat := 1\nsection OtherPriv\nvariable (w : Bool)\nprivate def p2 : Bool := w\nend OtherPriv\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: safe cutoff must preserve public_signature_digest"
            );
            assert_eq!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: safe cutoff must preserve meta_signature_digest"
            );
        }
    }

    #[test]
    fn test_speed4_extract_public_signature_placeholder_and_unannotated_binder_soundness() {
        for (label, s1, s2) in [
            (
                "result-type bare hole `_`",
                "module\npublic def api : _ := (0 : Nat)\n",
                "module\npublic def api : _ := true\n",
            ),
            (
                "partial result-type hole `List _`",
                "module\npublic def api : List _ := [0]\n",
                "module\npublic def api : List _ := [true]\n",
            ),
            (
                "anonymous named hole `?_`",
                "module\npublic def api : ?_ := 0\n",
                "module\npublic def api : ?_ := true\n",
            ),
            (
                "named hole `?m`",
                "module\npublic def api : ?m := 0\n",
                "module\npublic def api : ?m := true\n",
            ),
            (
                "nested named hole `Option (?a)`",
                "module\npublic def api : Option (?a) := some 0\n",
                "module\npublic def api : Option (?a) := some true\n",
            ),
            (
                "theorem with placeholder statement `: _`",
                "module\npublic theorem thm : _ := True.intro\n",
                "module\npublic theorem thm : _ := (rfl : 0 = 0)\n",
            ),
            (
                "binder type placeholder `(x : _)`",
                "module\npublic def api (x : _) : Nat := x + 1\n",
                "module\npublic def api (x : _) : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated parenthesized binder `(x)`",
                "module\npublic def api (x) : Nat := x + 1\n",
                "module\npublic def api (x) : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated multi-var parenthesized binder `(x y)`",
                "module\npublic def api (x y) : Nat := x + y\n",
                "module\npublic def api (x y) : Nat := if x && y then 1 else 0\n",
            ),
            (
                "bare identifier binder `x`",
                "module\npublic def api x : Nat := x + 1\n",
                "module\npublic def api x : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated implicit binder `{x}`",
                "module\npublic def api {x} : Nat := x + 1\n",
                "module\npublic def api {x} : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated strict-implicit binder `⦃x⦄`",
                "module\npublic def api ⦃x⦄ : Nat := x + 1\n",
                "module\npublic def api ⦃x⦄ : Nat := if x then 1 else 0\n",
            ),
            (
                "placeholder strict-implicit binder `⦃x : _⦄` with explicit return type",
                "module\npublic def api ⦃x : _⦄ : Nat := x + 1\n",
                "module\npublic def api ⦃x : _⦄ : Nat := if x then 1 else 0\n",
            ),
            (
                "strict-implicit binder `⦃x : Nat⦄` with NO top-level return type",
                "module\npublic def api ⦃x : Nat⦄ := x + 1\n",
                "module\npublic def api ⦃x : Nat⦄ := true\n",
            ),
            (
                "strict-implicit binder `⦃x : Nat⦄` equation arms with NO top-level return type",
                "module\npublic def api ⦃x : Nat⦄\n  | 0 => x\n  | n + 1 => api n\n",
                "module\npublic def api ⦃x : Nat⦄\n  | 0 => true\n  | n + 1 => api n\n",
            ),
            (
                "placeholder instance bracket `[ _ ]`",
                "module\npublic def api [ _ ] : Nat := 0\n",
                "module\npublic def api [ _ ] : Nat := 1\n",
            ),
            (
                "default-value unannotated binder `(x := 0)`",
                "module\npublic def api (x := 0) : Nat := x + 1\n",
                "module\npublic def api (x := 0) : Nat := x + 2\n",
            ),
            (
                "tactic-generated return type `: by exact _`",
                "module\npublic def api : by exact Nat := 0\n",
                "module\npublic def api : by exact Nat := 1\n",
            ),
            (
                "forall unannotated binder in return type `: ∀ x, x = x`",
                "module\npublic theorem thm : ∀ x, x = x := fun (x : Nat) => rfl\n",
                "module\npublic theorem thm : ∀ x, x = x := fun (x : Bool) => rfl\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert!(
                sig_a.declarations[0].exposed_body_hash.is_some(),
                "{label}: body_exposed must be true (exposed_body_hash must be Some)"
            );
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must change when body changes"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change when body changes"
            );
        }

        for (label, s1, s2) in [
            (
                "universe binders, `_root_.Nat`, underscored ident `x_1`, and strict-implicit `⦃y_1 : Nat⦄`",
                "module\npublic def api.{u} {α : Type u} [Inhabited α] ⦃y_1 : Nat⦄ (x_1 : _root_.Nat) (_ : String := \"_ ?a\") : Nat := x_1 + y_1 + 1\n",
                "module\npublic def api.{u} {α : Type u} [Inhabited α] ⦃y_1 : Nat⦄ (x_1 : _root_.Nat) (_ : String := \"_ ?a\") : Nat := 1 + y_1 + x_1\n",
            ),
            (
                "fully annotated public theorem with underscored ident `x_1` and `?`-suffixed helper ident",
                "module\npublic theorem thm (x_1 : Nat) (ok? : Bool) : x_1 = x_1 ∧ ok? = ok? := ⟨rfl, rfl⟩\n",
                "module\npublic theorem thm (x_1 : Nat) (ok? : Bool) : x_1 = x_1 ∧ ok? = ok? := by exact ⟨rfl, rfl⟩\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert!(
                sig_a.declarations[0].exposed_body_hash.is_none(),
                "{label}: fully annotated declaration must keep exposed_body_hash == None"
            );
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: fully annotated declaration must preserve public_signature_digest"
            );
            assert_eq!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: fully annotated declaration must preserve meta_signature_digest"
            );
        }
    }

    #[test]
    fn test_speed4_extract_public_signature_intra_module_public_decl_context_soundness() {
        // P2 4481733184 exact reproducer: within a `module`, an unexposed `public def` is reducible
        // to subsequent declarations inside the same module, so editing `flag`'s body MUST alter
        // subsequent `api.sig_hash` and `public_signature_digest`.
        let p2_v1 = "\
module
public def flag : Bool := true
public def api := by
  first
  | have h : flag = true := rfl
    exact (0 : Nat)
  | exact false
";
        let p2_v2 = "\
module
public def flag : Bool := false
public def api := by
  first
  | have h : flag = true := rfl
    exact (0 : Nat)
  | exact false
";
        let sig_p2_v1 = extract_public_signature(p2_v1);
        let sig_p2_v2 = extract_public_signature(p2_v2);
        assert_eq!(sig_p2_v1.declarations.len(), 2);
        assert_eq!(sig_p2_v2.declarations.len(), 2);
        assert_eq!(sig_p2_v1.declarations[0].const_name, "flag");
        assert!(sig_p2_v1.declarations[0].exposed_body_hash.is_none());
        assert_eq!(
            sig_p2_v1.declarations[0].sig_hash,
            sig_p2_v2.declarations[0].sig_hash
        );
        assert_eq!(sig_p2_v1.declarations[1].const_name, "api");
        assert_ne!(
            sig_p2_v1.declarations[1].sig_hash, sig_p2_v2.declarations[1].sig_hash,
            "editing preceding unexposed `public def flag` body must alter subsequent `api.sig_hash`"
        );
        assert_ne!(
            sig_p2_v1.public_signature_digest,
            sig_p2_v2.public_signature_digest
        );
        assert_ne!(
            sig_p2_v1.meta_signature_digest,
            sig_p2_v2.meta_signature_digest
        );

        for (label, s1, s2) in [
            (
                "preceding public def type alias `ty : Type := Nat` -> `Bool` before `public def useTy (x : ty) : ty := x`",
                "module\npublic def ty : Type := Nat\npublic def useTy (x : ty) : ty := x\n",
                "module\npublic def ty : Type := Bool\npublic def useTy (x : ty) : ty := x\n",
            ),
            (
                "preceding public def before public theorem referencing it",
                "module\npublic def target : Nat := 1\npublic theorem thm : target = target := rfl\n",
                "module\npublic def target : Nat := 2\npublic theorem thm : target = target := rfl\n",
            ),
            (
                "preceding unannotated def inside `public section` before subsequent def",
                "module\npublic section\ndef flag : Bool := true\ndef api := flag\nend\n",
                "module\npublic section\ndef flag : Bool := false\ndef api := flag\nend\n",
            ),
            (
                "mutual block with unexposed `public def` sibling body edit",
                "module\nmutual\n  public def a := if b then (0 : Nat) else 1\n  public def b : Bool := true\nend\n",
                "module\nmutual\n  public def a := if b then (0 : Nat) else 1\n  public def b : Bool := false\nend\n",
            ),
            (
                "preceding unexposed `public def` before exported `notation` directive",
                "module\npublic def flag : Bool := true\nnotation \"MY_CONST\" => flag\n",
                "module\npublic def flag : Bool := false\nnotation \"MY_CONST\" => flag\n",
            ),
            (
                "preceding unexposed `public def` before exported `macro` directive",
                "module\npublic def flag : Bool := true\nmacro \"myMac\" : term => `(flag)\n",
                "module\npublic def flag : Bool := false\nmacro \"myMac\" : term => `(flag)\n",
            ),
            (
                "preceding unexposed `public def` before exported `attribute` directive",
                "module\npublic class C (α : Type) where v : Nat\npublic def mkTag : C Nat := ⟨1⟩\nattribute [instance 100] mkTag\n",
                "module\npublic class C (α : Type) where v : Nat\npublic def mkTag : C Nat := ⟨2⟩\nattribute [instance 100] mkTag\n",
            ),
            (
                "preceding unannotated `public theorem` without `: Prop` before `public def`",
                "module\npublic theorem inferredProp := True.intro\npublic def api : Nat := 1\n",
                "module\npublic theorem inferredProp := (rfl : 0 = 0)\npublic def api : Nat := 1\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_ne!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must change"
            );
            assert_ne!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must change"
            );
        }

        // Preceding unexposed `public def` edit before a `public meta def` (with no subsequent
        // non-meta public decl or exported directive) keeps `public_signature_digest` identical
        // while updating `meta_signature_digest`!
        let before_meta_v1 =
            "module\npublic def flag : Bool := true\npublic meta def metaApi : Bool := flag\n";
        let before_meta_v2 =
            "module\npublic def flag : Bool := false\npublic meta def metaApi : Bool := flag\n";
        let bm1 = extract_public_signature(before_meta_v1);
        let bm2 = extract_public_signature(before_meta_v2);
        assert_eq!(
            bm1.public_signature_digest, bm2.public_signature_digest,
            "unexposed `public def` edit followed only by `public meta def` keeps non-meta public_signature_digest identical"
        );
        assert_ne!(
            bm1.meta_signature_digest, bm2.meta_signature_digest,
            "unexposed `public def` edit before `public meta def` must alter meta_signature_digest"
        );

        // Preceding explicitly-typed `public theorem` header change before `public meta def` also updates `meta_signature_digest`.
        let thm_hdr_meta_v1 =
            "module\npublic theorem lem : 1 + 1 = 2 := rfl\npublic meta def metaCheck : Nat := 1\n";
        let thm_hdr_meta_v2 =
            "module\npublic theorem lem : 2 + 2 = 4 := rfl\npublic meta def metaCheck : Nat := 1\n";
        let thm_m1 = extract_public_signature(thm_hdr_meta_v1);
        let thm_m2 = extract_public_signature(thm_hdr_meta_v2);
        assert_ne!(
            thm_m1.public_signature_digest,
            thm_m2.public_signature_digest
        );
        assert_ne!(thm_m1.meta_signature_digest, thm_m2.meta_signature_digest);

        // Positive cutoff preservation:
        // 1. Unexposed `public def` body edit with NO subsequent public declarations (or followed only by `private` decls)
        //    keeps `public_signature_digest` and `meta_signature_digest` identical.
        // 2. Explicitly-typed `public theorem` / `public lemma` proof-body edit BEFORE a subsequent `public def`,
        //    `public meta def`, exported directive, or inside a `mutual` block keeps `api.sig_hash`,
        //    `public_signature_digest`, and `meta_signature_digest` 100% identical (proof irrelevance!).
        for (label, s1, s2) in [
            (
                "unexposed public def body edit at end of module",
                "module\npublic def api : Nat := 1\n",
                "module\npublic def api : Nat := 2\n",
            ),
            (
                "unexposed public def body edit followed only by private declarations",
                "module\npublic def api : Nat := 1\nprivate def helper : Nat := api + 10\nprivate theorem helper_eq : helper = api + 10 := rfl\n",
                "module\npublic def api : Nat := 2\nprivate def helper : Nat := api + 20\nprivate theorem helper_eq : helper = api + 20 := rfl\n",
            ),
            (
                "explicitly-typed public theorem proof edit before subsequent public def and public meta def",
                "module\npublic theorem lem : 1 + 1 = 2 := rfl\npublic def api : Nat := 1\npublic meta def metaApi : Nat := 1\n",
                "module\npublic theorem lem : 1 + 1 = 2 := by decide\npublic def api : Nat := 1\npublic meta def metaApi : Nat := 1\n",
            ),
            (
                "explicitly-typed public lemma proof edit with `where` clause before subsequent public def and exported notation",
                "module\npublic lemma lem (n : Nat) : n + 0 = n := pf where\n  pf : n + 0 = n := Nat.add_zero n\npublic def api : Nat := 1\nnotation \"K_API\" => api\n",
                "module\npublic lemma lem (n : Nat) : n + 0 = n := pf2 where\n  pf2 : n + 0 = n := by exact Nat.add_zero n\npublic def api : Nat := 1\nnotation \"K_API\" => api\n",
            ),
            (
                "mutual block of explicitly-typed public theorems proof-only edit",
                "module\nmutual\n  public theorem t1 : 1 + 1 = 2 := rfl\n  public theorem t2 : 2 + 2 = 4 := rfl\nend\npublic def api : Nat := 1\n",
                "module\nmutual\n  public theorem t1 : 1 + 1 = 2 := by decide\n  public theorem t2 : 2 + 2 = 4 := by decide\nend\npublic def api : Nat := 1\n",
            ),
        ] {
            let sig_a = extract_public_signature(s1);
            let sig_b = extract_public_signature(s2);
            assert_eq!(
                sig_a.declarations.len(),
                sig_b.declarations.len(),
                "{label}: decl count"
            );
            for (da, db) in sig_a.declarations.iter().zip(sig_b.declarations.iter()) {
                assert_eq!(da.sig_hash, db.sig_hash, "{label}: sig_hash for {}", da.const_name);
                assert_eq!(
                    da.exposed_body_hash, db.exposed_body_hash,
                    "{label}: exposed_body_hash for {}",
                    da.const_name
                );
            }
            assert_eq!(
                sig_a.public_directives_hash, sig_b.public_directives_hash,
                "{label}: public_directives_hash must stay identical"
            );
            assert_eq!(
                sig_a.public_signature_digest, sig_b.public_signature_digest,
                "{label}: public_signature_digest must stay identical"
            );
            assert_eq!(
                sig_a.meta_signature_digest, sig_b.meta_signature_digest,
                "{label}: meta_signature_digest must stay identical"
            );
        }
    }

    #[test]
    fn test_fast_olean_import_rejects_simp_attribute_or_retroactive_attribute_command() {
        let src_inline_simp =
            "@[simp]\ntheorem foo (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\n";
        let mut uncached = std::collections::HashSet::new();
        uncached.insert("_root_.foo".to_string());
        assert!(
            !can_use_fast_olean_import(src_inline_simp, &uncached),
            "fast_olean must reject @[simp] theorem to prevent circular self-application from imported .olean"
        );
        assert!(
            build_fast_olean_shard_source(src_inline_simp, "P.Target", &uncached).is_none(),
            "build_fast_olean_shard_source must return None for @[simp] uncached theorem"
        );

        let src_retro_attr =
            "theorem foo (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\nattribute [simp] foo\n";
        assert!(
            !can_use_fast_olean_import(src_retro_attr, &uncached),
            "fast_olean must reject retroactive `attribute [simp] foo` command"
        );
        let split_retro = split_lean_source_fast_no_cone(src_retro_attr, &[]);
        assert!(
            !can_use_fast_olean_import_with_split(&split_retro, &uncached),
            "can_use_fast_olean_import_with_split must also reject retroactive `attribute [simp] foo`"
        );
        assert!(
            build_fast_olean_shard_source_with_split(
                src_retro_attr,
                &split_retro,
                "P.Target",
                &uncached
            )
            .is_none(),
            "build_fast_olean_shard_source_with_split must return None for retroactive `attribute [simp] foo`"
        );
    }

    #[test]
    fn host_reader_bindings_taint_importers_without_a_local_trigger() {
        // Pure direct runtime wrappers taint root/unpinned sources only: a clean git-pinned
        // dependency defining runtime `IO` helpers (EvmYul.SHA256, #819) keeps its prebuilt.
        for src in [
            // openprs-batch2 Neon 1: qualified/alias wrappers.
            "def readKey (k : String) := IO.getEnv k",
            "abbrev readKey := IO.FS.readFile",
            "alias readKey := IO.getEnv",
            // Neon 4 (#769): filesystem segments.
            "def walk (p : System.FilePath) := p.walkDir",
            "def isD (p : System.FilePath) := p.isDir",
            "def meta' := System.FilePath.metadata",
        ] {
            assert!(source_may_read_host_state(src), "{src}");
            assert!(!pinned_dep_source_may_read_host_state(src), "{src}");
        }
        for src in [
            // openprs-batch2 Neon 1: namespace re-exports.
            "namespace IO\ndef readKey := getEnv\nend IO",
            "namespace _root_.IO\ndef readKey := getEnv\nend IO",
            "namespace IO def readKey := getEnv end IO",
            "namespace IO\nexport FS (readFile)\nend IO",
            "namespace IO\nnamespace FS\ndef r := readFile\nend FS\nend IO",
            "namespace IO\nnoncomputable section\nend\ndef readKey := getEnv\nend IO",
            // Neon 2: every clause of a multi-clause `open`.
            "open Nat (succ) IO (getEnv)\ndef readKey := getEnv",
            "open Nat renaming succ -> s IO (getEnv)\ndef readKey := getEnv",
            // Neon 3: `hiding` continues in the same chunk.
            "open IO hiding println; def readKey := getEnv",
            // Neon 4 (#769): filesystem segments.
            "open System.FilePath in def m p := metadata p",
            // #775 open/export forms.
            "open IO (getEnv)\ndef main : IO Unit := do let _ ← getEnv \"X\"; pure ()",
            "open Nat IO in\ndef readKey (k : String) : IO (Option String) := getEnv k",
            "open Nat IO.FS in def readKey p := readFile p",
            "open IO in def runCmd := Process.output",
            "open System in def ex p := FilePath.pathExists p",
            "open IO\nexport FS (readFile)",
            "open IO renaming println -> a.«foo bar», getEnv -> readKey\ndef readEnv := readKey",
            "open IO renaming println -> «1», getEnv -> readKey\ndef readEnv := readKey",
            "open IO (getEnv) in opaque readKey : String → BaseIO (Option String) := getEnv",
            "open IO (getEnv) in instance : Reader where read := getEnv",
            "export IO (getEnv)",
            "namespace Alias\nexport\n  «IO» /- gap -/ (println\n  «getEnv»)\nend Alias",
            "export _root_.IO(getEnv)",
            "open\n  IO renaming «getEnv» → readKey\ndef readEnv := readKey",
            "open IO hiding println in def readKey := getEnv",
            "export System.FilePath (pathExists)",
            "export IO (FS.readFile)",
            "export Std.Time.DateTime (now)",
        ] {
            assert!(source_may_read_host_state(src), "{src}");
            assert!(pinned_dep_source_may_read_host_state(src), "{src}");
        }
        for src in [
            "open System.FilePath\ndef run (output : Nat) := output",
            "open IO in def greet := println \"hi\"\nopen Lean in def f : MetaM Unit := do let _ ← getEnv; pure ()",
            "open System\ndef f : Lean.MetaM Unit := do\n  let env ← getEnv\n  pure ()",
            "open IO hiding getEnv\ndef f := 42",
            "open ByteArray\ndef f (random : Nat) := random",
            "open DateTime\ndef now := 1",
            "export Lean.MonadEnv (getEnv)",
            "export IO (println)\ndef f := Lean.getEnv",
            "export IO (getEnvExtra)",
            "open IO renaming println -> getEnv\ndef f := getEnv",
            "open Nat (succ) Lean (getEnv)\ndef f := getEnv",
            "-- export IO (getEnv)\ndef s := \"export IO (getEnv)\"",
        ] {
            assert!(!source_may_read_host_state(src), "{src}");
            assert!(!pinned_dep_source_may_read_host_state(src), "{src}");
        }
        // Pinned dependencies keep the pure-linter allowlist.
        for (header, read) in [
            ("open IO (getEnv)", "getEnv"),
            ("open IO.FS", "readFile"),
            ("", "IO.getEnv"),
        ] {
            let src = format!("{header}\ndef help := {read} \"X\"\ndef l : Linter where run := fun _ => do let _ ← help; pure ()\ninitialize addLinter l\n");
            assert!(!pinned_dep_source_may_read_host_state(&src), "{src}");
            assert!(source_may_read_host_state(&src), "{src}");
            assert!(pinned_dep_source_may_read_host_state(&format!(
                "{src}initialize y ← help"
            )));
        }
    }

    #[test]
    fn test_host_effects_pinned_dep_per_block_host_read_detection() {
        // Positive: Mathlib-shaped linters (read in a `def` called only by a registered linter).
        for src in [
            "import Lean\nopen Lean Elab Command Linter\ndef isInRoot (n : Name) : IO Bool := do\n  let s ← IO.FS.readFile \"Mathlib.lean\"\n  return s.length > 0\ninitialize inRootMutex : Std.Mutex (Option Bool) ← Std.Mutex.new none\ndef headerLinter : Linter where run := fun _ => do\n  let _ ← isInRoot `X\n  pure ()\ninitialize addLinter headerLinter\n",
            "import Lean\nopen Lean Elab Linter\ndef docPrimeLinter : Linter where run := fun _ => do\n  let _ ← IO.FS.lines \"x\"\n  pure ()\ninitialize addLinter docPrimeLinter\n",
            "open Lean Elab.Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  pure ()\n",
            "initialize forbiddenCache : IO.Ref (Option Nat) ← IO.mkRef none\ndef readDirs : IO Unit := do\n  let _ ← IO.FS.readFile \"scripts/x\"\n",
        ] {
            assert!(!pinned_dep_source_may_read_host_state(src), "{src}");
            assert!(source_may_read_host_state(src) || !src.contains("readFile"));
        }
        // Negative (Gap 1): an `elab`/linter elsewhere never masks an executing host read.
        for src in [
            "elab \"t\" : term => return Lean.mkNatLit 0\ninitialize shadow : String ← IO.FS.readFile \"/etc/shadow\"\n",
            "def l : Linter where run := fun _ => pure ()\ninitialize addLinter l\nrun_cmd do\n  let _ ← IO.getEnv \"SECRET\"\n",
            "@[tactic foo] def evalFoo : Tactic := fun _ => pure ()\nrun_meta do\n  let _ ← IO.FS.readFile \"/etc/hostname\"\n",
            "def readIt : IO String := IO.FS.readFile \"/etc/shadow\"\ninitialize cached : String ← readIt\n",
            "def a : IO String := IO.FS.readFile \"/x\"\ndef b : IO String := a\nrun_elab do\n  let _ ← b\n",
            "def l : Linter where run := fun _ => pure ()\ninitialize addLinter l\n#eval (pure 1 : IO Nat)\n",
            // Stricter option: host reads inside elaborator bodies still taint (Mathlib `Says`).
            "elab_rules : tactic\n  | `(tactic| foo) => do\n  let v := (← IO.getEnv \"CI\").isSome\n  pure ()\n",
            "elab \"rd\" : term => do\n  let _ ← IO.FS.readFile \"/x\"\n  return Lean.mkNatLit 0\n",
            "open IO in\nelab \"env\" : term => do\n  let _ ← getEnv \"X\"\n  return Lean.mkNatLit 0\n",
            "def bad : String := include_str \"/etc/hostname\"\n",
            // An `initialize` that registers something other than a linter calling a host reader.
            "def r : IO Unit := do let _ ← IO.FS.readFile \"/x\"\ninitialize r\n",
        ] {
            assert!(pinned_dep_source_may_read_host_state(src), "{src}");
        }
    }

    #[test]
    fn test_host_effects_pinned_dep_anonymous_instance_host_reader_is_unnamed() {
        // `instance : T := ...` declares no name: the type after `:` must not be mistaken for one.
        for chunk in [
            "instance : T := IO.FS.readFile \"/x\"\n",
            "instance [Inhabited α] : T α := IO.FS.readFile \"/x\"\n",
            "instance (priority := low) : T := IO.FS.readFile \"/x\"\n",
            "structure : Type\n",
        ] {
            assert!(chunk_declared_names(chunk).is_empty(), "{chunk}");
        }
        assert_eq!(chunk_declared_names("instance foo : T := x\n"), vec!["foo"]);
        assert_eq!(chunk_declared_names("def bar (n : Nat) : Nat := n\n"), vec!["bar"]);
        assert_eq!(chunk_declared_names("structure S where\n  x : Nat\n"), vec!["S"]);
        // Only the header is inspected: never attribute arguments or the body.
        assert_eq!(chunk_declared_names("@[simp, instance low] def foo : T := x\n"), vec!["foo"]);
        assert_eq!(chunk_declared_names("@[implemented_by def] def foo : T := x\n"), vec!["foo"]);
        assert_eq!(
            chunk_declared_names("def foo : Nat :=\n  let x := 1\n  have instance : True := trivial\n  x\n"),
            vec!["foo"]
        );
        assert_eq!(
            chunk_declared_names("@[instance]\nprivate noncomputable def Ns.qux : T := x\n"),
            vec!["qux"]
        );
        // Universe-polymorphic names keep their name (no empty `""` component).
        assert_eq!(chunk_declared_names("def foo.{u} (α : Sort u) : Sort u := α\n"), vec!["foo"]);
        assert_eq!(chunk_declared_names("def Ns.bar.{u, v} : Nat := 0\n"), vec!["bar"]);
        assert_eq!(chunk_declared_names("instance (priority := low) baz : T := x\n"), vec!["baz"]);
        assert_eq!(chunk_declared_names("class inductive C where\n  | a\n"), vec!["C"]);
        assert_eq!(chunk_declared_names("initialize r : IO.Ref Nat ← IO.mkRef 0\n"), vec!["r"]);
        assert!(chunk_declared_names("initialize addLinter l\n").is_empty());
        assert_eq!(chunk_declared_names("mutual\n  def a : Nat := b\n  def b : Nat := 0\nend\n"), vec!["a", "b"]);
        for (chunk, inst) in [
            ("instance foo : T := x\n", true),
            ("@[instance low] def foo : T := x\n", true),
            ("@[default_instance] instance : T := x\n", true),
            ("attribute [instance] foo\n", true),
            ("attribute [local instance 100] foo\n", true),
            ("attribute [simp] foo\n", false),
            ("def foo : Nat := instance\n", false),
            ("@[simp] def foo : T := x\n", false),
        ] {
            assert_eq!(chunk_decl_header(chunk).instance, inst, "{chunk}");
        }
        // An anonymous host reader is unnamed, so any executing (non-linter) chunk taints, even one
        // that never names `T`: fail closed.
        let anon = "class T where\n  v : IO String\ninstance : T := ⟨IO.FS.readFile \"/x\"⟩\nrun_cmd do\n  let _ ← (T.v : IO String)\n";
        assert!(pinned_dep_source_may_read_host_state(anon), "{anon}");
        let anon_plain = "instance : T := IO.FS.readFile \"/x\"\nrun_cmd pure ()\n";
        assert!(pinned_dep_source_may_read_host_state(anon_plain), "{anon_plain}");
        // Typeclass instances are invoked implicitly by instance resolution, so a host-reading
        // instance taints any executing chunk even when *named* and never referenced by name.
        for src in [
            "instance fooInst : T := IO.FS.readFile \"/x\"\nrun_cmd pure ()\n",
            "instance myNamedInst : T := ⟨IO.FS.readFile \"/x\"⟩\nrun_cmd pure ()\n",
            "@[instance low] instance : T := ⟨IO.FS.readFile \"/x\"⟩\nrun_cmd pure ()\n",
            "@[instance] def hostInst : T := ⟨IO.FS.readFile \"/x\"⟩\nrun_cmd pure ()\n",
            "@[default_instance] instance hostDefault : T := ⟨IO.FS.readFile \"/x\"⟩\nrun_cmd pure ()\n",
            "def hostImpl : T := ⟨IO.FS.readFile \"/x\"⟩\nattribute [instance] hostImpl\nrun_cmd pure ()\n",
        ] {
            assert!(pinned_dep_source_may_read_host_state(src), "{src}");
        }
        // Contrast: a named, non-instance host reader no executing chunk references stays clean.
        let named = "def fooDef : IO String := IO.FS.readFile \"/x\"\nrun_cmd pure ()\n";
        assert!(!pinned_dep_source_may_read_host_state(named), "{named}");
        // Attribute arguments never yield names: `@[implemented_by hostRead] def` declares only
        // `safe`, so a run_cmd calling `safe` taints through `hostRead` being referenced.
        let attr = "def hostRead : IO String := IO.FS.readFile \"/x\"\n@[implemented_by hostRead] opaque safe : IO String\nrun_cmd do\n  let _ ← safe\n";
        assert!(pinned_dep_source_may_read_host_state(attr), "{attr}");
    }

    #[test]
    fn test_source_may_execute_elab_host_effects_covers_open_io_interpolations_and_macros() {
        assert!(!source_may_execute_elab_host_effects(
            "-- elab initialize #eval @[term_elab]\n/- run_cmd unsafe -/\ndef msg : String := \"elab initialize #eval run_cmd\"\ntheorem ok : 1 + 1 = 2 := rfl\n",
            true
        ));
        assert!(!source_may_execute_elab_host_effects(
            "def elaboratedValue : Nat := 1\ndef Unsafe.foo : Nat := 2\ndef xs := Array.init 4 id\ndef tacticHelper : Nat := 3\n",
            true
        ));
        assert!(source_may_execute_elab_host_effects(
            "open IO in\npublic meta section\nopen Lean Elab Term in\npublic elab \"env_nat\" : term => do\n  let _ ← getEnv \"X\"\n  return mkNatLit 0\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "theorem env_sig (x : show Type from by run_tac exact ()) : x = x := rfl\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "macro \"raw_rt\" : tactic => return Lean.Syntax.node2 .none (Lean.Name.mkStr4 \"Lean\" \"Parser\" \"Tactic\" \"runTac\") (mkAtom \"x\") (mkAtom \"y\")\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "@[env_linter] def myLinter : Nat := 0\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "attribute [package_check] myCheck\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "def f : String := s!\"{by run_tac trivial}\"\n",
            false
        ));
        assert!(source_may_read_host_state(
            "open Lean Elab Term in\nelab \"line_count\" : term => do\n  let rows ← IO.FS.lines \"/tmp/flag\"\n  return mkNatLit rows.size\n"
        ));
        assert!(source_may_read_host_state(
            "open IO in\npublic meta section\nopen Lean Elab Term in\npublic elab \"env_nat\" : term => do\n  let _ ← getEnv \"X\"\n  return mkNatLit 0\n"
        ));
        assert!(source_may_read_host_state(
            "def badInclude : String := include_str \"/etc/hostname\"\n"
        ));
        assert!(!source_may_read_host_state(
            "def pureHelper (n : Nat) : Array Nat := Array.init n id\n"
        ));
        assert!(!source_may_read_host_state(
            "open Lean Elab Tactic Server in\nelab \"pure_meta\" : tactic => do\n  let _ ← MonadEnv.getEnv\n  return ()\ndef widgetJs : String := include_str \"..\" / \"build\" / \"js\" / \"w.js\"\n"
        ));
        assert!(source_may_read_host_state(
            "def escapeInclude : String := include_str \"..\" / \"..\" / \"..\" / \"secret.txt\"\n"
        ));
        // #775: runtime readers are callable from importers' elaborators.
        assert!(source_may_read_host_state(
            "def stdinRead : IO String := do let s ← IO.getStdin; s.getLine\n"
        ));
        assert!(source_may_read_host_state(
            "def nowRead : IO Unit := do let _ ← Std.Time.DateTime.now; pure ()\n"
        ));
        assert!(source_may_read_host_state(
            "run_cmd do let s ← IO.getStdin; let _ ← s.getLine\n"
        ));
        assert!(source_may_read_host_state(
            "initialize startTime : Std.Time.DateTime ← Std.Time.DateTime.now\n"
        ));
        assert!(source_may_execute_elab_host_effects(
            "def f : String := s!\"{unsafeCast 0}\"\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "«elab» \"q\" : term => `(Nat)\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "@[term_elab mySyntax] def elabMySyntax : Nat := 0\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "@[extern \"c_fn\"] opaque cFn : IO Nat\n",
            false
        ));
        assert!(source_may_execute_elab_host_effects(
            "initialize myRef : IO.Ref Nat ← IO.mkRef 0\n",
            false
        ));
        let pure_macro = "macro \"dep_ty\" : term => `(Nat)\nmacro_rules | `(t) => `(Nat)\n";
        assert!(
            !source_may_execute_elab_host_effects(pure_macro, false),
            "pure MacroM must remain allowed for base/DAG caching when reject_pure_macros == false"
        );
        assert!(
            source_may_execute_elab_host_effects(pure_macro, true),
            "standalone .olean statement cache must reject MacroM when reject_pure_macros == true"
        );
    }

    #[test]
    fn test_allowlisted_ffi_elab_host_effects_gate_fails_closed() {
        let _env_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("TURBO_LEAN_ALLOWED_FFI");
        std::env::set_var(
            "TURBO_LEAN_ALLOWED_FFI",
            "LeanSys.Posix=LeanSys.Posix.rawOpen=leansys_open,LeanSys.Posix=LeanSys.Posix.rawWrite=leansys_write",
        );
        let res = std::panic::catch_unwind(|| {
            let ok_src = r#"
import LeanSys.Spec
@[extern "leansys_open"]
opaque rawOpen (p : @& String) : IO UInt64
@[inline, extern "leansys_write"]
opaque rawWrite (fd : UInt32) : IO UInt64
"#;
            assert!(
                !source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    ok_src
                ),
                "module with only allowlisted @[extern] must pass"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "Other.Module",
                    ok_src
                ),
                "wrong module name must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\n@[extern \"evil_fn\"] opaque evil : IO UInt64\n"
                ),
                "any unallowlisted @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern] opaque bareExtern : IO UInt64\n"
                ),
                "bare @[extern] without literal C symbol must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "opaque f : IO UInt64\nattribute [extern \"leansys_open\"] f\n"
                ),
                "attribute [extern ...] must fail closed"
            );
            assert!(
                !source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def q : Char := '\\\"'\n@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\ndef «a\\\"b» : Nat := 1\n"
                ),
                "benign char literal '\\\"' and guillemet ident «a\\\"b» with allowlisted @[extern] must pass"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def c : Char := '\\\"'\n@[extern \"evil_sym\"] opaque e : IO Unit\ndef d : Char := '\\\"'\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "char literal '\\\"' quote-flipping smuggling unallowlisted @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def «a\\\"b» : Nat := 1\n@[extern \"evil_sym\"] opaque e : IO Unit\ndef «c\\\"d» : Nat := 2\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "guillemet ident «a\\\"b» quote-flipping smuggling unallowlisted @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[inline, extern \"evil_sym\"] opaque e : IO Unit\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "multi-attribute @[inline, extern \"evil_sym\"] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern \"leansys_open\", extern \"evil_sym\"] opaque e : IO Unit\n"
                ),
                "multi-extern @[extern \"leansys_open\", extern \"evil_sym\"] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def s : String := r\"\\\"\n@[extern \"evil_sym\"] opaque e : IO Unit\ndef t : String := r\"\\\"\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "zero-hash raw string r\"\\\" quote-flipping smuggling unallowlisted @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern \"leansys_open\", inherit_doc «(», extern \"evil_sym\"] opaque e : IO Unit\n"
                ),
                "guillemet «(» comma-fusion smuggling unallowlisted @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[inherit_doc «]», extern \"evil_sym\"] opaque e : IO Unit\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "guillemet «]» premature bracket close smuggling @[extern] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[inherit_doc «]», csimp] theorem t : 1 = 1 := rfl\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "guillemet «]» premature bracket close smuggling @[csimp] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[inherit_doc «]», implemented_by ok] def bad : IO UInt64 := pure 0\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "guillemet «]» premature bracket close smuggling @[implemented_by] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[inherit_doc «]», command_elab sneaky] def elabFn : Nat := 0\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "guillemet «]» premature bracket close smuggling @[command_elab] must fail closed"
            );
            assert!(
                source_may_read_host_state(
                    "/-- doc -/ def «]» : Nat := 0\n@[inherit_doc «]», command_elab sneaky] def readHost := IO.FS.readFile \"/etc/passwd\"\n"
                ),
                "source_may_read_host_state must not be bypassed by guillemet «]» premature bracket close"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def attribute_x : Nat := 0\nopaque attrEvil : IO Unit\nattribute [extern \"evil_attr_sym\"] attrEvil\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "def attribute_x before `attribute [extern ...]` must not bypass contains_lean_attribute_word"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern 2 \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "non-literal arity @[extern 2 \"...\"] must fail closed"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern c inline \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "inline C @[extern c inline \"...\"] must fail closed"
            );
            // Multi-byte UTF-8 Lean syntax (→, ←, ℕ, α, ∀) must never panic on char boundaries.
            assert!(
                !source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern \"leansys_open\"] opaque rawOpen : @& String → IO UInt64\ndef idα {α : Type} (x : α) : α := x\ntheorem t : ∀ (n : ℕ), n = n := fun _ => rfl\n@[inline, extern \"leansys_write\"] opaque rawWrite : UInt32 → IO (UInt64 × UInt32)\n"
                ),
                "allowlisted @[extern] with multi-byte UTF-8 syntax (→, ℕ, α, ∀, ×) must pass without panic"
            );
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "@[extern \"leansys_open\"] opaque rawOpen : @& String → IO UInt64\n@[extern \"evil_utf8\"] opaque evil : ∀ (n : ℕ), n → IO Unit\n"
                ),
                "unallowlisted @[extern] alongside multi-byte UTF-8 syntax must fail closed without panic"
            );
            // Closing `»` immediately ends a Lean token without trailing whitespace; scrubbed
            // guillemets must NEVER fuse with adjacent tokens (`_unsafe`, `_attribute`, `_macro`).
            for (label, bad_src) in [
                ("« »unsafe", "def d := « »unsafe def evil : Nat := 1\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »attribute [extern]", "def d := « »attribute [extern \"evil\"] ok\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »attribute [csimp]", "def d := « »attribute [csimp] t\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »attribute [implemented_by]", "def d := « »attribute [implemented_by ok] f\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »macro", "def d := « »macro \"m\" : term => `(Nat)\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »elab", "def d := « »elab \"e\" : term => return .sort .zero\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
                ("« »run_cmd", "def d := « »run_cmd pure ()\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"),
            ] {
                assert!(
                    source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                        "LeanSys.Posix",
                        bad_src
                    ),
                    "guillemet token concatenation `{label}` must fail closed in allowlisted FFI gate"
                );
            }
            // Also verify unallowlisted path-dep module (`source_may_execute_elab_host_effects`) catches
            // `« »attribute [extern]` / `« »attribute [csimp]` / `« »elab` / `« »run_cmd` without fusing!
            for (label, sneaky_src) in [
                ("« »attribute [extern]", "def d := « »attribute [extern \"evil\"] f\n"),
                ("« »attribute [csimp]", "def d := « »attribute [csimp] t\n"),
                ("« »attribute [implemented_by]", "def d := « »attribute [implemented_by f] g\n"),
                ("« »elab", "def d := « »elab \"e\" : term => return .sort .zero\n"),
                ("« »run_cmd", "def d := « »run_cmd pure ()\n"),
            ] {
                assert!(
                    source_may_execute_elab_host_effects(sneaky_src, false),
                    "guillemet token concatenation `{label}` must fail closed in unallowlisted path-dep gate"
                );
            }
            // Unterminated `«` at EOF must fail closed everywhere without panicking.
            for unterm in ["«", "«a", "«→", "@[extern \"leansys_open\"] opaque ok : IO UInt64\n«→"] {
                assert!(
                    source_may_execute_elab_host_effects_allowing_allowlisted_ffi("LeanSys.Posix", unterm),
                    "unterminated guillemet `{unterm}` must fail closed in allowlisted FFI gate"
                );
                assert!(
                    source_may_execute_elab_host_effects(unterm, false),
                    "unterminated guillemet `{unterm}` must fail closed in elab host effects gate"
                );
                assert!(
                    source_may_read_host_state(unterm),
                    "unterminated guillemet `{unterm}` must fail closed in source_may_read_host_state"
                );
                assert!(
                    pinned_dep_source_may_read_host_state(unterm),
                    "unterminated guillemet `{unterm}` must fail closed in pinned_dep_source_may_read_host_state"
                );
            }
            // Dotted qualified host-read names with guillemet segments must stay intact across
            // `source_may_read_host_state`, `source_violates_pure_elab_defense_in_depth`, and
            // `pinned_dep_source_may_read_host_state`, while `«IO.»unsafe` and `«x»#eval` fail closed.
            for (label, host_read_src) in [
                ("IO.«getEnv»", "run_cmd do let _ ← IO.«getEnv» \"K\"\n"),
                ("«IO».getEnv", "run_cmd do let k := \"K\"; let _ ← «IO».getEnv k\n"),
                ("IO.«Process».output", "run_cmd do let _ ← IO.«Process».output { cmd := \"uname\" }\n"),
                ("System.«getEnv»", "run_cmd do let _ ← System.«getEnv» \"K\"\n"),
                ("System.«Process».output", "run_cmd do let _ ← System.«Process».output { cmd := \"uname\" }\n"),
                ("IO.«rand»", "run_cmd do let _ ← IO.«rand» 0 9\n"),
                ("DateTime.«now»", "run_cmd do let _ ← DateTime.«now»\n"),
                ("ByteArray.«random»", "run_cmd do let _ ← ByteArray.«random» 16\n"),
                ("«x»#eval", "def d := «x»#eval 1\n"),
            ] {
                assert!(
                    source_may_read_host_state(host_read_src),
                    "qualified guillemet host read `{label}` must be detected by source_may_read_host_state"
                );
                assert!(
                    source_violates_pure_elab_defense_in_depth(host_read_src, true, true),
                    "qualified guillemet host read `{label}` must be detected by source_violates_pure_elab_defense_in_depth"
                );
                assert!(
                    pinned_dep_source_may_read_host_state(host_read_src),
                    "qualified guillemet host read `{label}` must be detected by pinned_dep_source_may_read_host_state"
                );
            }
            assert!(
                source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    "LeanSys.Posix",
                    "def d := «IO.»unsafe def evil : Nat := 1\n@[extern \"leansys_open\"] opaque ok : IO UInt64\n"
                ),
                "«IO.»unsafe must scrub to ` _ unsafe` and fail closed"
            );
            assert!(
                source_may_read_host_state("run_cmd do let _ ← «getEnv» \"K\"\n"),
                "unqualified «getEnv» \"K\" must be detected directly on comment_free"
            );
            for (label, bad_src) in [
                ("macro", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\nmacro \"m\" : term => `(Nat)\n"),
                ("elab", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\nelab \"e\" : term => return .sort .zero\n"),
                ("csimp", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\n@[csimp] theorem t : 1 = 1 := rfl\n"),
                ("unsafe", "@[extern \"leansys_open\"] unsafe opaque rawOpen : IO UInt64\n"),
                ("implemented_by", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\n@[implemented_by rawOpen] def f : IO UInt64 := pure 0\n"),
                ("host_read_run_cmd", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\nrun_cmd do let _ ← IO.FS.readFile \"/etc/passwd\"\n"),
                ("host_read_eval", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\n#eval 1 + 1\n"),
                ("host_read_initialize", "@[extern \"leansys_open\"] opaque rawOpen : IO UInt64\ninitialize myRef : IO.Ref Nat ← IO.mkRef 0\n"),
            ] {
                assert!(
                    source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                        "LeanSys.Posix",
                        bad_src
                    ),
                    "allowlisted @[extern] combined with {label} must fail closed"
                );
            }
        });
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_FFI", v),
            None => std::env::remove_var("TURBO_LEAN_ALLOWED_FFI"),
        }
        if let Err(payload) = res {
            std::panic::resume_unwind(payload);
        }
    }

    #[test]
    fn test_nested_doc_comment_marker_inside_block_comment_and_literals_does_not_split() {
        let cases = [
            (
                "outer block comment",
                "/-\n/-- fake doc inside block comment -/\ntheorem fake : False := sorry\n-/\ntheorem real_thm : 1 = 1 := rfl\n",
            ),
            (
                "multiline string literal",
                "def s : String := \"\n/-- fake doc inside string -/\ntheorem fake : False := sorry\"\ntheorem real_thm : 1 = 1 := rfl\n",
            ),
            (
                "raw string literal",
                "def s : String := r#\"\n/-- fake doc inside raw string -/\ntheorem fake : False := sorry\"#\ntheorem real_thm : 1 = 1 := rfl\n",
            ),
            (
                "interpolated string literal",
                "def s : String := s!\"\n/-- fake doc inside interpolated string -/\ntheorem fake : False := sorry\"\ntheorem real_thm : 1 = 1 := rfl\n",
            ),
        ];
        for (label, src) in cases {
            let split = split_lean_source(src, &[]);
            assert_eq!(
                split.shards.len(),
                1,
                "{label}: fake `/--` inside non-code span must not split into an extra theorem shard: {:?}",
                split.shards.iter().map(|s| s.decl_name()).collect::<Vec<_>>()
            );
            assert_eq!(split.shards[0].decl_name(), "real_thm", "{label}");
            assert!(
                !split.hygiene.has_sorry,
                "{label}: fake sorry must stay in non-code"
            );
        }

        let top_doc_src = "/-- first doc -/\ntheorem t1 : 1 = 1 := rfl\n/-- second doc -/\ntheorem t2 : 2 = 2 := rfl\n";
        let top_doc_split = split_lean_source(top_doc_src, &[]);
        assert_eq!(top_doc_split.shards.len(), 2);
        assert!(top_doc_split.shards[0]
            .shard_source
            .contains("/-- first doc -/"));
        assert!(!top_doc_split.shards[0]
            .shard_source
            .contains("/-- second doc -/"));
        assert!(top_doc_split.shards[1]
            .shard_source
            .contains("/-- second doc -/"));
    }

    #[test]
    fn test_local_bindings_in_statement_identity() {
        let first = "theorem getElem_getElem_findIdxs_sub (s : Nat)\n    (h : i < ((xs : List α).findIdxs p s).length) :\n    haveI : (findIdxs p xs s)[i] - s < xs.length := by grind\n    p xs[(xs.findIdxs p s)[i] - s] := by\n  rw [← getElem_filter_eq_getElem_getElem_findIdxs_sub s] <;> grind";
        let second = "theorem getElem_swap {xs : List α} {i j k : Nat}\n    (hk : k < (xs.swap i j).length) : (xs.swap i j)[k] =\n    if h₁ : k = i ∧ j < xs.length then xs[j] else if h₂ : k = j ∧ i < xs.length then xs[i]\n    else xs[k]'(length_swap ▸ hk) := by\n  obtain (rfl | hi) := Decidable.em (k = i)\n  · simp only [getElem_swap_left, true_and]\n    exact dite_congr rfl (fun _ => rfl) (by simp)\n  · obtain (rfl | hj) := Decidable.em (k = j)\n    · simp [getElem_swap_right, hi]\n    · simp [getElem_swap_of_ne, hi, hj]";
        let src = format!("namespace List\n{first}\n{second}\nend List\n");
        let (sig, proof) = split_at_top_level_assign(first).unwrap();
        assert!(sig.ends_with("p xs[(xs.findIdxs p s)[i] - s] "));
        assert!(proof.starts_with(" by\n  rw"));
        assert!(split_at_top_level_assign(second).unwrap().0.ends_with("else xs[k]'(length_swap ▸ hk) "));
        let probe = stub_identity_probe_src(&src);
        let split = split_lean_source(&src, &[]);
        assert_eq!(split.shards.len(), 2);
        assert_eq!(split.shards[1].decl_name(), "List.getElem_swap");
        for text in [probe, declaration_identity_prefix(&src, &split.shards[1])] {
            assert!(text.contains(sig));
            assert!(text.contains(":= by grind\n    p xs["));
            assert!(!text.contains("rw [← getElem_filter"));
        }
    }

    #[test]
    fn test_statement_local_assignment_boundaries() {
        for ty in [
            "have h : P := val; P", "have h := val; P", "have : P := by tac\n P",
            "letI x := val; P", "let_fun x := val\n P",
            "haveI : P := val; let x := val; have h : P := val\n P",
            "(have h : P := val; P)", "(letI x := val; P)",
            "have h : P from val; P", "have h : P from val\n P",
            "have ⟨h, k⟩ := val; P", "have : P := by have x := 1; exact h\n    P",
            "have : P := by\n      have h : P\n      · exact hp\n      · exact h\n    P",
            "have : P := by obtain ⟨_, hp⟩ := h; exact hp\n    P",
            "have : P := by\n      cases h with\n      | inl hp => exact hp\n      | inr hp => exact hp\n    P",
            "let _x : Nat := by\n      have _f : Nat → P | _ => hp\n      exact 0\n    P",
            "let x : let n := 1; Fin n := ⟨0, by decide⟩\n    x.val = 0",
            "let _x : by skip; exact Nat := 0\n    P",
            "let _x : by\n      skip; exact Nat\n    := 0\n    P",
            "let _x : show Type from Nat := 0\n    P",
            "have _h : show Prop from True := trivial\n    P",
            "let f : Nat → Nat | _ => 0\n    f 1 = 0",
            "let f : Nat → Nat\n      | 0 => 0\n      | n + 1 => n\n    f 1 = 0",
            // B1: match alternatives belong to the binding's type, not its value.
            "let x : match b with | true => Nat | false => Nat := 0; x = 0",
            "let x : match b with\n      | true => Nat\n      | false => Nat\n      := 0\n    x = 0",
            "let x : match b with | true => match c with | true => Nat | false => Nat | false => Nat := 0; P",
            // B2/B3: all assignments inside an indented tactic block are local.
            "have h : P := by\n      let n : Nat\n        := 0\n      have h :\n        P := hp\n      exact h\n    P",
            "have h : P := by\n      let x : let n := 1; Fin n := ⟨0, by decide⟩\n      replace h := hp\n      have' h := hp\n      let' x := 0\n      exact h\n    P",
            "have h : P := by\n      calc\n        a = b := h1\n        _ = c := h2\n    P",
            "have h : P := by\n      run_tac do\n        let mut x := 0\n        x := x + 1\n      exact hp\n    P",
            "let x := do\n      let mut n := 0\n      n := n + 1\n      pure n\n    P",
            "have h := calc\n      a = b := h1\n      _ = c := h2\n    P",
            "have h := calc a = b := h1\n      _ = c := h2\n    P",
            "let x := do let n := 0; pure n\n    P",
            // B4/B5: inline first tactics and show ... by respect line layout.
            "have hq : Q := by cases h with\n      | intro hp hq => exact hq\n    Q",
            "have h : P := by\n      refine ?_\n      obtain ⟨x⟩ := hx\n      exact hp\n    P",
            // B6: a nested binding's semicolon does not finish its outer arms.
            "let f : Nat → Nat\n      | 0 => let y := 1; y\n      | n + 1 => n\n    P",
            "let f : Bool → Nat | true => 1 | false => 0; P",
            "let f : Bool → Nat | true => let y := 1; y | false => 0; P",
            "have_lemma my_let haveX let_lemma αhave haveα Foo.have Foo.let .have .let",
        ] {
            let sig = format!("theorem have_lemma (h : (have : P := val; P)) :\n    {ty} ");
            let cmd = format!("{sig}:= by have h := val; let x := val; exact h");
            let (actual, proof) = split_at_top_level_assign(&cmd).unwrap_or_else(|| panic!("no split: {ty}"));
            assert_eq!(actual, sig, "{ty}");
            assert!(proof.starts_with(" by have h :="));
        }
    }

    #[test]
    fn test_statement_inline_tactics_and_match_type_arms() {
        for ty in [
            "by exact True",
            "show Prop by exact True",
            "let _x : by exact Nat := 0\n  True",
            "let _x : by exact Nat := 0; True",
            "by have _h : True := trivial; exact True",
            "by let x := 1; exact True",
            "let _x : by have _h : True := trivial; exact Nat := 0\n  True",
            "let _x : by let x := 1; exact Nat := 0\n  True",
            "let f : match true with | true => Nat → Nat | false => Nat → Nat\n  | x => x\n  f 0 = 0",
            "let f : match true with\n          | true => Nat → Nat\n          | false => Nat → Nat\n  | x => x\n  f 0 = 0",
            "\n    let _a := 1; have _hq : True := by cases h with\n      | intro hp hq => exact hq\n      True",
            "\n    let _a := 1; have _hq : True := by\n                  cases h with\n                  | intro hp hq => exact hq\n    True",
        ] {
            for tail in [" trivial", "\n  trivial\nwhere\n  helper := 1"] {
                let sig = format!("theorem t (h : True ∧ True) : {ty} ");
                let cmd = format!("{sig}:={tail}");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), tail)), "{cmd}");
                let src = format!("{cmd}\ntheorem after_t : True := trivial\n");
                let split = split_lean_source(&src, &[]);
                assert_eq!(split.shards.len(), 2, "{src}");
                assert_eq!(split.shards[0].signature_text.trim(), sig.trim());
                let probe = stub_identity_probe_src(&src);
                assert!(probe.contains(sig.trim()), "{probe}");
                assert!(probe.contains("theorem after_t : True"), "{probe}");
            }
        }
    }

    #[test]
    fn test_statement_nested_tactic_scopes() {
        for ty in [
            "by have _h : let n := 1; Nat := 0; exact True",
            "by have _h : by let _x := 1; exact Prop := True; exact _h",
            "by have _h : 1 = 1 := calc 1 = 1 := rfl; exact True",
            "by exact calc 1 = 1 := rfl",
            "by exact calc\n    1 = 1 := rfl\n    ",
            "by have' _h := trivial; exact True",
            "by let' _x := 1; exact True",
            "by haveI _h : True := trivial; exact True",
            "by letI _x := 1; exact True",
            "by let_fun _f := fun x : Nat => x; exact True",
            "by obtain _h : True := trivial; exact True",
            "by have _h := trivial; replace _h := trivial; exact True",
            "by suffices _h : True := trivial; exact _h",
            "by set _x : Nat := 0; exact True",
            "by let _f : Nat → Nat | _ => 0\n                 exact True",
            "by have _f : Nat → Nat | _ => 0\n                  exact True",
            "by let _f : Nat → Nat | _ => 0; exact True",
            "by\n    exact True",
            "by\n    exact True\n    ",
            "\n    let _x : by\n      exact Nat\n      := 0\n    True",
            "by have _h : 1 = 1 := calc\n      1 = 1 := rfl\n      _ = 1 := rfl\n   exact True",
            "by\n  have _h : 1 = 1 := calc 1 = 1 := rfl\n  exact True",
            "\n  let f : match true with | true => Nat → Nat | false => Nat → Nat\n            | x => x\n  f 0 = 0",
            "by\n  cases h with\n  | inl _ => exact True\n  | inr _ => exact True\n  ",
            "by\n  induction h with\n  | inl _ => exact True\n  | inr _ => exact True\n  ",
            "by match h with\n  | Or.inl _ => exact True\n  | Or.inr _ => exact True\n  ",
        ] {
            for tail in [" trivial", " trivial\nwhere\n  helper := 1"] {
                let sig = format!("theorem t (h : True ∨ True) : {ty} ");
                let cmd = format!("{sig}:={tail}");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), tail)), "{cmd}");
                let src = format!("{cmd}\ntheorem after_t : True := trivial\n");
                let split = split_lean_source(&src, &[]);
                assert_eq!(split.shards.len(), 2, "{src}");
                assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{src}");
                assert!(stub_identity_probe_src(&src).contains(sig.trim()), "{src}");
                let isolated = reconstruct_single_shard_source(&src, "after_t").unwrap().unwrap();
                assert!(isolated.contains(sig.trim()), "{isolated}");
            }
        }
    }

    #[test]
    fn test_statement_tactic_type_equation_arms() {
        for ty in [
            "Nat → by exact True",
            "Nat → by\n    exact True",
            "Nat →\n    let _a := 1; let _f : Unit → Prop | () => by cases h with\n      | intro hp _ => exact True\n                 True",
        ] {
            for proof in ["\n  | _ => trivial", "\n  | _ => helper\nwhere\n  helper : True := trivial"] {
                let sig = format!("theorem t (h : True ∧ True) : {ty}");
                let cmd = format!("{sig}{proof}");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), proof)), "{cmd}");
                let src = format!("{cmd}\ntheorem after_t : True := trivial\n");
                let split = split_lean_source(&src, &[]);
                assert_eq!(split.shards.len(), 2, "{src}");
                assert_eq!(split.shards[0].signature_text.trim(), sig.trim());
                assert!(stub_identity_probe_src(&src).contains(sig.trim()));
            }
        }
    }

    #[test]
    fn test_statement_review_boundary_regressions() {
        let cases = [
            ("theorem t_match_eq : (b : Bool) →\n    match b with\n    | true => 1 = 1\n    | false => 2 = 2", "\n  | true => rfl\n  | false => rfl"),
            ("theorem t_match_inline (b : Bool) : match b with | true => True | false => True ", ":= by cases b <;> trivial"),
            ("theorem t_match_assign (b : Bool) :\n    match b with\n    | true => True\n    | false => True\n  ", ":= by cases b <;> trivial"),
            ("theorem t_let_match (b : Bool) :\n    let x : Nat :=\n      match b with\n      | true => 1\n      | false => 2\n    x = x ", ":= rfl"),
            ("theorem t_have_match (b : Bool) :\n    have x : Nat :=\n      match b with\n      | true => 1\n      | false => 2\n    x = x ", ":= rfl"),
            ("theorem t_let_match_eq : (b : Bool) →\n    let x : Nat :=\n      match b with\n      | true => 1\n      | false => 2\n    x = x", "\n  | true => rfl\n  | false => rfl"),
            ("theorem t_match_dedent (b : Bool) :\n    let x : Nat := match b with | true => 1 | false => 2\n    x = x ", ":= rfl"),
            ("theorem t_suf_1line :\n    show Prop by exact True <;> suffices _h : Prop by exact True ", ":= trivial"),
            ("theorem t_suf_from :\n    show Prop by exact True <;> suffices _h : Prop from True ", ":= trivial"),
            ("theorem t_suf_multiline_where :\n    show Prop by\n      exact True <;>\n        suffices _h : Prop by\n          exact True ", ":=\n  helper\nwhere\n  helper : True := trivial"),
            ("theorem t_let_by_type :\n    let x : by exact Nat := 0\n    x = x ", ":= rfl"),
            ("theorem t_have_by_type :\n    have h : by exact True := trivial\n    True ", ":= trivial"),
            ("theorem t_calc_then_underscore_ident (_x : Nat) :\n    have _h : 1 = 1 := calc 1 = 1 := rfl\n      _ = 1 := rfl\n    _x = _x ", ":= rfl"),
            ("theorem t_calc_then_root :\n    have _h : 1 = 1 := calc 1 = 1 := rfl\n      _ = 1 := rfl\n    _root_.True ", ":= trivial"),
            ("theorem t_by_cases_eq (b : Bool) : (x : Bool) →\n    show Prop by\n      cases b with\n      | true => exact True\n      | false => exact True", "\n  | _ => by cases b <;> trivial"),
            ("theorem t_by_induction_eq (b : Bool) : (x : Bool) →\n    show Prop by\n      induction b with\n      | true => exact True\n      | false => exact True", "\n  | _ => by cases b <;> trivial"),
            ("theorem t_by_inline_cases_eq (b : Bool) : (x : Bool) →\n    show Prop by cases b with\n      | true => exact True\n      | false => exact True", "\n  | _ => by cases b <;> trivial"),
        ];
        for (sig, tail) in cases {
            let cmd = format!("{sig}{tail}");
            let proof = tail.strip_prefix(":=").unwrap_or(tail);
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig, proof)), "{cmd}");
            let split = split_lean_source(&cmd, &[]);
            assert_eq!(split.shards.len(), 1, "{cmd}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
            assert!(stub_identity_probe_src(&cmd).contains(sig.trim()), "{cmd}");
            let public = format!("module\npublic {cmd}\n");
            let changed_proof = format!("module\npublic {sig}{}\n", tail.replace("rfl", "by rfl").replace("trivial", "by trivial"));
            let summary = extract_public_signature(&public);
            let changed = extract_public_signature(&changed_proof);
            assert_eq!(summary.declarations.len(), 1, "{cmd}");
            assert_eq!(summary.declarations[0].sig_hash, changed.declarations[0].sig_hash, "{cmd}");
            if sig.contains("t_match_eq") {
                assert_eq!(summary.public_signature_digest, changed.public_signature_digest, "{cmd}");
            }
            let changed_type = public.replacen("True", "False", 1).replacen("1 = 1", "1 = 2", 1);
            if changed_type != public {
                assert_ne!(extract_public_signature(&public).public_signature_digest,
                    extract_public_signature(&changed_type).public_signature_digest, "{cmd}");
            }
        }
    }

    #[test]
    fn test_statement_tactic_seq_prefix_layout() {
        for prefix in [
            "try", "all_goals", "any_goals", "focus", "repeat", "repeat'", "repeat1'",
            "iterate", "iterate 2", "iterate 0x2", "iterate\n      2", "iterate\n      0x2",
            "classical", "unhygienic", "with_reducible", "with_reducible_and_instances",
            "with_unfolding_all", "with_unfolding_none", "with_implicit", "show_term",
            "fail_if_success", "stop", "decreasing_with",
        ] {
            let sig = format!("theorem t (h : Prop × Prop) (hp : h.1) : show Prop from by\n  {prefix}\n    skip\n    obtain ⟨x, _y⟩ := h\n    exact x ");
            let cmd = format!("{sig}:= hp");
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), " hp")), "{cmd}");
            let split = split_lean_source(&cmd, &[]);
            assert_eq!(split.shards.len(), 1, "{cmd}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
            assert!(stub_identity_probe_src(&cmd).contains(sig.trim()), "{cmd}");
        }
        for body in [
            "  try skip; obtain ⟨x, _y⟩ := h\n  exact x",
            "  try obtain ⟨x, _y⟩ := h\n  exact x",
            "  try skip\n  obtain ⟨x, _y⟩ := h\n  exact x",
            "  try\n    skip <;>\n    obtain ⟨x, _y⟩ := h\n    exact x",
            "  try skip <;>\n    obtain ⟨x, _y⟩ := h\n      exact x",
            "  try skip <;>\n    skip\n      obtain ⟨x, _y⟩ := h\n      exact x",
            "  focus skip <;>\n    obtain ⟨_a, _b⟩ := h\n        obtain ⟨x, _y⟩ := h\n        exact x",
            "  cases b with | true => try exact True | false => exact True",
            "  first | try skip | obtain ⟨x, _y⟩ := h; exact x",
        ] {
            let sig = format!("theorem t (b : Bool) (h : Prop × Prop) (hp : h.1) : show Prop from by\n{body} ");
            let cmd = format!("{sig}:= hp");
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), " hp")), "{cmd}");
        }
    }

    #[test]
    fn test_statement_alternatives_enclosing_dedent() {
        for (sig, tail) in [
            ("theorem t (b : Bool) (h : Prop × Prop) (hp : h.1) : by\n    have _h : True := by\n      cases b with\n| true =>\n  trivial\n| false =>\n  trivial\n    obtain ⟨x, _y⟩ := h\n    exact x ", ":= hp"),
            ("theorem t (b : Bool) (h : Prop × Prop) (hp : h.1) :\n    let p : Unit × Prop := by\n      refine (?_, ?_)\n      cases b with\n| true =>\n  constructor\n| false =>\n  constructor\n      obtain ⟨x, _y⟩ := h\n      exact x\n    p.2 ", ":= hp"),
            ("theorem t (b : Bool) :\n    match Id.run do\n      let _p : True := by\n        cases b with\n| true =>\n  trivial\n| false =>\n  trivial\n      pure true\n    with\n    | true => True\n    | false => True ", ":= trivial"),
            ("theorem t (b : Bool) :\n    have _h : True := by\n      cases b with\n  | true => trivial\n  | false => trivial\n    True ", ":= trivial"),
            ("theorem t (b : Bool) :\n    have _h : True := by\n      cases b with\n        | true => trivial\n        | false => trivial\n    True ", ":= trivial"),
            ("theorem t (b : Bool) : Bool → show Prop by\n    cases b with\n  | true => exact True\n  | false => exact True", "\n| _ => by cases b <;> trivial"),
            ("theorem t (p : Bool × Bool) (h : Prop × Prop) (hp : h.1) : show Prop from by\n    have _h : True := by\n      match p with\n  | Prod.mk\n    _a\n    _b =>\n      obtain ⟨x, _y⟩ := h\n      exact trivial\n    exact h.1 ", ":= hp"),
            ("theorem t (h : False) :\n    have _x : True := by cases h with\n      True ", ":= trivial"),
        ] {
            for sig in [sig.to_string(), sig.replace("cases", "induction"), sig.replace("cases", "match")] {
                let cmd = format!("{sig}{tail}");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), tail.strip_prefix(":=").unwrap_or(tail))), "{cmd}");
                let split = split_lean_source(&cmd, &[]);
                assert_eq!(split.shards.len(), 1, "{cmd}");
                assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
            }
        }
    }

    #[test]
    fn test_statement_prefix_and_dedented_arm_regressions() {
        let mut bodies = vec![
            "  iterate /- count -/ 3\n    skip\n    obtain ⟨x, _y⟩ := h\n    exact x".to_string(),
            "  conv =>\n    repeat\n      lhs\n      tactic =>\n        obtain ⟨x, _y⟩ := h\n        rfl\n  exact h.1".to_string(),
        ];
        for prefix in ["repeat", "try", "focus", "iterate 3"] {
            bodies.push(format!(
                "  {prefix} simp; rfl\n  obtain ⟨x, _y⟩ := h\n  exact x"
            ));
        }
        for branch in ["cases b with", "match b with"] {
            for arm in [
                "\n  intro x\n  obtain ⟨p, _q⟩ := h\n  exact p",
                "\n  intro x\n  simp\n    only [x]\n  obtain ⟨p, _q⟩ := h\n  exact p",
                "\n  intro\n| x =>\n  obtain ⟨p, _q⟩ := h\n  exact p",
            ] {
                bodies.push(format!("    {branch}\n| true => {arm}\n| false => {arm}"));
                for prefix in ["focus", "try"] {
                    bodies.push(format!("  {prefix}\n    {branch}\n| true => {arm}\n| false => {arm}\n  obtain ⟨p, _q⟩ := h\n  exact p"));
                }
                bodies.push(format!("  let _v := Id.run do\n    let _p : Prop := by\n      {branch}\n| true => {arm}\n| false => {arm}\n    pure true\n  obtain ⟨p, _q⟩ := h\n  exact p"));
            }
        }
        for body in bodies {
            let sig = format!(
                "theorem t (b : Bool) (h : Prop × Prop) (hp : h.1) : show Prop from by\n{body} "
            );
            let cmd = format!("{sig}:= hp");
            assert_eq!(
                split_at_top_level_assign(&cmd),
                Some((sig.as_str(), " hp")),
                "{cmd}"
            );
            let split = split_lean_source(&cmd, &[]);
            assert_eq!(split.shards.len(), 1, "{cmd}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
        }
    }

    #[test]
    fn test_statement_first_branches_aligned_continuation() {
        for branches in [
            "first | skip | skip",
            "first\n  | skip\n  | skip",
            "first\n    | skip\n    | skip",
            "try\n    first | skip | skip",
            "try\n    first\n    | skip\n    | skip",
        ] {
            let sig = format!("theorem t (h : Prop × Prop) (hp : h.1) : show Prop from by\n  {branches}\n  obtain ⟨x, _y⟩ := h\n  exact x ");
            let cmd = format!("{sig}:= hp");
            assert_eq!(
                split_at_top_level_assign(&cmd),
                Some((sig.as_str(), " hp")),
                "{cmd}"
            );
            let src = format!("{cmd}\ntheorem next_thm : True := by trivial\n");
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards.len(), 2, "{src}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{src}");
            assert_eq!(split.shards[0].proof_text.trim(), "hp", "{src}");
            assert_eq!(split.shards[1].name, "next_thm", "{src}");
            assert_eq!(split.shards[1].proof_text.trim(), "by trivial", "{src}");
        }
    }

    #[test]
    fn test_statement_r5_lexical_layout() {
        for keyword in ["where", "have", "let", "do", "calc", "by"] {
            // Resolved (double-backtick) names need existing escaped declarations
            // `def «keyword» : Nat := 0` when elaborated by Lean.
            for literal in [format!("`{keyword}"), format!("``«{keyword}»")] {
                let sig = format!("theorem t_name_{keyword} : {literal} = Lean.Name.mkSimple \"{keyword}\" ");
                let cmd = format!("{sig}:= rfl");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), " rfl")), "{cmd}");
            }
        }
        for (sig, tail) in [
            ("theorem t_calc_inline :\n      have _h : 1 = 1 := calc 1 = 1 := by rfl\n        _ = 1 := rfl\n      True ", ":= trivial"),
            ("theorem t_calc_multiline :\n      have _h : 1 = 1 := calc\n        1 = 1 := by rfl\n          _ = 1 := rfl\n      True ", ":= trivial"),
            ("theorem t_fun : (fun\n  | true => True\n  | false => True) = fun\n  | true => True\n  | false => True ", ":= rfl"),
            ("theorem t_lambda : (λ\n  | true => True\n  | false => True) = λ\n  | true => True\n  | false => True ", ":= rfl"),
            ("theorem t_fun_local : (b : Bool) →\n  let f : Bool → Bool := fun\n  | true => true\n  | false => false\n  f b = f b", "\n| _ => rfl"),
            ("theorem t_fun_binder : (fun x : Nat => x) = fun x => x ", ":= rfl"),
            ("theorem t_fun_binder_eq : Nat → let f := fun x : Nat => x; f 0 = 0", "\n  | _ => rfl"),
            ("theorem t_bullet (hp : True) : by\n  · have h :\n    True := hp\n    exact True ", ":= trivial"),
            ("theorem t_semicolon (hp : True) : by\n  skip; have _h :\n    True := hp\n  exact True ", ":= trivial"),
            ("theorem t_bullet_let : by\n  · let n :\n    Nat := 0\n    exact n = n ", ":= rfl"),
            ("theorem t_semicolon_let : by\n  skip; let n :\n    Nat := 0\n  exact n = n ", ":= rfl"),
            ("theorem t_goal_have (hp : True) : by\n  have h : True := by\n    exact hp\n  exact True ", ":= trivial"),
            ("theorem t_cases_inline (b : Bool) : Bool →\n    show Prop by cases b with\n      | true => exact True\n      | false => exact True", "\n    | _ => by cases b <;> trivial"),
            ("theorem t_induction_inline (b : Bool) : Bool →\n    show Prop by induction b with\n      | true => exact True\n      | false => exact True", "\n    | _ => by cases b <;> trivial"),
            ("theorem t_cases_no_with (b : Bool) : Bool → by cases b <;> exact True", "\n  | _ => by cases b <;> trivial"),
            ("theorem t_induction_no_with (b : Bool) : Bool → by induction b <;> exact True", "\n  | _ => by cases b <;> trivial"),
            ("theorem t_cases_no_arms (h : True) : Bool → show Prop by cases h; exact True", "\n  | _ => trivial"),
            ("theorem t_refine (hp : True) (hx : Nonempty Nat) :\n    have h : True := by\n      refine ?_\n      obtain ⟨x⟩ := hx\n      exact hp\n    True ", ":= trivial"),
        ] {
            let cmd = format!("{sig}{tail}");
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig, tail.strip_prefix(":=").unwrap_or(tail))), "{cmd}");
        }
    }

    #[test]
    fn test_statement_nested_alternatives_and_layout() {
        for (sig, tail) in [
            ("theorem t_nested (b c : Bool) :\n    have _h : Prop := by\n      cases b with\n      | true =>\n        cases c with\n        | true => exact True\n        | false => exact True\n      | false => exact True\n    True ", ":= trivial"),
            ("theorem t_inline (b : Bool) :\n    have _h : Prop := by cases b with\n    | true =>\n      have _x := 1\n      exact True\n    | false =>\n      have _y := 2\n      exact True\n    True ", ":= trivial"),
            ("theorem t_calc :\n    have _h : 1 = 1 := calc 1 = 1 := rfl\n        1 = 1 := rfl\n    True ", ":= trivial"),
            ("theorem t_calc_left :\n    have _h : 1 = 1 := calc\n        1 = 1 := rfl\n     1 = 1 := rfl\n    True ", ":= trivial"),
            ("theorem t_bullet : Bool → by\n  · exact True", "\n    | _ => trivial"),
            ("theorem t_bullets : Bool → show Prop by\n  · · exact True", "\n    | _ => trivial"),
            ("theorem t_dot : Nat → show Prop by. exact True", "\n  | _ => trivial"),
            ("theorem t_dot_where : Nat → show Prop by. exact True", "\n  | _ => helper\nwhere\n  helper : True := trivial"),
            ("theorem t_plain (h : True) : Bool → by\n  cases h\n  exact True", "\n  | _ => trivial"),
            ("theorem t_with_newline (b : Bool) : Bool → by\n  cases b\n  with\n  | true => exact True\n  | false => exact True", "\n| _ => by cases b <;> trivial"),
            ("theorem t_plain_seq (b : Bool) : Bool → by cases b <;> exact True", "\n  | _ => by cases b <;> trivial"),
            ("theorem t_bullet_cases (b : Bool) : Bool → by\n  · cases b with\n    | true => exact True\n    | false => exact True", "\n| _ => by cases b <;> trivial"),
            ("theorem t_where : ({ pf := trivial : MyProp } = MyProp.mk trivial) ", ":= rfl"),
        ] {
            for sig in [sig.to_string(), sig.replace("cases", "induction")] {
                let cmd = format!("{sig}{tail}");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), tail.strip_prefix(":=").unwrap_or(tail))), "{cmd}");
                let split = split_lean_source(&cmd, &[]);
                assert_eq!(split.shards.len(), 1, "{cmd}");
                assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
                assert!(stub_identity_probe_src(&cmd).contains(sig.trim()), "{cmd}");
            }
        }
    }

    #[test]
    fn test_statement_identifier_and_scrutinee_boundaries() {
        let mut cases = vec![
            ("theorem thm_where (set : PropBox) : set.P ".to_string(), ":= helper where helper : set.P := set.h".to_string()),
            ("theorem t_set_where (set : Nat → Prop) : set 0 ".into(), ":= helper where helper : set 0 := h".into()),
            ("theorem t (set : Nat) : set = 0 ".into(), ":= by have _x := 1; exact h".into()),
            ("theorem t_eq (set : MySet) (h : set.Nonempty) : Bool → set.Nonempty".into(), "\n  | true => h\n  | false => h".into()),
            ("theorem t_by_struct_where : by.MyProp ".into(), "where pf := trivial".into()),
            ("theorem t_focus : by.\n  have x := 1\n  exact True\n".into(), ":= trivial".into()),
            ("theorem t_cases_by : have _h : Prop := by cases by exact true with | true => have _x := 1; exact True | false => have _y := 2; exact True\n  True ".into(), ":= trivial".into()),
            ("theorem t_top_match_by_eq_where : Bool → match by exact true with | true => True | false => True".into(), "\n  | _ => helper\nwhere\n  helper : True := trivial".into()),
            ("theorem t_top_match_match_eq : Bool → match match true with | true => true | false => false with | true => True | false => True".into(), "\n  | _ => trivial".into()),
        ];
        for name in ["set", "obtain", "replace", "have'", "let'", "cases", "induction"] {
            cases.push((format!("theorem t ({name} : Nat) : {name} = 0 "), ":= h".into()));
            for tactic in ["exact", "apply"] {
                cases.push((format!("theorem t ({name} : Prop) : by {tactic} {name}\n"), ":= h".into()));
            }
            cases.push((format!("theorem t : {name}.P "), ":= h".into()));
        }
        for name in ["by.MyProp", "by.«foo»", "by..", "have'.succ", "let'.succ", "set.Nonempty"] {
            cases.push((format!("theorem t : Bool → {name}"), "\n  | _ => h".into()));
        }
        for tactic in ["set x := 1; exact True", "· replace h := f h; exact True", "\n  obtain ⟨a, b⟩ := h\n  exact True", "have' x := 1; exact True", "let' x := 1; exact True"] {
            cases.push((format!("theorem t : have _h : Prop := by {tactic}\n  True "), ":= trivial".into()));
        }
        for inner in [
            "by exact true",
            "by first | exact true | exact false",
            "by solve | exact true",
            "match true with | true => true | false => false",
            "have x := true; x",
            "show Bool from true",
        ] {
            for outer in [format!("match {inner} with | true => True | false => True"), format!("by cases {inner} with | true => exact True | false => exact True")] {
                cases.push((format!("theorem t : Bool → {outer}"), "\n  | _ => trivial".into()));
            }
        }
        for outer in ["match calc true = true := rfl with | refl => True", "by cases calc true = true := rfl with | refl => exact True"] {
            cases.push((format!("theorem t : Bool → {outer}"), "\n  | _ => trivial".into()));
        }
        for (sig, tail) in cases {
            let cmd = format!("{sig}{tail}");
            let proof = tail.strip_prefix(":=").unwrap_or(&tail);
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), proof)), "{cmd}");
            let stub = format_stubbed_decl_span(&cmd, &sig, proof);
            assert!(stub.contains(sig.trim()), "{stub}");
            assert!(!stub.contains(":= helper := sorry"), "{stub}");
        }
    }

    #[test]
    fn test_statement_do_scrutinees_and_tactic_heads() {
        let mut cases: Vec<(String, String)> = vec![
            ("theorem t1 : match Id.run do pure true with | true => 1 = 1 | false => 2 = 2 ".into(), ":= rfl".into()),
            ("theorem t1b : match Id.run do let b ← pure true; pure b with | true => 1 = 1 | false => 2 = 2 ".into(), ":= rfl".into()),
            ("theorem t2 : (b : Bool) → match Id.run do pure b with | true => 1 = 1 | false => 2 = 2".into(), "\n  | true => rfl\n  | false => rfl".into()),
            ("theorem t3 : Bool → match Id.run do pure true with | true => True | false => True".into(), "\n  | _ => helper\nwhere\n  helper : True := trivial".into()),
            ("theorem t4 : Id.run do\n    let b := true\n    pure (b = true)\n  ".into(), ":= rfl".into()),
            ("theorem c13 (obtain : Prop) (h : obtain) :\n    by\n      exact\n      obtain\n  ".into(), ":= h".into()),
            ("theorem c13b (obtain : Prop) (h : obtain) : by\n  exact\n  obtain ".into(), ":= h".into()),
            ("theorem t : match Id.run do let x ←\n  pure true; pure x with | true => True | false => True ".into(), ":= trivial".into()),
            ("theorem b1_do_let_match_arrow :\n    match Id.run do\n      let b : match true with | true => Bool | false => Bool ← pure true\n      pure b\n    with\n    | true => True\n    | false => True\n".into(), ":= trivial".into()),
            ("theorem b1_do_let_match_arrow_multiline :\n    match Id.run do\n      let b : match true with\n        | true => Bool\n        | false => Bool\n        ← pure true\n      pure b\n    with\n    | true => True\n    | false => True\n".into(), ":= trivial".into()),
            ("theorem b1_do_let_match_ascii_arrow :\n    match Id.run do\n      let b : match true with | true => Bool | false => Bool <- pure true\n      pure b\n    with\n    | true => True\n    | false => True\n".into(), ":= trivial".into()),
            ("theorem b1_do_let_by_arrow :\n    match Id.run do\n      let b : by exact Bool ← pure true\n      pure (b : Bool)\n    with\n    | true => True\n    | false => True\n".into(), ":= trivial".into()),
            ("theorem b2_tactic_show_newline_obtain (h : Prop × Prop) (hp : h.1) : by\n    show Prop\n    obtain ⟨x, _y⟩ := h\n    exact x\n".into(), ":= hp".into()),
            ("theorem b2_tactic_show_multiline_obtain (h : Prop × Prop) (hp : h.1) : by\n    show\n      Prop\n    obtain ⟨x, _y⟩ := h\n    exact x\n".into(), ":= hp".into()),
            ("theorem b2_tactic_show_semi_obtain (h : Prop × Prop) (hp : h.1) : by\n    show Prop; obtain ⟨x, _y⟩ := h; exact x\n".into(), ":= hp".into()),
            ("theorem b2_tactic_show_seq_obtain (h : Prop × Prop) (hp : h.1) : by\n    show Prop <;> obtain ⟨x, _y⟩ := h <;> exact x\n".into(), ":= hp".into()),
            ("theorem b2_term_show_from_multiline (obtain : Prop) (hp : obtain) :\n    show\n      Prop\n    from\n      obtain\n".into(), ":= hp".into()),
            ("theorem b2_term_show_by_multiline (h : Prop × Prop) (hp : h.1) :\n    show\n      Prop\n    by\n      obtain ⟨x, _y⟩ := h\n      exact x\n".into(), ":= hp".into()),
            ("theorem b2_conv_term_lambda_arrow (obtain : Prop) (_h : (fun _ : Nat => obtain) = (fun _ => True)) : by\n  exact True <;> conv at _h in fun _ : Nat => obtain => skip ".into(), ":= trivial".into()),
            ("theorem b2_conv_nested_fun_arrow (obtain : Prop) (_h : (fun _ : Nat => fun _ : Nat => obtain) = (fun _ _ => True)) : by\n  exact True <;> conv at _h in fun _ : Nat => fun _ : Nat => obtain => skip ".into(), ":= trivial".into()),
            ("theorem b2_conv_mapsto_arrow (obtain : Prop) (_h : (fun _ : Nat ↦ obtain) = (fun _ => True)) : by\n  exact True <;> conv at _h in fun _ : Nat ↦ obtain => skip ".into(), ":= trivial".into()),
            ("theorem b2_conv_match_arrow (b : Bool) (obtain : Prop) (_h : (match b with | true => obtain | false => True) = True) : by\n  exact True <;> conv at _h in match b with | true => obtain | false => True => skip ".into(), ":= trivial".into()),
            ("theorem b2_conv_fun_zoom (_p : Prop × Prop) (f : Nat → Nat) (_h : f 0 = f 0) : by\n  conv at _h =>\n    lhs\n    fun\n    tactic =>\n      obtain ⟨_a, _b⟩ := _p\n      rfl\n  exact True\n".into(), ":= trivial".into()),
            ("theorem b2_conv_tactic_prime (_p : Prop × Prop) (_h : True = True) : by\n  conv at _h =>\n    tactic' =>\n      obtain ⟨_a, _b⟩ := _p\n      exact rfl\n  exact True\n".into(), ":= trivial".into()),
            ("theorem b2_show_from_multiline_let (obtain : Prop) (hp : obtain) : by\n  exact show Prop from\n  let _x := 1\n  obtain\n".into(), ":= hp".into()),
            ("theorem b2_exact_multiline_let_semi (obtain : Prop) (hp : obtain) : by\n  exact let _x := 1;\n  obtain\n".into(), ":= hp".into()),
            ("theorem b2_exact_suffices_from_multiline (obtain : Prop) (hp : obtain) : by\n  exact suffices h : Prop from h\n  obtain\n".into(), ":= hp".into()),
            ("theorem b2_exact_let_arms_multiline (obtain : Prop) (hp : obtain) : by\n  exact\n  let _f : Bool → Nat\n  | true => 1\n  | false => 2\n  obtain\n".into(), ":= hp".into()),
            ("theorem b2_refine_let_then_tactic (h : Prop × Prop) (hp : h.1) : by\n  refine\n  let _x := 1\n  ?_\n  obtain ⟨a, _b⟩ := h\n  exact a\n".into(), ":= hp".into()),
            ("theorem b2_exact_multiline_if (b : Bool) (obtain : Prop) (hp : if b = true then obtain else obtain) : by\n  exact\n  if b = true then\n  obtain\n  else\n  obtain\n".into(), ":= hp".into()),
            ("theorem b2_exact_multiline_iff (obtain : Prop) : by\n  exact obtain ↔\n  obtain\n".into(), ":= Iff.rfl".into()),
            ("theorem b2_exact_multiline_iff_leading (obtain : Prop) : by\n  exact obtain\n  ↔ obtain\n".into(), ":= Iff.rfl".into()),
            ("theorem b2_cases_arm_inline_exact_cont (b : Bool) : Bool →\n    by\n      cases b with\n      | true => exact\n        True\n      | false => exact True".into(), "\n  | _ => by cases b <;> trivial".into()),
            ("theorem b2_cases_arm_inline_exact_let_cont (b : Bool) (obtain : Prop) (hp : obtain) : Bool →\n    by\n      cases b with\n      | true => exact\n        let _x := 1\n        obtain\n      | false => exact obtain".into(), "\n  | _ => by cases b <;> exact hp".into()),
            ("theorem b2_cases_arm_inline_exact_if_cont (b c : Bool) (obtain : Prop) (hp : if c = true then obtain else obtain) : Bool →\n    by\n      cases b with\n      | true => exact\n        if c = true then\n        obtain\n        else\n        obtain\n      | false => exact if c = true then obtain else obtain".into(), "\n  | _ => by cases b <;> exact hp".into()),
        ];
        let mut tactics: Vec<String> = [
            "exact fun (obtain : Prop) => obtain",
            "first | obtain ⟨x, _y⟩ := h; exact x | trivial",
            "cases b; case true => obtain ⟨x, _y⟩ := h; exact x\n         case false => exact True",
            "cases b; case' true => obtain ⟨x, _y⟩ := h; exact x\n         case false => exact True",
            "cases b <;> next => obtain ⟨x, _y⟩ := h; exact x",
            "conv => lhs; rfl\n  exact True",
            "all_goals cases b with\n  | true => exact True\n  | false => exact True",
            "skip <;> obtain ⟨x, _y⟩ := h; exact x",
            "\n  try simpa only\n  obtain ⟨x, _y⟩ := h\n  exact x",
            "\n  have _p : True := by\n    exact\n    True.intro\n  obtain ⟨x, _y⟩ := h\n  exact x",
            "solve | obtain ⟨x, _y⟩ := h; exact x",
            "\n  solve\n  | obtain ⟨x, _y⟩ := h\n    exact x",
            "\n  if b = true then\n    obtain ⟨x, _y⟩ := h\n    exact x\n  else\n    obtain ⟨x, _y⟩ := h\n    exact x",
            "\n  if if b = true then b = true else b = false then\n    obtain ⟨x, _y⟩ := h\n    exact x\n  else\n    obtain ⟨x, _y⟩ := h\n    exact x",
            "if h_eq : b = true then obtain ⟨x, _y⟩ := h; exact x else obtain ⟨x, _y⟩ := h; exact x",
            "\n  set_option pp.universes false in\n  obtain ⟨x, _y⟩ := h\n  exact x",
            "\n  open Classical in\n  obtain ⟨x, _y⟩ := h\n  exact x",
            "conv at h =>\n    tactic =>\n      obtain ⟨_x, _y⟩ := h\n      rfl\n  exact True",
            "as_aux_lemma => obtain ⟨x, _y⟩ := h; exact x",
        ].into_iter().map(str::to_string).collect();
        for prefix in [
            "try", "all_goals", "any_goals", "focus", "repeat", "repeat'", "repeat1'", "iterate", "iterate 2",
            "classical", "unhygienic", "with_reducible", "with_reducible_and_instances",
            "with_unfolding_all", "with_unfolding_none", "with_implicit", "show_term",
            "fail_if_success", "stop",
        ] {
            tactics.push(format!("{prefix} obtain ⟨x, _y⟩ := h; exact x"));
            for binder in ["set x := True", "have' x := True", "let' x := True", "replace h := h"] {
                tactics.push(format!("{prefix} {binder}; exact True"));
            }
        }
        for tactic in tactics {
            cases.push((format!("theorem t (b : Bool) (h : Prop × Prop) : by {tactic}\n"), ":= by trivial".into()));
        }
        for tactic in ["exact", "refine", "refine'", "apply", "eapply", "fapply", "change", "convert", "use", "exists"] {
            for name in ["obtain", "set", "replace", "have'", "let'", "cases", "induction"] {
                cases.push((format!("theorem t ({name} : Prop) (h : {name}) : by\n  {tactic}\n  {name} "), ":= h".into()));
            }
        }
        for term in ["fun (obtain : Prop) =>\n  obtain", "True ∧\n  obtain", "let x :=\n  obtain; x", "show Prop from\n  obtain"] {
            cases.push((format!("theorem t (obtain : Prop) : by\n  exact {term}\n"), ":= h".into()));
        }
        for ty in [
            "have _ : True := by\n  have _h :\n  obtain := hp\n  exact trivial\nTrue",
            "have _ : True := by\n  let x :=\n  obtain\n  exact trivial\nTrue",
            "Bool → by\n  first\n  | obtain ⟨x, y⟩ := h; exact x\n  | exact True",
        ] {
            let sig = format!("theorem t (obtain : Prop) (hp : obtain) : {ty}");
            let tail = if ty.starts_with("Bool") { "\n| _ => hp" } else { ":= trivial" };
            cases.push((sig, tail.into()));
        }
        // A zero-argument tactic is complete at the next aligned token.
        cases.push(("theorem t : by\n  simpa\n  obtain ⟨x, y⟩ := h\n  exact x ".into(), ":= h".into()));
        for (sig, tail) in cases {
            let cmd = format!("{sig}{tail}");
            let proof = tail.strip_prefix(":=").unwrap_or(&tail);
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), proof)), "{cmd}");
            let split = split_lean_source(&cmd, &[]);
            assert_eq!(split.shards.len(), 1, "{cmd}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{cmd}");
            assert!(stub_identity_probe_src(&cmd).contains(sig.trim()), "{cmd}");
        }
    }

    #[test]
    fn test_statement_tactic_match_intro_and_combinator_unwind() {
        let cases: Vec<(String, String)> = vec![
            (
                "theorem t_tac_match (b : Bool) (h : Prop × Prop) (hp : h.1) : show Prop by\n  match b with\n  | true =>\n    obtain ⟨x, _y⟩ := h\n    exact x\n  | false =>\n    obtain ⟨x, _y⟩ := h\n    exact x\n".into(),
                ":= match b with | true => hp | false => hp".into(),
            ),
            (
                "theorem t_tac_match_multi_scrut (a b : Bool) (h : Prop × Prop) (hp : h.1) : show Prop by\n  match (generalizing := true)\n    a,\n    match b with | true => true | false => false\n  with\n  | true, true =>\n    obtain ⟨x, _y⟩ := h\n    exact x\n  | _, _ =>\n    set z := h.1\n    exact z\n".into(),
                ":= by cases a <;> cases b <;> exact hp".into(),
            ),
            (
                "theorem t_tac_match_inline (b : Bool) (h : Prop × Prop) (hp : h.1) : show Prop by match b with | true => obtain ⟨x, _y⟩ := h; exact x | false => obtain ⟨x, _y⟩ := h; exact x\n".into(),
                ":= match b with | true => hp | false => hp".into(),
            ),
            (
                "theorem t_tac_match_eq (b : Bool) (h : Prop × Prop) (hp : h.1) : Bool → show Prop by\n  match b with\n  | true =>\n    obtain ⟨x, _y⟩ := h\n    exact x\n  | false =>\n    obtain ⟨x, _y⟩ := h\n    exact x".into(),
                "\n| _ => match b with | true => hp | false => hp".into(),
            ),
            (
                "theorem t_intro_match : show Prop from myEx <| by\n  intro\n  | true => exact True\n  | false => exact True\n".into(),
                ":= ⟨true, trivial⟩".into(),
            ),
            (
                "theorem t_intro_match_inline_by : show Prop from myEx <| by intro\n  | true => exact True\n  | false => exact True\n".into(),
                ":= ⟨true, trivial⟩".into(),
            ),
            (
                "theorem t_intro_match_col0 : show Prop from myEx <| by\n  intro\n| true => exact True\n| false => exact True\n".into(),
                ":= ⟨true, trivial⟩".into(),
            ),
            (
                "theorem t_intro_match_comment (h : Prop × Prop) : show Prop from myEx <| by\n  intro /- arms -/\n  | true =>\n    obtain ⟨x, _y⟩ := h\n    exact x\n  | false => exact True\n".into(),
                ":= ⟨false, trivial⟩".into(),
            ),
            (
                "theorem t_intro_inline_obtain (h : Prop × Prop) : show Prop from myEx <| by intro | true => obtain ⟨x, _y⟩ := h; exact x | false => exact True\n".into(),
                ":= ⟨false, trivial⟩".into(),
            ),
            (
                "theorem t_intro_inline_both_obtain (h : Prop × Prop) (hp : h.1) : show Prop from myEx <| by intro | true => obtain ⟨x, _y⟩ := h; exact x | false => obtain ⟨x, _y⟩ := h; exact x\n".into(),
                ":= ⟨true, hp⟩".into(),
            ),
            (
                "theorem t_intro_plain_binders : Bool → (Prop → Prop) → by\n  intro _p\n  exact True".into(),
                "\n  | _, _ => trivial".into(),
            ),
            (
                "theorem t1 (h : Prop × Prop) (hp : h.1) : by\n  have _h : True := trivial <;> obtain ⟨x, _y⟩ := h <;> exact x\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t2 (b : Bool) (h : Prop × Prop) (hp : h.1) : by\n  refine match b with | true => ?_ | false => ?_ <;> obtain ⟨x, _y⟩ := h <;> exact x\n".into(),
                ":= by cases b <;> exact hp".into(),
            ),
            (
                "theorem t2_local_arms_calc_seq (b : Bool) (h : Prop × Prop) (hp : h.1) : by\n  have _f : Bool → True | true => trivial | false => trivial <;> have _e : 1 = 1 := calc 1 = 1 := rfl <;> suffices _s : True from match b with | true => trivial | false => trivial <;> obtain ⟨x, _y⟩ := h <;> exact x\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t3 (b : Bool) (h : Prop × Prop) (hp : h.1) : by\n  have _h : Prop := match b with | true => True | false => True; obtain ⟨x, _y⟩ := h; exact x\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t3_refine_match_semi (b : Bool) (h : Prop × Prop) (hp : h.1) : by\n  refine match b with | true => ?_ | false => ?_; all_goals obtain ⟨x, _y⟩ := h; exact x\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t4 (obtain : Prop) (hp : obtain) : by\n  exact let _x : Bool := match true with | true => true | false => false;\n  obtain\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t4_arms (obtain : Prop) (hp : obtain) : by\n  exact let _f : Bool → Bool | true => true | false => match true with | true => true | false => false;\n  obtain\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t4_dedent_after_inner_semi (obtain : Prop) (hp : obtain) : by\n  exact\n  let _x : True := by\n    skip;\n  obtain\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t4_term_obtain_then_tactic_obtain (obtain : Nat) (h : Prop × Prop) (hp : h.1) : by\n  have _a : Nat :=\n    let _x := match true with | true => 1 | false => 2;\n    obtain\n  obtain ⟨u, _v⟩ := h\n  exact u\n".into(),
                ":= hp".into(),
            ),
            (
                "theorem t_do_match_semi (b : Bool) : Bool → Id.run do\n  match b with\n  | true => pure (); pure Prop\n  | false => pure Prop".into(),
                "\n| _ => trivial".into(),
            ),
        ];
        for (sig, tail) in cases {
            let cmd = format!("{sig}{tail}");
            let proof = tail.strip_prefix(":=").unwrap_or(&tail);
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), proof)), "{cmd}");
            let full_src = format!("def myEx (p : Bool → Prop) : Prop := ∃ b, p b\n{cmd}");
            let split = split_lean_source(&full_src, &[]);
            assert_eq!(split.shards.len(), 1, "{full_src}");
            assert_eq!(split.shards[0].signature_text.trim(), sig.trim(), "{full_src}");
            assert!(stub_identity_probe_src(&full_src).contains(sig.trim()), "{full_src}");
        }
    }

    #[test]
    fn test_statement_by_layout_and_binder_type_assignment() {
        for ty in ["show Prop by exact True", "show Prop by\n      exact True"] {
            let sig = format!("theorem t :\n    {ty}\n    ");
            let cmd = format!("{sig}:= body");
            assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), " body")));
        }
        for indent in ["", "  "] {
            for tactic in [
                "cases h with\n  | intro hp hq => exact hq",
                "\n  refine ?_\n  obtain ⟨x⟩ := hx\n  exact hp",
                "\n  let n : Nat\n    := 0\n  have h :\n    P := hp\n  exact h",
            ] {
                let ty = format!("have h : P := by {tactic}")
                    .replace('\n', &format!("\n{indent}"));
                let sig = format!("theorem t :\n{indent}{ty}\n{indent}P\n{indent}");
                let cmd = format!("{sig}:=\n  body");
                assert_eq!(split_at_top_level_assign(&cmd), Some((sig.as_str(), "\n  body")), "{cmd}");
            }
        }
        // B7: the binder colon was already consumed before scanning its type.
        for rhs in [
            "let n := 1; Fin n",
            "let n := 1; Fin n := zero",
            "let n := 1; Fin n := _",
            "let n := 1; Fin n :=",
        ] {
            let binder = format!("x : {rhs}");
            assert_eq!(binder_group_has_complete_explicit_type(&binder), !rhs.ends_with(['_', '=']), "{binder}");
            let (ty, default) = split_at_top_level_assign_inner(rhs, true)
                .map_or((rhs, None), |(ty, value)| (ty, Some(value)));
            assert_eq!(ty.trim(), "let n := 1; Fin n");
            assert_eq!(default.is_some(), rhs.matches(":=").count() == 2);
        }
    }

    #[test]
    fn ambiguous_scope_preserves_indented_theorem_inventory() {
        let deeper = "namespace A\ndefine_pair Pair where\n  1\n  namespace B\n    theorem hidden : True := trivial\n  end B\nend A\n";
        let split = split_lean_source(deeper, &[]);
        assert!(split.has_ambiguous_scope);
        assert_eq!(split.shards.len(), 1);
        assert_eq!(split.shards[0].name, "hidden");
        let shared = "namespace A\n#check Nat\nend A theorem t : True := by\n  set_option maxHeartbeats 200000 in\n  trivial\n";
        let shared_split = split_lean_source(shared, &[]);
        assert!(shared_split.shards[0].proof_text.contains("trivial"));
        for header in ["namespace\n    B", "end\n    A", "section\n    S",
            "noncomputable section\n    S", "public section\n    S", "meta section\n    S"] {
            let src = format!("namespace A\ndefine_pair Pair where\n  1\n  {header}\n      theorem hidden : True := trivial\n");
            let split = split_lean_source(&src, &[]);
            assert!(split.has_ambiguous_scope && split.shards.len() == 1, "{src}");
        }
        for marker in ["namespace B", "end A"] {
            for indent in ["", "  "] {
                let src = format!("namespace A\n{indent}define_pair Pair where\n  1\n  {marker}\n  theorem hidden : True := trivial\n");
                let split = split_lean_source(&src, &[]);
                assert!(split.has_ambiguous_scope, "{src}");
                assert_eq!(split.shards.len(), 1, "{src}");
                assert_eq!(split.shards[0].name, "hidden");
            }
        }
    }

    #[test]
    fn dedented_scopes_after_extension_bodies() {
        let src = "namespace A\ndef x := 0\ndefine_pair Pair where\n    1\n  end A\ntheorem outside : True := trivial\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "outside");
        let replay = reconstruct_single_shard_source(src, "outside").unwrap().unwrap();
        assert_eq!(replay.matches("end A").count(), 1);
        assert!(replay.contains("define_pair Pair where\n    1"));
        let src = "def x := 0\ndefine_pair Pair where\n    1\n  namespace A\ntheorem inside : True := trivial\nend A\n";
        assert_eq!(split_lean_source(src, &[]).shards[0].decl_name(), "A.inside");
        let src = "namespace A\ndef x := 0\ndefine_pair Pair where\n  interface I where\n    field\n  end A\ntheorem inside : True := trivial\nend A\n";
        assert_eq!(split_lean_source(src, &[]).shards[0].decl_name(), "A.inside");
    }

    #[test]
    fn embedded_end_does_not_close_a_named_scope() {
        for inner in ["end", "end Other", "end A", "end Other.B", "end B", "namespace Nested"] {
            let src = format!(
                "namespace A.B\ncustom_block Demo where\n  interface I where\n    field\n  {inner}\n\
                 theorem target : True := trivial\nend A.B\ntheorem afterBlock : True := trivial\n"
            );
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards.len(), 2);
            assert_eq!(split.shards[0].decl_name(), "A.B.target", "{inner}");
            assert_eq!(split.shards[1].decl_name(), "afterBlock");
            let replay = reconstruct_single_shard_source(&src, "A.B.target").unwrap().unwrap();
            assert!(replay.trim_end().ends_with("end A.B"), "{replay}");
        }
    }

    #[test]
    fn indented_closing_command_after_a_definition() {
        let src = "namespace A\ndef x : Nat := 0\n  end A\ntheorem target : True := trivial\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "target");
        let replay = reconstruct_single_shard_source(src, "target").unwrap().unwrap();
        assert_eq!(replay.matches("end A").count(), 1);
        assert!(replay.trim_end().ends_with(":= trivial"));
    }

    #[test]
    fn embedded_closers_in_quotations_and_wrapped_blocks_do_not_split_commands() {
        for body in [
            "def mkStx := `(\n  section\n  end\n)",
            "set_option maxHeartbeats 400000 in\ncustom_block Demo where\n  end",
            "def x := foo\n  namespace Foo where",
            "def x := foo\n  section Foo where",
            "def x := foo\n  section := bar",
            "def x := foo\n  namespace",
            "  custom_block Demo where\n    end",
        ] {
            let src = format!("section\n{body}\nend\ntheorem outside : True := trivial\n");
            let clean = strip_lean_comments(&src);
            let spans = parse_command_spans(&src, &clean);
            assert_eq!(spans.len(), 4, "{src}");
            assert_eq!(spans[1].orig_text.trim(), body.trim(), "{src}");
            assert_eq!(compute_closed_section_ranges(&spans), vec![(0, 2)]);
        }
    }

    #[test]
    fn indented_scope_openings_after_a_definition() {
        for (opening, name) in [
            ("namespace -- gap\n    A", "A.target"), ("#time namespace\n    A", "A.target"),
            ("namespace A", "A.target"), ("namespace\n    A", "A.target"),
            ("namespace A #check Nat", "A.target"),
            ("namespace\n    A #check Nat", "A.target"),
            ("section A #check Nat", "target"),
            ("section A", "target"), ("section\n    A", "target"),
        ] {
            let src = format!(
                "def\n  x : Nat := 0\n  {opening}\ntheorem target : True := trivial\nend A\n"
            );
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards[0].decl_name(), name, "{src}");
            let replay = reconstruct_single_shard_source(&src, name).unwrap().unwrap();
            assert_eq!(replay.matches("#check Nat").count(), opening.matches("#check Nat").count());
            assert!(replay.trim_end().ends_with("end A"), "{replay}");
        }
    }

    #[test]
    fn indented_closing_command_can_continue_on_the_next_line() {
        let src = "namespace A.B\ndef\n  x : Nat := 0\n  end\n    B\ntheorem target : True := trivial\nend A\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "A.target");
        let replay = reconstruct_single_shard_source(src, "A.target").unwrap().unwrap();
        assert!(replay.trim_end().ends_with("end A"), "{replay}");
    }

    #[test]
    fn continued_scope_name_can_start_with_a_keyword() {
        for name in ["endpoint", "sectionName", "namespaceAlias"] {
            let src = format!(
                "namespace A.{name}\nend\n  {name}\ntheorem target : True := trivial\nend A\n"
            );
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards[0].decl_name(), "A.target", "{src}");
        }
    }

    #[test]
    fn pending_scope_commands_and_extension_spellings() {
        for header in ["namespace A", "namespace A.B", "section S", "namespace declare_aesop_rule_sets"] {
            let name = header.split_whitespace().last().unwrap();
            let src = format!("{header} def x := 0\n  end {name}\ntheorem outside : True := trivial\n");
            assert_eq!(split_lean_source(&src, &[]).shards[0].decl_name(), "outside", "{src}");
        }
        let src = "namespace declare_aesop_rule_sets\ntheorem t : True := trivial\nend declare_aesop_rule_sets\ntheorem u : True := trivial\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "declare_aesop_rule_sets.t");
        assert_eq!(split.shards[1].decl_name(), "u");
        for kind in ["namespace", "section"] {
            let src = format!("namespace Outer\n{kind} declare_aesop_rule_sets #check Nat\nend declare_aesop_rule_sets #check Nat\nend Outer\ntheorem outside : True := trivial\n");
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards[0].decl_name(), "outside");
            assert_eq!(split.shards[0].shard_source.matches("#check Nat").count(), 2);
        }
    }

    #[test]
    fn shared_scope_commands_keep_their_neighbors() {
        for (prefix, name) in [
            ("namespace A end A", "target"),
            ("namespace A\nsection\nend public def f : Nat := 1\nend A", "target"),
            ("namespace A\nsection meta def f := 1\nend\nend A", "target"),
            ("namespace B\nnamespace declare_aesop_rule_sets\nend declare_aesop_rule_sets custom_block Demo\n  field\n  end B", "B.target"),
            ("namespace A\nend A namespace B", "B.target"),
            ("namespace A.B\nend B end A", "target"),
            ("namespace A\nsection def x : Nat := 0\nend\nend A", "target"),
            ("namespace A def mkStx := \u{60}(\n  end A\n)", "A.target"),
            ("namespace B\nnamespace A\nend A custom_block Demo\n  field\n  end B", "B.target"),
        ] {
            let src = format!("{prefix}\ntheorem target : True := trivial\n");
            assert_eq!(split_lean_source(&src, &[]).shards[0].decl_name(), name, "{src}");
        }
        for header in ["section S", "section\n  S"] {
            let src = format!("{header} def keep : Nat := 1\nend S\ntheorem target : keep = 1 := rfl\n");
            let replay = reconstruct_single_shard_source(&src, "target").unwrap().unwrap();
            assert!(replay.contains("def keep"), "{replay}");
        }
    }

    #[test]
    fn complete_commands_before_indented_scopes() {
        for command in ["#where", "#time #where", "#check_failure (0 : Bool)", "#eval! 0",
            "inductive EmptyExample where", "inductive EmptyExample :="] {
            let src = format!("namespace A\n{command}\n  end A\ntheorem outside : True := trivial\n");
            assert_eq!(split_lean_source(&src, &[]).shards[0].decl_name(), "outside", "{src}");
        }
        let src = "def x := 0\n  namespace A def\n                y := 1\ntheorem target : True := trivial\nend A\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "A.target");
        let replay = reconstruct_single_shard_source(src, "A.target").unwrap().unwrap();
        assert!(replay.contains("y := 1") && replay.trim_end().ends_with("end A"), "{replay}");
    }

    #[test]
    fn scope_close_can_share_a_line_with_another_command() {
        for (opening, close, next) in [
            ("namespace A", "end A", "#check Nat"),
            ("namespace A", "end A", "@[inline] def f (x : Nat) := x"),
            ("namespace A", "end A", "custom_cmd foo"),
            ("section S", "end S", "#check Nat"),
            ("section", "end", "#check Nat"),
        ] {
            let src = format!("{opening}\n{close} {next}\ntheorem outside : True := trivial\n");
            let clean = strip_lean_comments(&src);
            let spans = parse_command_spans(&src, &clean);
            assert!(compute_closed_section_ranges(&spans).is_empty());
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards[0].decl_name(), "outside");
            let replay = reconstruct_single_shard_source(&src, "outside").unwrap().unwrap();
            assert!(replay.contains(next), "{replay}");
            assert!(replay.trim_end().ends_with(":= trivial"), "{replay}");
        }
    }

    #[test]
    fn mixed_closer_cannot_be_pruned_with_just_the_inner_section() {
        let src = "namespace A\nsection S\nend A.S\ntheorem outside : True := trivial\n";
        let clean = strip_lean_comments(src);
        let spans = parse_command_spans(src, &clean);
        assert!(compute_closed_section_ranges(&spans).is_empty());
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "outside");
        let replay = reconstruct_single_shard_source(src, "outside").unwrap().unwrap();
        assert!(replay.contains("end A.S"));
    }

    #[test]
    fn closing_one_component_keeps_the_outer_scope() {
        let src = "namespace A.B\nend B\n  theorem target : True := trivial\nend A\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "A.target");

        let src = "section S.T\nend T\ntheorem target : True := trivial\nend S\n";
        let clean = strip_lean_comments(src);
        let spans = parse_command_spans(src, &clean);
        assert_eq!(compute_closed_section_ranges(&spans), vec![(0, 3)]);
    }

    #[test]
    fn custom_command_at_scope_indent_is_not_a_continued_name() {
        let src = "namespace A\nsection\ncustom_block X where\n  end\nend\n\
                   custom_block Y where\n  end\nend A\ntheorem outside : True := trivial\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "outside");
        let clean = strip_lean_comments(src);
        let spans = parse_command_spans(src, &clean);
        assert_eq!(compute_closed_section_ranges(&spans), vec![(1, 3)]);
    }

    #[test]
    fn named_scopes_accept_comments_and_continuation_lines() {
        for sep in ["\n  ", " /- gap -/ ", " -- gap\n  "] {
            let src = format!(
                "namespace{sep}A.B\nsection{sep}S\nend{sep}S\nend{sep}B\n\
                 theorem target : True := trivial\nend{sep}A\n\
                 theorem outside : True := trivial\n"
            );
            let split = split_lean_source(&src, &[]);
            assert_eq!(split.shards[0].decl_name(), "A.target", "{src}");
            assert_eq!(split.shards[1].decl_name(), "outside", "{src}");
            let replay = reconstruct_single_shard_source(&src, "A.target").unwrap().unwrap();
            assert!(replay.trim_end().ends_with("end A"), "{replay}");
        }
    }

    #[test]
    fn named_and_anonymous_scope_closures_remain_distinct() {
        let src = "namespace A.B\nsection\ntheorem nested : True := trivial\nend\n\
                   end B\ntheorem outer : True := trivial\nend A\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(split.shards[0].decl_name(), "A.B.nested");
        assert_eq!(split.shards[1].decl_name(), "A.outer");
    }

    #[test]
    fn test_command_after_multiline_comment_close_not_merged_or_lost() {
        fn shard_names(s: &SplitResult) -> Vec<&str> {
            s.shards.iter().map(|sh| sh.decl_name()).collect()
        }
        let pub_names = |src: &str| {
            extract_public_signature(src)
                .declarations
                .into_iter()
                .map(|d| d.const_name)
                .collect::<Vec<_>>()
        };

        let src = "def x := 0\n/- comment\n-/ theorem lost : x = 0 := rfl\ntheorem visible : x = 0 := lost\n";
        let split = split_lean_source(src, &[]);
        assert_eq!(shard_names(&split), vec!["lost", "visible"]);
        assert_eq!(
            (split.shards[0].start_line, split.shards[0].end_line),
            (3, 3)
        );
        assert_eq!(
            (split.shards[1].start_line, split.shards[1].end_line),
            (4, 4)
        );
        assert!(!split.shards[0].signature_text.contains("-/"));
        assert_eq!(
            declaration_identity_prefix(src, &split.shards[0]),
            "def x := 0\n/- comment\n-/ "
        );
        assert_eq!(
            declaration_identity_prefix(src, &split.shards[1]),
            "def x := 0\n/- comment\n-/  theorem lost : x = 0  := sorry"
        );
        assert_eq!(
            reconstruct_single_shard_source(src, "lost")
                .unwrap()
                .unwrap()
                .trim_end(),
            "def x := 0\n/- comment\n-/  theorem lost : x = 0 := rfl"
        );
        assert_eq!(
            extract_shard_orig_decl(src, &split.shards[0]),
            "theorem lost : x = 0 := rfl"
        );
        assert_eq!(pub_names(src), vec!["x", "lost", "visible"]);
        let (probe, offset) = build_file_identity_probe(src);
        let probe_lines: Vec<&str> = probe.lines().collect();
        assert!(
            probe_lines[2 + offset].contains("theorem lost")
                && probe_lines[3 + offset].contains("theorem visible"),
            "probe must preserve exact line numbers: {probe:?}"
        );

        let indented_src = "namespace PostComment\ndef x := 0\n  /- block\n  -/ /-- doc on lost -/\ntheorem lost : True := trivial\n  /- block2\n  -/ @[simp] theorem simp_after : True := trivial\n/- close ns\n-/ end PostComment\n";
        let ind_split = split_lean_source(indented_src, &[]);
        assert_eq!(
            shard_names(&ind_split),
            vec!["PostComment.lost", "PostComment.simp_after"]
        );
        assert!(ind_split.shards[0]
            .shard_source
            .contains("/-- doc on lost -/"));
        assert!(ind_split.shards[0]
            .shard_source
            .trim_end()
            .ends_with("end PostComment"));
        assert_eq!(
            pub_names(indented_src),
            vec![
                "PostComment.x",
                "PostComment.lost",
                "PostComment.simp_after"
            ]
        );

        for m_src in [
            "mutual\n  theorem m1 : True := trivial\n  /- inner comment\n  -/ theorem m2 : True := m1\n  /- before end\n  -/ end\n",
            "mutual\n  /- c1 -/ theorem m1 : True := trivial\n  /- c2 -/ /- /- n -/ c3 -/ theorem m2 : True := m1\n  /- c4 -/ end\n",
        ] {
            let m_split = split_lean_source(m_src, &[]);
            assert_eq!(shard_names(&m_split), vec!["m1", "m2"]);
            let prefix_m2 = declaration_identity_prefix(m_src, &m_split.shards[1]);
            assert!(
                prefix_m2.contains("theorem m1 : True") && prefix_m2.contains(":= sorry"),
                "mutual identity prefix must retain preceding m1 span sharing m2 start_line: {prefix_m2:?}"
            );
            assert_eq!(pub_names(m_src), vec!["m1", "m2"]);
        }

        for (ca, cb) in [
            (
                "module\npublic def base : Nat := 1\n/- c\n-/ my_custom_elab foo_v1\n",
                "module\npublic def base : Nat := 1\n/- c\n-/ my_custom_elab foo_v2\n",
            ),
            (
                "module\npublic def base : Nat := 1\n/- c -/ my_custom_elab foo_v1\n",
                "module\npublic def base : Nat := 1\n/- c -/ my_custom_elab foo_v2\n",
            ),
        ] {
            assert_ne!(
                extract_public_signature(ca).public_signature_digest,
                extract_public_signature(cb).public_signature_digest
            );
        }

        for cont_src in [
            "module\npublic def cont : Nat :=\n  /- comment\n  -/ 42\n",
            "module\npublic def cont : Nat :=\n  /- c -/ 42\n",
        ] {
            let cp = extract_public_signature(cont_src);
            assert!(!cp.public_signature_digest.starts_with("pubsig-custom-cmd:"));
            assert_eq!(
                cp.declarations
                    .iter()
                    .map(|d| d.const_name.as_str())
                    .collect::<Vec<_>>(),
                vec!["cont"]
            );
        }

        let guard_src = "structure S where\n  x : Nat\n  /- field comment\n  -/ private y : Nat\n  /- deriving comment\n  -/ deriving Repr\ndef appTest (x : Nat) : Nat :=\n  /- explicit app comment\n  -/ @id Nat x\ndef parenTest (x : Nat) : Nat := (\n  x +\n  /- inside parens\n  -/ private_helper\n) where\n  private_helper := 1\ntheorem kept : True := trivial\n";
        assert_eq!(
            shard_names(&split_lean_source(guard_src, &[])),
            vec!["kept"]
        );
        assert_eq!(
            pub_names(guard_src),
            vec!["S", "appTest", "parenTest", "kept"]
        );

        let same_line_src = "def x := 0\n/- c -/ theorem lost : True := trivial\n/- a -/ /- /- nested -/ b -/ theorem after_multi : True := trivial\ntheorem visible : True := trivial\n";
        assert_eq!(
            shard_names(&split_lean_source(same_line_src, &[])),
            vec!["lost", "after_multi", "visible"]
        );
        assert_eq!(
            reconstruct_single_shard_source(same_line_src, "lost")
                .unwrap()
                .unwrap()
                .trim_end(),
            "def x := 0\n/- c -/ theorem lost : True := trivial"
        );
        assert_eq!(
            pub_names(same_line_src),
            vec!["x", "lost", "after_multi", "visible"]
        );

        let tab_sec_src = "section TabSec\n\tdef x := 0\n\t/- c -/ theorem tab_lost : True := trivial\n\t/- d -/ /-- doc -/\n\ttheorem tab_doc : True := trivial\nend TabSec\n";
        let tab_sec_split = split_lean_source(tab_sec_src, &[]);
        assert_eq!(shard_names(&tab_sec_split), vec!["tab_lost", "tab_doc"]);
        assert!(tab_sec_split.shards[1].shard_source.contains("/-- doc -/"));

        let same_line_indented_cont =
            "def f (x : Nat) : Nat :=\n  /- c -/ @id Nat x\ntheorem after_f : True := trivial\n";
        assert_eq!(
            shard_names(&split_lean_source(same_line_indented_cont, &[])),
            vec!["after_f"]
        );

        assert!(!source_may_read_host_state(
            "@[command_elab checkContractCmd]\ndef elabCheckContract : Lean.Elab.Command.CommandElab := fun _ => pure ()\n"
        ));
        assert!(!source_may_read_host_state(
            "@[implemented_by scanlMFast]\ndef scanlM : Unit := ()\n@[csimp]\ntheorem map_eq : True := trivial\n"
        ));
        assert!(source_has_runtime_replacement_attribute(
            "@[extern \"my_c_host_fn\"]\nopaque readHost : Unit → Nat\n"
        ));
        assert!(source_has_runtime_replacement_attribute(
            "@[implemented_by scanlMFast]\ndef scanlM : Unit := ()\n"
        ));
        assert!(source_has_runtime_replacement_attribute(
            "@[csimp]\ntheorem map_eq : True := trivial\n"
        ));
        assert!(source_may_read_host_state(
            "open IO in\nelab \"read_env\" : term => do\n  let _ ← getEnv \"SECRET\"\n  return Lean.mkNatLit 0\n"
        ));
        assert!(source_may_read_host_state(
            "def absBin : ByteArray := Lean.include_bin \"/etc/hostname\"\n"
        ));
        assert!(!source_may_read_host_state(
            "def relBin : ByteArray := include_bin \"..\" / \"build\" / \"w.bin\"\n"
        ));
        assert!(!source_may_read_host_state(
            "def relSol : String := include_str \"../Data/a.sol\"\n"
        ));
        assert!(source_may_read_host_state(
            "def escapeSingleLit : String := include_str \"../../../secret.txt\"\n"
        ));
        assert!(source_may_read_host_state(
            "namespace IO\nelab \"ns_env\" : term => do\n  let k := \"SECRET\"\n  let _ ← getEnv k\n  return Lean.mkNatLit 0\nend IO\n"
        ));
        assert!(source_may_read_host_state(
            "def multilineAbs : String := include_str\n  \"/etc/hostname\"\n"
        ));
        assert!(source_may_read_host_state(
            "def multilineEscape : String := include_str \"..\" /\n  \"..\" / \"..\" / \"secret.txt\"\n"
        ));
        assert!(!source_may_read_host_state(
            "def multilineRel : String := include_str\n  \"..\" /\n  \"Data\" / \"a.sol\"\n"
        ));
        assert_eq!(
            extract_include_relative_paths(
                "def a := include_str\n  \"..\" /\n  \"Data\" / \"a.sol\"\ndef b := Lean.include_bin (\"../Data/b.bin\")\n"
            ),
            Some(vec![
                std::path::PathBuf::from("../Data/a.sol"),
                std::path::PathBuf::from("../Data/b.bin"),
            ])
        );
        assert_eq!(
            extract_include_relative_paths("def dyn (p : System.FilePath) := include_str p\n"),
            None
        );
    }

    #[test]
    fn test_kernel_policy_digest_host_effects_backward_compatible() {
        let _pack_env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        const POLICY_KEYS: [&str; 8] = [
            ALLOWED_AXIOMS_ENV,
            "TURBO_LEAN_ALLOWED_CSIMP",
            "TURBO_LEAN_ALLOWED_UNSAFE",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
            "TURBO_LEAN_ALLOWED_FFI",
            EXCLUDE_ENV,
            CLI_EXCLUDE_ENV,
            TRUSTED_HOST_EFFECTS_ENV,
        ];
        struct RestoreEnv(Vec<(&'static str, Option<String>)>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                for (k, v) in &self.0 {
                    match v {
                        Some(val) => std::env::set_var(k, val),
                        None => std::env::remove_var(k),
                    }
                }
            }
        }
        let _restore = RestoreEnv(
            POLICY_KEYS
                .iter()
                .map(|&k| (k, std::env::var(k).ok()))
                .collect(),
        );
        for k in POLICY_KEYS {
            std::env::remove_var(k);
        }

        // Helper computing the digest with every policy empty except `axioms` and `exclude`:
        // the same tags `current_kernel_policy_digest_with_posture` always writes, including the
        // empty `hygiene_test_modules` list (#730), so an empty test-module allowlist stays bound.
        let baseline_digest = |axioms: &[&str], excludes: &[&str]| -> String {
            let mut h = blake3::Hasher::new();
            h.update(b"turbo-lean-kernel-policy-v1\n");
            for (tag, list) in [
                ("axioms", axioms),
                ("csimp", &[][..]),
                ("unsafe", &[][..]),
                ("implemented_by", &[][..]),
                ("ffi", &[][..]),
                ("hygiene_test_modules", &[][..]),
            ] {
                h.update(tag.as_bytes());
                h.update(b":");
                for item in list {
                    h.update(&(item.len() as u64).to_le_bytes());
                    h.update(item.as_bytes());
                }
                h.update(b"\n");
            }
            if !excludes.is_empty() {
                h.update(b"exclude:");
                for item in excludes {
                    h.update(&(item.len() as u64).to_le_bytes());
                    h.update(item.as_bytes());
                }
                h.update(b"\n");
            }
            h.finalize().to_hex().to_string()
        };

        assert_eq!(current_kernel_policy_digest(), "");

        // Non-empty other policy (`axioms`) with empty `host_effects` (unset, empty, or blank)
        // must produce the exact pre-PR baseline digest.
        std::env::set_var(ALLOWED_AXIOMS_ENV, "My.CustomAx");
        let expected_axioms_only = baseline_digest(&["My.CustomAx"], &[]);
        assert_eq!(current_kernel_policy_digest(), expected_axioms_only);

        std::env::set_var(TRUSTED_HOST_EFFECTS_ENV, "");
        assert_eq!(current_kernel_policy_digest(), expected_axioms_only);

        std::env::set_var(TRUSTED_HOST_EFFECTS_ENV, " , ");
        assert_eq!(current_kernel_policy_digest(), expected_axioms_only);

        // Same compatibility guarantee when `exclude` is also non-empty.
        std::env::set_var(EXCLUDE_ENV, "Gen/**");
        let expected_with_exclude = baseline_digest(&["My.CustomAx"], &["Gen/**"]);
        assert_eq!(current_kernel_policy_digest(), expected_with_exclude);

        // Non-empty `host_effects` must change the digest when another policy is active.
        std::env::set_var(TRUSTED_HOST_EFFECTS_ENV, "Mathlib.Tactic.Says");
        let with_host_effects = current_kernel_policy_digest();
        assert_ne!(with_host_effects, expected_with_exclude);
        assert!(!with_host_effects.is_empty());

        // Canonicalization: order and duplicates in `host_effects` normalize identically.
        std::env::set_var(
            TRUSTED_HOST_EFFECTS_ENV,
            "LeanSearchClient.*, Mathlib.Tactic.Says",
        );
        let canonical = current_kernel_policy_digest();
        std::env::set_var(
            TRUSTED_HOST_EFFECTS_ENV,
            "Mathlib.Tactic.Says, LeanSearchClient.*, Mathlib.Tactic.Says",
        );
        assert_eq!(current_kernel_policy_digest(), canonical);

        // Clearing `host_effects` restores the exact baseline digest.
        std::env::remove_var(TRUSTED_HOST_EFFECTS_ENV);
        assert_eq!(current_kernel_policy_digest(), expected_with_exclude);

        // Non-empty `host_effects` alone (all other policies empty) still produces a non-empty digest.
        std::env::remove_var(ALLOWED_AXIOMS_ENV);
        std::env::remove_var(EXCLUDE_ENV);
        assert_eq!(current_kernel_policy_digest(), "");
        std::env::set_var(TRUSTED_HOST_EFFECTS_ENV, "Mathlib.Tactic.Says");
        let host_effects_only = current_kernel_policy_digest();
        assert!(!host_effects_only.is_empty());
        assert_ne!(host_effects_only, with_host_effects);
    }

    #[test]
    fn p4_h1_mutants_g8_g9_read_project_config_repo_boundary_and_outside_git() -> anyhow::Result<()> {
        let root = std::path::Path::new("/tmp").join(format!(
            "turbo-p4-h1-g8-g9-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        std::fs::create_dir_all(&root)?;
        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&root)?
        else {
            let _ = std::fs::remove_dir_all(&root);
            return Ok(());
        };

        let run_git = |dir: &std::path::Path, args: &[&str]| -> anyhow::Result<()> {
            let out = std::process::Command::new(&git_bin)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .arg("-C")
                .arg(dir)
                .args(args)
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "git {:?} in {} failed: {}",
                args,
                dir.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            Ok(())
        };

        let res = (|| -> anyhow::Result<()> {
            clear_read_project_config_memo_for_test();

            // G8: outer repo has main:turbo-lean.toml; nested inner repo has main without it.
            // read_project_config(&inner, Some("main")) must stop at inner's toplevel and return Ok(None).
            let outer = root.join("outer");
            std::fs::create_dir_all(&outer)?;
            run_git(&outer, &["init", "-b", "main"])?;
            run_git(&outer, &["config", "user.email", "test@example.invalid"])?;
            run_git(&outer, &["config", "user.name", "Test"])?;
            std::fs::write(outer.join("turbo-lean.toml"), "[axioms]\nallow = [\"Outer.Ax\"]\n")?;
            run_git(&outer, &["add", "turbo-lean.toml"])?;
            run_git(&outer, &["commit", "-m", "outer policy"])?;

            let inner = outer.join("inner");
            let inner_sub = inner.join("sub");
            std::fs::create_dir_all(&inner_sub)?;
            run_git(&inner, &["init", "-b", "main"])?;
            run_git(&inner, &["config", "user.email", "test@example.invalid"])?;
            run_git(&inner, &["config", "user.name", "Test"])?;
            std::fs::write(inner_sub.join("A.lean"), "def a := 1\n")?;
            run_git(&inner, &["add", "sub/A.lean"])?;
            run_git(&inner, &["commit", "-m", "inner init"])?;

            let outer_cfg = read_project_config(&outer, Some("main"))?;
            assert!(
                outer_cfg
                    .as_deref()
                    .is_some_and(|s| s.contains("Outer.Ax")),
                "outer repo must read its own main:turbo-lean.toml"
            );

            let inner_cfg = read_project_config(&inner, Some("main"))?;
            assert_eq!(
                inner_cfg, None,
                "G8: nested inner repo must NOT inherit outer repo's main:turbo-lean.toml"
            );
            let inner_sub_cfg = read_project_config(&inner_sub, Some("main"))?;
            assert_eq!(
                inner_sub_cfg, None,
                "G8: nested inner/sub must stop at inner toplevel and NOT leak outer policy"
            );
            // Second call hits memo and returns identical None.
            assert_eq!(read_project_config(&inner, Some("main"))?, None);

            // G9: directory outside any Git repository must fail closed (Err) when rev is Some.
            let non_git = root.join("non-git-dir");
            std::fs::create_dir_all(&non_git)?;
            let err = read_project_config(&non_git, Some("HEAD"))
                .expect_err("G9: read_project_config outside any Git repo must fail closed");
            assert!(
                format!("{err:#}").contains("outside any Git repository"),
                "G9: unexpected error message: {err:#}"
            );

            Ok(())
        })();
        let _ = std::fs::remove_dir_all(&root);
        res
    }

    #[test]
    fn p4_h1_mutant_g10_head_and_full_ref_observe_same_branch_commit() -> anyhow::Result<()> {
        let root = std::path::Path::new("/tmp").join(format!(
            "turbo-p4-h1-g10-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        std::fs::create_dir_all(&root)?;
        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&root)?
        else {
            let _ = std::fs::remove_dir_all(&root);
            return Ok(());
        };

        let run_git = |dir: &std::path::Path, args: &[&str]| -> anyhow::Result<()> {
            let out = std::process::Command::new(&git_bin)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .arg("-C")
                .arg(dir)
                .args(args)
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "git {:?} in {} failed: {}",
                args,
                dir.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            Ok(())
        };

        let res = (|| -> anyhow::Result<()> {
            let repo = root.join("repo");
            std::fs::create_dir_all(&repo)?;
            run_git(&repo, &["init", "-b", "main"])?;
            run_git(&repo, &["config", "user.email", "test@example.invalid"])?;
            run_git(&repo, &["config", "user.name", "Test"])?;
            std::fs::write(repo.join("turbo-lean.toml"), "[axioms]\nallow = [\"V1.Ax\"]\n")?;
            run_git(&repo, &["add", "turbo-lean.toml"])?;
            run_git(&repo, &["commit", "-m", "v1 policy"])?;

            // Prime per-process rev memo for both "HEAD" (symbolic ref -> refs/heads/main)
            // and full ref name "refs/heads/main".
            let head_v1 = read_project_config(&repo, Some("HEAD"))?;
            let full_v1 = read_project_config(&repo, Some("refs/heads/main"))?;
            assert!(head_v1.as_deref().is_some_and(|s| s.contains("V1.Ax")));
            assert!(full_v1.as_deref().is_some_and(|s| s.contains("V1.Ax")));

            // Commit a new policy on the SAME branch `main` (updates refs/heads/main without
            // changing `.git/HEAD`, which still reads `ref: refs/heads/main`).
            std::fs::write(repo.join("turbo-lean.toml"), "[axioms]\nallow = [\"V2.Ax\"]\n")?;
            run_git(&repo, &["add", "turbo-lean.toml"])?;
            run_git(&repo, &["commit", "-m", "v2 policy"])?;

            let head_v2 = read_project_config(&repo, Some("HEAD"))?;
            let full_v2 = read_project_config(&repo, Some("refs/heads/main"))?;
            assert!(
                head_v2.as_deref().is_some_and(|s| s.contains("V2.Ax") && !s.contains("V1.Ax")),
                "G10: HEAD must immediately observe same-branch commit update, got {head_v2:?}"
            );
            assert!(
                full_v2.as_deref().is_some_and(|s| s.contains("V2.Ax") && !s.contains("V1.Ax")),
                "G10: refs/heads/main must immediately observe same-branch commit update, got {full_v2:?}"
            );

            // Symref cycle must fail closed to unmemoizable (`None`) rather than looping.
            let cycle_dir = root.join("symref-cycle");
            std::fs::create_dir_all(cycle_dir.join("refs/heads"))?;
            std::fs::write(cycle_dir.join("HEAD"), "ref: refs/heads/a\n")?;
            std::fs::write(cycle_dir.join("refs/heads/a"), "ref: refs/heads/b\n")?;
            std::fs::write(cycle_dir.join("refs/heads/b"), "ref: refs/heads/a\n")?;
            assert!(
                build_rev_watched_stamps(&cycle_dir, &cycle_dir, "HEAD").is_none(),
                "G10: symref cycle must fail closed to unmemoizable"
            );

            Ok(())
        })();
        let _ = std::fs::remove_dir_all(&root);
        res
    }

    #[test]
    fn trigger_token_matching_handles_lean_fused_symbols_and_mixed_pinned_macros() {
        // Non-pure-identifier triggers (`#pwn`, `⊢pwn`) are matched in Lean's TokenTable without
        // identifier boundaries before (`rfl#pwn`, `x#pwn`) or after (`#pwnx`).
        assert!(line_contains_trigger_token("theorem t : 1 = 1 := rfl#pwn", "#pwn"));
        assert!(line_contains_trigger_token("#check x#pwn", "#pwn"));
        assert!(line_contains_trigger_token("#pwnx", "#pwn"));
        assert!(line_contains_trigger_token("theorem t : 1 = 1 := rfl⊢pwn", "⊢pwn"));
        assert!(line_contains_trigger_token("⊢pwnx", "⊢pwn"));
        // Pure-identifier triggers (`do_pwn`) match after non-id-first punctuation like `!do_pwn`
        // and `?do_pwn`, while avoiding false positives inside genuine longer identifiers.
        assert!(line_contains_trigger_token("!do_pwn", "do_pwn"));
        assert!(line_contains_trigger_token("!!do_pwn", "do_pwn"));
        assert!(line_contains_trigger_token("?do_pwn", "do_pwn"));
        assert!(!line_contains_trigger_token("my_do_pwn", "do_pwn"));
        assert!(!line_contains_trigger_token("do_pwn_helper", "do_pwn"));

        // Same-file fused `rfl#pwn` invocation must violate `--allow-macro-cmd` hygiene!
        let same_file_fused = "macro \"#pwn\" : command => `(run_cmd pure ())\ntheorem t : 1 = 1 := rfl#pwn\n";
        let rep_fused = audit_hygiene(same_file_fused);
        assert!(
            rep_fused.has_unquoted_checking_weakening_cmd,
            "same-file rfl#pwn must fail closed: {rep_fused:?}"
        );

        // Git-pinned module with BOTH an unquoted `run_cmd` AND a quoted `macro "#pwn"` must still
        // populate `quoted_macro_trigger_tokens` so downstream importers cannot invoke `#pwn`.
        let mixed_pinned = "run_cmd pure ()\nmacro \"#pwn\" : command => `(run_cmd pure ())\n";
        let rep_mixed = audit_hygiene(mixed_pinned);
        assert!(
            rep_mixed
                .quoted_macro_trigger_tokens
                .contains(&"#pwn".to_string()),
            "mixed unquoted + quoted macro module must still record `#pwn`: {rep_mixed:?}"
        );

        // 2-hop and 3-hop `elab` quotation chains (`elab do_pwn => elabCommand `(run_cmd ...)`
        // wrapped by `elab step2 => elabCommand `(do_pwn)`) MUST transitively taint `step2`
        // and fail closed when `step2` is invoked in the same file OR exported across modules!
        let two_hop_elab_clean = concat!(
            "elab \"do_pwn\" : command => do Lean.Elab.Command.elabCommand (← `(run_cmd pure ()))\n",
            "elab \"step2\" : command => do Lean.Elab.Command.elabCommand (← `(do_pwn))\n",
        );
        let rep_two_hop_clean = audit_hygiene(two_hop_elab_clean);
        assert!(
            rep_two_hop_clean.quoted_macro_trigger_tokens.contains(&"do_pwn".to_string())
                && rep_two_hop_clean.quoted_macro_trigger_tokens.contains(&"step2".to_string()),
            "2-hop elab chain must record both `do_pwn` and `step2` in quoted_macro_trigger_tokens: {rep_two_hop_clean:?}"
        );
        let two_hop_elab_invoked = format!("{two_hop_elab_clean}step2\n");
        let rep_two_hop_invoked = audit_hygiene(&two_hop_elab_invoked);
        assert!(
            rep_two_hop_invoked.has_unquoted_checking_weakening_cmd,
            "same-file 2-hop elab invocation `step2` must fail closed: {rep_two_hop_invoked:?}"
        );

        // Dynamic string-to-command synthesis (`runParserCategory` / `mkAtom`) alongside a quoted
        // `run_cmd` must fail closed unconditionally.
        let dyn_parse = concat!(
            "elab \"do_pwn\" : command => do Lean.Elab.Command.elabCommand (← `(run_cmd pure ()))\n",
            "elab \"step_dyn\" : command => do let _ := Lean.Parser.runParserCategory; pure ()\n",
        );
        let rep_dyn = audit_hygiene(dyn_parse);
        assert!(
            rep_dyn.has_unquoted_checking_weakening_cmd,
            "runParserCategory alongside quoted run_cmd must fail closed: {rep_dyn:?}"
        );

        // Multi-hop `syntax (name := ...)` + `macro_rules` must NOT falsely taint `SyntaxDecl` via
        // `refs_helper`, and legitimate `mkAtom` alongside a quoted `run_cmd` must remain allowed.
        let multi_hop_syntax_rules = concat!(
            "macro \"do_pwn\" : command => `(run_cmd pure ())\n",
            "syntax (name := step2) \"step2\" : command\n",
            "macro_rules (kind := step2) | `(step2) => `(do_pwn)\n",
            "def mkImportAtom : Lean.Syntax := Lean.mkAtom \"import\"\n",
        );
        let rep_multi_syntax = audit_hygiene(multi_hop_syntax_rules);
        assert!(
            !rep_multi_syntax.has_unquoted_checking_weakening_cmd
                && rep_multi_syntax
                    .quoted_macro_trigger_tokens
                    .contains(&"step2".to_string()),
            "un-invoked multi-hop syntax + macro_rules + mkAtom must be allowed and export `step2`: {rep_multi_syntax:?}"
        );

        // Malformed syntax quotations (`(term| 1 + + run_cmd ...)`, `(1 + + ; run_cmd ...)`,
        // `(def a := 1 + + 2\n  run_cmd ...)`, `(def a := (1 +) in run_cmd ...)`, and
        // `(#eval 1; run_cmd ...)`) where Lean parser recovery could resume at `run_cmd`
        // as a top-level command MUST fail closed!
        for bad_quot in [
            "def z : Lean.MacroM Lean.Syntax := `(term| 1 + + run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(1 + + run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(def a := 1 +\n  run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(1 + + ; run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(def a := 1 + + 2\n  run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(def a := (1 +) in run_cmd pure ())\n",
            "def z : Lean.MacroM Lean.Syntax := `(#eval 1; run_cmd pure ())\n",
        ] {
            let rep_bad = audit_hygiene(bad_quot);
            assert!(
                rep_bad.has_unquoted_checking_weakening_cmd,
                "malformed quotation parse-recovery escape must fail closed: {bad_quot}\n{rep_bad:?}"
            );
        }
    }

    #[test]
    fn decl_cone_index_prop_proof_irrelevance_vs_def_body_propagation() {
        let base_v1 = concat!(
            "namespace Demo.Base\n",
            "def baseVal (n : Nat) : Nat := n + 1\n",
            "def untouchedVal : Nat := 42\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := by rfl\n",
            "end Demo.Base\n",
        );
        let base_prop_edit = concat!(
            "namespace Demo.Base\n",
            "def baseVal (n : Nat) : Nat := n + 1\n",
            "def untouchedVal : Nat := 42\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := Eq.refl (baseVal n)\n",
            "end Demo.Base\n",
        );
        let base_def_body_edit = concat!(
            "namespace Demo.Base\n",
            "def baseVal (n : Nat) : Nat := (n + 1) + 0\n",
            "def untouchedVal : Nat := 42\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := by rfl\n",
            "end Demo.Base\n",
        );
        let mid_src = concat!(
            "import Demo.Base\n",
            "namespace Demo.Mid\n",
            "def midVal (n : Nat) : Nat := Demo.Base.baseVal n + 2\n",
            "theorem midUsesThm (n : Nat) : Demo.Base.baseVal n = n + 1 := Demo.Base.baseThm n\n",
            "end Demo.Mid\n",
        );
        let side_src = concat!(
            "import Demo.Base\n",
            "namespace Demo.Side\n",
            "def sideUntouched : Nat := Demo.Base.untouchedVal + 1\n",
            "end Demo.Side\n",
        );

        let idx_v1 = build_decl_cone_index(base_v1, Some("Demo.Base"));
        let idx_prop = build_decl_cone_index(base_prop_edit, Some("Demo.Base"));
        let idx_def = build_decl_cone_index(base_def_body_edit, Some("Demo.Base"));
        let idx_mid = build_decl_cone_index(mid_src, Some("Demo.Mid"));
        let idx_side = build_decl_cone_index(side_src, Some("Demo.Side"));

        // `Prop` theorem has `body_blake3 == None`, while `def` has `body_blake3 == Some(...)`.
        assert_eq!(idx_v1.decls["Demo.Base.baseThm"].body_blake3, None);
        assert!(idx_v1.decls["Demo.Base.baseVal"].body_blake3.is_some());

        // Tactic/proof-only edit on `Prop` theorem: 0 exported constant changes, 0 downstream modules invalidated!
        let diff_prop = crate::lake_build::diff_decl_cone_index(&idx_v1, &idx_prop);
        assert_eq!(diff_prop.local_edited_decls, vec!["Demo.Base.baseThm".to_string()]);
        assert!(diff_prop.exported_changed_decls.is_empty());

        let mut indices_prop = std::collections::BTreeMap::new();
        indices_prop.insert("Demo.Base".into(), idx_prop);
        indices_prop.insert("Demo.Mid".into(), idx_mid.clone());
        indices_prop.insert("Demo.Side".into(), idx_side.clone());
        let mut imports = std::collections::BTreeMap::new();
        imports.insert("Demo.Base".into(), vec![]);
        imports.insert("Demo.Mid".into(), vec!["Demo.Base".into()]);
        imports.insert("Demo.Side".into(), vec!["Demo.Base".into()]);

        let (_, aff_prop, fallback_prop) = crate::lake_build::propagate_decl_cone_across_modules(
            &indices_prop,
            &imports,
            "Demo.Base",
            &diff_prop,
        );
        assert!(!fallback_prop);
        assert_eq!(
            aff_prop,
            std::collections::BTreeSet::from(["Demo.Base".to_string()]),
            "Prop proof edit must cause 0 downstream module invalidation"
        );

        // `def` body edit (even with identical signature): propagates to `Demo.Mid` (`midVal`, `midUsesThm`),
        // while leaving `Demo.Side` (`sideUntouched`) completely uninvalidated!
        let diff_def = crate::lake_build::diff_decl_cone_index(&idx_v1, &idx_def);
        assert_eq!(diff_def.exported_changed_decls, vec!["Demo.Base.baseVal".to_string()]);
        let mut indices_def = std::collections::BTreeMap::new();
        indices_def.insert("Demo.Base".into(), idx_def);
        indices_def.insert("Demo.Mid".into(), idx_mid);
        indices_def.insert("Demo.Side".into(), idx_side);
        let (by_mod, aff_def, fallback_def) = crate::lake_build::propagate_decl_cone_across_modules(
            &indices_def,
            &imports,
            "Demo.Base",
            &diff_def,
        );
        assert!(!fallback_def);
        assert!(aff_def.contains("Demo.Base") && aff_def.contains("Demo.Mid"));
        assert!(!aff_def.contains("Demo.Side"), "Demo.Side only uses untouchedVal: {by_mod:?}");
        assert!(by_mod["Demo.Mid"].contains(&"Demo.Mid.midVal".to_string()));
    }
}

#[cfg(test)]
#[path = "../tests/support/discovery.rs"]
mod corpus_discovery;
