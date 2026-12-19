//! HTTP Remote Coordinator (`turbo-lean serve`) for CAS Delta Sync, Zygote Shard Verification,
//! and Perceus / CUDA Fast-Check Offload.

use crate::db::{now_unix, TurboStore};
use crate::pack::{
    compile_fastcheck_c_to_bin, compute_fastcheck_binary_key, compute_fastcheck_binary_key_parts,
    encode_hex_bytes, ensure_shared_fastcheck_out, export_pack_filtered_bytes,
    export_pack_filtered_with_mode, get_store_manifest, import_pack_bytes_with_policy,
    is_valid_cached_fastcheck_out, next_tmp_id, resolve_pack_import_trust_domain,
    run_or_read_cached_fastcheck_bin, save_compiled_bin_to_shared, shared_cas_blobs_dir,
    shared_fastcheck_cgen_path, try_import_from_shared_cas_with_domain, try_parse_v3_header,
    try_populate_cached_bin_from_shared, CheckShardHttpRequest, CheckShardsBatchRequest,
    CheckShardsBatchResponse, ExportDeltaRequest, FastCheckHttpRequest,
    FASTCHECK_NO_MAIN_SUFFIX, FASTCHECK_PRELUDE_HARNESS,
};
use anyhow::{Context, Result};
use std::collections::HashSet;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;

enum LocalOrTcpStream {
    Tcp(std::net::TcpStream),
    Unix(std::os::unix::net::UnixStream),
}

thread_local! {
    static LOCAL_REPLY: std::cell::RefCell<Option<Option<crate::zygote::LocalPayload>>> = const { std::cell::RefCell::new(None) };
}

impl Read for LocalOrTcpStream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        match self { Self::Tcp(s) => s.read(buf), Self::Unix(s) => s.read(buf) }
    }
}

impl Write for LocalOrTcpStream {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        match self { Self::Tcp(s) => s.write(buf), Self::Unix(s) => s.write(buf) }
    }
    fn flush(&mut self) -> std::io::Result<()> {
        match self { Self::Tcp(s) => s.flush(), Self::Unix(s) => s.flush() }
    }
}

struct ServerActivity {
    last_completed: std::time::Instant,
    active: usize,
}

impl ServerActivity {
    fn admit(&mut self) -> bool {
        if self.active >= 64 {
            return false;
        }
        self.active += 1;
        true
    }

    fn complete(&mut self, now: std::time::Instant) {
        self.last_completed = now;
        self.active -= 1;
    }

    fn expired(&self, now: std::time::Instant, ttl: Option<std::time::Duration>) -> bool {
        self.active == 0 && ttl.is_some_and(|ttl| now.duration_since(self.last_completed) >= ttl)
    }
}

fn materialize_request_body(body: Vec<u8>, shared: Option<&str>) -> Result<(Vec<u8>, Option<u64>)> {
    let payload = shared.map(crate::zygote::LocalPayload::read).transpose()?;
    let timeout = |bytes: &[u8]| {
        serde_json::from_slice::<serde_json::Value>(bytes)
            .ok()
            .and_then(|v| v.get("timeout_ms").and_then(|v| v.as_u64()))
    };
    let request_timeout = payload
        .as_deref()
        .and_then(timeout)
        .or_else(|| timeout(&body));
    Ok((payload.unwrap_or(body), request_timeout))
}

/// Maximum number of header lines accepted per request head.
const MAX_HEAD_LINES: usize = 256;

/// Parsed request head (request line + bounded headers).
struct RequestHead {
    method: String,
    path: String,
    content_len: usize,
    token: Option<String>,
    bearer: Option<String>,
    shared_payload: Option<String>,
}

/// Deterministic head-level rejection reasons (`HeadError::Io` keeps the
/// historical silent close for vanished peers; every framing violation gets a
/// structured HTTP error).
#[derive(Debug)]
enum HeadError {
    Io,
    Truncated(&'static str),
    Malformed(&'static str),
    TooLarge(&'static str),
}

/// ASCII-case-insensitive prefix test on raw bytes: multi-byte UTF-8 in a
/// header name or value can never panic (byte-slicing `&line[..n]` would).
fn line_has_prefix(line: &str, prefix: &str) -> bool {
    line.as_bytes()
        .get(..prefix.len())
        .is_some_and(|head| head.eq_ignore_ascii_case(prefix.as_bytes()))
}

fn line_value(line: &str, prefix: &str) -> String {
    line.get(prefix.len()..).unwrap_or("").trim().to_string()
}

/// Parse the request head with per-line and per-count bounds so adversarial
/// daemon socket framing (multi-byte header names, oversized lines, header
/// floods, garbage request lines) is rejected fail-closed: 0 panics, 0
/// unbounded buffering, 0 hangs.
fn read_request_head(reader: &mut impl BufRead) -> Result<RequestHead, HeadError> {
    let mut line = String::new();
    match crate::zygote::read_bounded_line(reader, &mut line) {
        Ok(crate::zygote::BoundedLine::Line) => {}
        Ok(crate::zygote::BoundedLine::TooLong) => {
            return Err(HeadError::TooLarge("request line too large"))
        }
        Ok(_) => return Err(HeadError::Truncated("truncated request head")),
        Err(_error) => return Err(HeadError::Io),
    }
    let mut parts = line.split_whitespace();
    let (method, path) = match (parts.next(), parts.next()) {
        (Some(method), Some(path)) => (method.to_string(), path.to_string()),
        _ => return Err(HeadError::Malformed("malformed request line")),
    };
    let mut head = RequestHead {
        method,
        path,
        content_len: 0,
        token: None,
        bearer: None,
        shared_payload: None,
    };
    let mut lines = 0usize;
    loop {
        match crate::zygote::read_bounded_line(reader, &mut line) {
            Ok(crate::zygote::BoundedLine::Line) => {}
            Ok(crate::zygote::BoundedLine::TooLong) => {
                return Err(HeadError::TooLarge("header line too large"))
            }
            Ok(_) => break,
            Err(_error) => return Err(HeadError::Io),
        }
        if line.trim().is_empty() {
            break;
        }
        lines += 1;
        if lines > MAX_HEAD_LINES {
            return Err(HeadError::TooLarge("too many header lines"));
        }
        if line_has_prefix(&line, "content-length:") {
            head.content_len = line_value(&line, "content-length:").parse().unwrap_or(0);
        } else if line_has_prefix(&line, "x-turbo-shm:") {
            head.shared_payload = Some(line_value(&line, "x-turbo-shm:"));
        } else if line_has_prefix(&line, "x-turbo-token:") {
            head.token = Some(line_value(&line, "x-turbo-token:"));
        } else if line_has_prefix(&line, "authorization:") {
            let auth = line_value(&line, "authorization:");
            if line_has_prefix(&auth, "bearer ") {
                head.bearer = Some(auth.get(7..).unwrap_or_default().trim().to_string());
            }
        }
    }
    Ok(head)
}

/// Bounded drain of a rejected request's unread input so the structured error
/// reply is delivered before the socket closes (avoids RST discards) without
/// letting a peer hold the handler open (the 2s read timeout bounds each read).
fn drain_request_remainder(reader: &mut impl Read) {
    let mut sink = [0u8; 8192];
    let mut remaining = 1024 * 1024;
    while remaining > 0 {
        match reader.read(&mut sink) {
            Ok(0) | Err(_) => break,
            Ok(n) => remaining -= n,
        }
    }
}

/// Answer a head-level rejection with a structured JSON error; `HeadError::Io`
/// keeps the historical silent close (the peer is gone or timed out).
fn write_head_rejection(stream: &mut impl Write, error: &HeadError) {
    let (status, detail) = match error {
        HeadError::Io => return,
        HeadError::Truncated(detail) | HeadError::Malformed(detail) => (400u16, *detail),
        HeadError::TooLarge(detail) => (431, *detail),
    };
    let _ = write_json_response(
        stream,
        status,
        &serde_json::json!({"ok": false, "error": "bad_request", "detail": detail}),
    );
}

fn apply_mcp_timeout(request: &mut serde_json::Value, timeout: Option<u64>) {
    if let (Some(timeout), Some(object)) = (timeout, request.as_object_mut()) {
        object.insert("timeout_ms".into(), serde_json::json!(timeout));
    }
}

fn normalize_mcp_workspace(
    request: &mut serde_json::Value,
    project_dir: Option<&Path>,
    caller_cwd: &Path,
) -> Option<std::path::PathBuf> {
    let explicit = request
        .pointer("/params/arguments/project_dir")
        .or_else(|| request.pointer("/params/arguments/worktree"))
        .and_then(|v| v.as_str())
        .map(std::path::PathBuf::from)
        .or_else(|| project_dir.map(Path::to_path_buf))
        .map(|p| {
            if p.is_relative() {
                caller_cwd.join(p)
            } else {
                p
            }
        });
    let base = explicit.as_deref().unwrap_or(caller_cwd);
    let is_pool_evict =
        request.pointer("/params/name").and_then(|v| v.as_str()) == Some("pool.evict");
    if let Some(args) = request
        .pointer_mut("/params/arguments")
        .and_then(|v| v.as_object_mut())
    {
        let has_worktree = args.contains_key("worktree");
        if let Some(wt) = args.get("worktree").and_then(|v| v.as_str()) {
            if !wt.is_empty() && Path::new(wt).is_relative() {
                let joined = caller_cwd.join(wt);
                let norm = fs::canonicalize(&joined).unwrap_or(joined);
                args.insert("worktree".into(), serde_json::json!(norm));
            }
        }
        if is_pool_evict {
            if let Some(lbl) = args.get("label").and_then(|v| v.as_str()) {
                if !lbl.is_empty() && lbl != "*" && !lbl.eq_ignore_ascii_case("all") {
                    let cand = if Path::new(lbl).is_relative() {
                        caller_cwd.join(lbl)
                    } else {
                        std::path::PathBuf::from(lbl)
                    };
                    if cand.exists() {
                        let norm = fs::canonicalize(&cand).unwrap_or(cand);
                        args.insert("label".into(), serde_json::json!(norm));
                    }
                }
            }
        }
        let file_base = args
            .get("worktree")
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty())
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| base.to_path_buf());
        for key in ["file", "cache_dir"] {
            if let Some(path) = args.get(key).and_then(|v| v.as_str()) {
                if !path.is_empty() && Path::new(path).is_relative() {
                    let root = if key == "file" {
                        file_base.as_path()
                    } else {
                        base
                    };
                    args.insert(key.into(), serde_json::json!(root.join(path)));
                }
            }
        }
        if let Some(project) = &explicit {
            if !has_worktree {
                args.insert("project_dir".into(), serde_json::json!(project));
            }
        }
    }
    explicit
}

#[cfg(test)]
mod request_head_tests {
    use super::{read_request_head, HeadError};

    fn parse(raw: &[u8]) -> Result<super::RequestHead, HeadError> {
        read_request_head(&mut &raw[..])
    }

    #[test]
    fn valid_head_and_body_framing_parses() {
        let head = parse(b"POST /mcp HTTP/1.1\r\ncontent-length: 5\r\nx-turbo-token: tok\r\n\r\nhello")
            .unwrap();
        assert_eq!(head.method, "POST");
        assert_eq!(head.path, "/mcp");
        assert_eq!(head.content_len, 5);
        assert_eq!(head.token.as_deref(), Some("tok"));
        assert!(head.bearer.is_none() && head.shared_payload.is_none());
        let head =
            parse(b"GET /export-local HTTP/1.1\r\nAuthorization: Bearer abc\r\nX-Turbo-Shm: payload-1-a\r\n\r\n")
                .unwrap();
        assert_eq!(head.method, "GET");
        assert_eq!(head.bearer.as_deref(), Some("abc"));
        assert_eq!(head.shared_payload.as_deref(), Some("payload-1-a"));
    }

    #[test]
    fn multibyte_header_names_and_values_never_panic() {
        // Regression (M11): `&hline[..15]` / `&auth_val[..7]` byte slicing
        // panicked on non-char boundaries; framing stays deterministic now.
        let head = parse("GET /health HTTP/1.1\r\ncontent-lengthé: 5\r\n\r\n".as_bytes()).unwrap();
        assert_eq!((head.method.as_str(), head.path.as_str(), head.content_len), ("GET", "/health", 0));
        let head = parse("GET /health HTTP/1.1\r\nauthorization: beareré\r\n\r\n".as_bytes()).unwrap();
        assert!(head.bearer.is_none());
        let head = parse("GET /health HTTP/1.1\r\nauthorizationé: bearer abc\r\n\r\n".as_bytes()).unwrap();
        assert!(head.bearer.is_none());
    }

    #[test]
    fn oversized_and_flooded_framing_is_rejected_fail_closed() {
        let oversized_header = format!("GET /h HTTP/1.1\r\nX-Big: {}\r\n\r\n", "A".repeat(17 * 1024));
        assert!(matches!(
            read_request_head(&mut oversized_header.as_bytes()),
            Err(HeadError::TooLarge("header line too large"))
        ));
        let oversized_line = format!("{}\r\n\r\n", "A".repeat(17 * 1024));
        assert!(matches!(
            read_request_head(&mut oversized_line.as_bytes()),
            Err(HeadError::TooLarge("request line too large"))
        ));
        let mut flood = b"GET /h HTTP/1.1\r\n".to_vec();
        for _ in 0..(super::MAX_HEAD_LINES + 1) {
            flood.extend_from_slice(b"X-Tiny: 1\r\n");
        }
        flood.extend_from_slice(b"\r\n");
        assert!(matches!(
            read_request_head(&mut flood.as_slice()),
            Err(HeadError::TooLarge("too many header lines"))
        ));
    }

    #[test]
    fn garbage_and_truncated_framing_is_rejected_fail_closed() {
        assert!(matches!(
            parse(b"garbage\r\n\r\n"),
            Err(HeadError::Malformed("malformed request line"))
        ));
        assert!(matches!(parse(b""), Err(HeadError::Truncated("truncated request head"))));
        // EOF right after the request line ends the head; the body read then
        // observes the truncation in the handler.
        let head = parse(b"GET /h HTTP/1.1\r\n").unwrap();
        assert_eq!((head.method.as_str(), head.path.as_str()), ("GET", "/h"));
        // Non-numeric content-length degrades to 0, the route layer answers 400.
        let head = parse(b"GET /h HTTP/1.1\r\ncontent-length: nope\r\n\r\n").unwrap();
        assert_eq!(head.content_len, 0);
    }

    #[test]
    fn duplicate_content_length_is_last_wins_and_case_insensitive() {
        let head = parse(b"POST /mcp HTTP/1.1\r\ncontent-length: 3\r\nCONTENT-LENGTH: 7\r\n\r\n").unwrap();
        assert_eq!(head.content_len, 7);
    }

    #[test]
    fn oversized_content_length_is_carried_for_the_413_gate() {
        let head =
            parse(b"POST /eval HTTP/1.1\r\ncontent-length: 999999999999\r\n\r\n").unwrap();
        assert_eq!(head.content_len, 999999999999);
    }
}

#[cfg(test)]
mod tests {
    use super::ServerActivity;
    use std::time::{Duration, Instant};

    #[test]
    fn mcp_workspace_preserves_nested_lake_discovery() {
        let root = std::env::temp_dir().join(format!("mcp-workspace-r8-{}", std::process::id()));
        let project = root.join("child");
        std::fs::create_dir_all(&project).unwrap();
        std::fs::write(project.join("lakefile.toml"), "name = \"child\"").unwrap();
        for file in [
            "child/Main.lean".to_string(),
            project.join("Main.lean").to_string_lossy().into_owned(),
        ] {
            let mut req = serde_json::json!({"params":{"name":"turbo_fast_check","arguments":{"file":file,"cache_dir":"cache"}}});
            assert_eq!(super::normalize_mcp_workspace(&mut req, None, &root), None);
            assert!(req.pointer("/params/arguments/project_dir").is_none());
            let file = std::path::Path::new(
                req.pointer("/params/arguments/file")
                    .unwrap()
                    .as_str()
                    .unwrap(),
            );
            assert_eq!(crate::lake_build::find_project_root(file), project);
            assert_eq!(
                req.pointer("/params/arguments/cache_dir").unwrap(),
                &serde_json::json!(root.join("cache"))
            );
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn mcp_timeout_leaves_non_object_requests_unchanged() {
        for original in [
            serde_json::json!([]),
            serde_json::json!([{"method": "ping"}]),
            serde_json::Value::Null,
            serde_json::json!(37),
            serde_json::json!("request"),
        ] {
            let mut request = original.clone();
            super::apply_mcp_timeout(&mut request, Some(99));
            assert_eq!(request, original);
        }
        let mut request = serde_json::json!({"timeout_ms": 37});
        super::apply_mcp_timeout(&mut request, None);
        assert_eq!(request["timeout_ms"], 37);
        super::apply_mcp_timeout(&mut request, Some(99));
        assert_eq!(request["timeout_ms"], 99);
    }

    #[test]
    fn shared_request_timeout_is_read_after_materialization() -> anyhow::Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let previous = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let root =
            std::env::temp_dir().join(format!("request-payload-{}", crate::pack::next_tmp_id()));
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &root);
        let payload = crate::zygote::LocalPayload::create(br#"{"timeout_ms":37,"request":{}}"#)?;
        let (bytes, timeout) = super::materialize_request_body(
            br#"{"timeout_ms":99}"#.to_vec(),
            Some(&payload.tag()),
        )?;
        assert_eq!(timeout, Some(37));
        assert_eq!(bytes, br#"{"timeout_ms":37,"request":{}}"#);
        let payload = crate::zygote::LocalPayload::create(br#"{"request":{}}"#)?;
        assert_eq!(
            super::materialize_request_body(
                br#"{"timeout_ms":99}"#.to_vec(),
                Some(&payload.tag())
            )?
            .1,
            Some(99)
        );
        assert_eq!(
            super::materialize_request_body(br#"{"timeout_ms":71}"#.to_vec(), None)?.1,
            Some(71)
        );
        drop(payload);
        match previous {
            Some(value) => std::env::set_var("TURBO_LEAN_STAGING_DIR", value),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn admission_and_expiry_share_one_state_machine() {
        let start = Instant::now();
        let ttl = Duration::from_secs(1);
        let boundary = start + ttl;
        let mut state = ServerActivity {
            last_completed: start,
            active: 0,
        };
        assert!(!state.expired(boundary - Duration::from_nanos(1), Some(ttl)));
        assert!(state.expired(boundary, Some(ttl)));
        // accept runs before the expiry check under the same lock. A connection
        // admitted exactly at the boundary must prevent shutdown, however long it runs.
        assert!(state.admit());
        assert!(!state.expired(boundary, Some(ttl)));
        assert!(!state.expired(boundary + ttl * 10, Some(ttl)));
        assert!(state.admit());
        state.complete(boundary + ttl * 10);
        assert!(!state.expired(boundary + ttl * 20, Some(ttl)));
        let completed = boundary + ttl * 20;
        state.complete(completed);
        assert!(!state.expired(completed + ttl - Duration::from_nanos(1), Some(ttl)));
        assert!(state.expired(completed + ttl, Some(ttl)));
        assert!(!state.expired(completed + ttl, None));
        for _ in 0..64 {
            assert!(state.admit());
        }
        assert!(!state.admit());
        assert_eq!(state.active, 64);
    }

    #[test]
    fn shard_policy_is_complete_and_untrusted_requests_are_empty() -> anyhow::Result<()> {
        let root = std::env::temp_dir().join(format!("shard-policy-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let store = crate::db::TurboStore::open(Some(&root))?;
        let policy = crate::zygote::REQUEST_POLICY_KEYS.into_iter()
            .map(|key| (key.to_string(), "Policy.explicit".to_string())).collect();
        crate::zygote::set_inbound_policy(policy);
        for domain in ["trusted", "untrusted"] {
            let (_, env, _) = super::HttpShardReceiptContext::resolve_base(
                &store, "leanprover/lean4:v4.36.0", "", "import Init\n", None, &[], "", domain)?;
            for key in crate::zygote::REQUEST_POLICY_KEYS.into_iter().skip(1) {
                assert_eq!(env.get(key).map(String::as_str), Some(if domain == "trusted" { "Policy.explicit" } else { "" }));
            }
            assert_eq!(env[crate::splitter::ALLOWED_AXIOMS_ENV], "");
        }
        crate::zygote::clear_inbound_policy();
        drop(store);
        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn request_axiom_policy_ignores_ambient_env_when_inbound_policy_is_set() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");

        crate::zygote::set_inbound_policy(std::collections::BTreeMap::new());
        let (allowed_empty, csv_empty) = super::resolve_request_axiom_policy(None, "trusted");
        assert_eq!(csv_empty, "");
        assert_eq!(allowed_empty.len(), crate::splitter::STANDARD_AXIOMS.len());

        crate::zygote::set_inbound_policy(std::collections::BTreeMap::from([(
            crate::splitter::ALLOWED_AXIOMS_ENV.to_string(),
            "Custom.ax".to_string(),
        )]));
        let (_, csv_inbound) = super::resolve_request_axiom_policy(None, "trusted");
        assert_eq!(csv_inbound, "Custom.ax");
        let (_, csv_untrusted) = super::resolve_request_axiom_policy(None, "untrusted");
        assert_eq!(csv_untrusted, "");

        crate::zygote::clear_inbound_policy();
        match prev {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
    }
}

fn is_loopback_listen_addr(addr: &str) -> bool {
    let trimmed = addr.trim();
    if let Ok(sa) = trimmed.parse::<std::net::SocketAddr>() {
        return sa.ip().is_loopback();
    }
    let host = match trimmed.rsplit_once(':') {
        Some((h, port)) if !port.is_empty() && port.bytes().all(|b| b.is_ascii_digit()) => h,
        _ => trimmed,
    };
    host == "localhost"
        || host == "[::1]"
        || host
            .parse::<std::net::IpAddr>()
            .map(|ip| ip.is_loopback())
            .unwrap_or(false)
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    let mut diff = a.len() ^ b.len();
    let max_len = a.len().max(b.len());
    for i in 0..max_len {
        let ba = a.get(i).copied().unwrap_or(0);
        let bb = b.get(i).copied().unwrap_or(0);
        diff |= (ba ^ bb) as usize;
    }
    diff == 0
}

pub fn is_safe_lean_env_key(key: &str) -> bool {
    matches!(
        key,
        "LEAN_STACK_SIZE_KB"
            | "TURBO_LEAN_ZYGOTE_MAX_CHECKPOINTS"
            | "TURBO_LEAN_CALLER_CWD"
            | "TURBO_LEAN_PROJECT_DIR"
            | "LEAN_NATIVE_TELEMETRY"
            | "LEAN_NATIVE_TELEMETRY_DIR"
            | "SANDBOXED_TELEMETRY_BATCH_ONLY"
            | "HOME"
            | "TMPDIR"
            | "LANG"
            | "LC_ALL"
            | "TERM"
            | "NO_COLOR"
            | "RAYON_NUM_THREADS"
    )
}

pub fn validate_precomputed_bin_key(key: &str) -> Result<()> {
    if key.is_empty() || key.len() > 128 {
        anyhow::bail!("Invalid precomputed_bin_key length");
    }
    if key.starts_with('.') || key.contains("..") {
        anyhow::bail!("Invalid precomputed_bin_key traversal segment");
    }
    if !key
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    {
        anyhow::bail!("Invalid characters in precomputed_bin_key");
    }
    Ok(())
}

/// Lightweight HTTP Server (`turbo-lean serve`) for remote CAS sync & GPU/CPU offload (e.g., on DGX Spark).
pub fn serve_cas_http(
    store_root: Option<&Path>,
    listen_addr: &str,
    gpu_enable: bool,
) -> Result<()> {
    serve_cas_http_with_auth(store_root, listen_addr, gpu_enable, None, false)
}

pub(crate) fn resolve_server_auth_token(
    api_token: Option<&str>,
    is_daemon: bool,
    env_api_token: Option<&str>,
    env_daemon_token: Option<&str>,
) -> Option<String> {
    api_token
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| {
            if is_daemon {
                env_daemon_token
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
            } else {
                None
            }
        })
        .or_else(|| {
            env_api_token
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        })
        .or_else(|| {
            env_daemon_token
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        })
}

pub fn serve_cas_http_with_auth(
    store_root: Option<&Path>,
    listen_addr: &str,
    gpu_enable: bool,
    api_token: Option<&str>,
    allow_unauthenticated_local: bool,
) -> Result<()> {
    let is_loopback_bind = is_loopback_listen_addr(listen_addr);
    let is_daemon = std::env::var("TURBO_LEAN_DAEMON").is_ok();
    for key in ["LEAN_PATH", "TURBO_LEAN_PROJECT_DIR", "TURBO_LEAN_CALLER_CWD"] {
        std::env::remove_var(key);
    }
    if is_daemon {
        for key in crate::zygote::REQUEST_POLICY_KEYS
            .into_iter()
            .chain(crate::zygote::MCP_RUNTIME_POLICY_KEYS)
        {
            std::env::remove_var(key);
            std::env::remove_var(format!("{key}_FROM_CONFIG"));
        }
    }
    let env_api_tok = std::env::var("TURBO_LEAN_API_TOKEN").ok();
    let env_daemon_tok = std::env::var("TURBO_LEAN_DAEMON_TOKEN").ok();
    let resolved_token = resolve_server_auth_token(
        api_token,
        is_daemon,
        env_api_tok.as_deref(),
        env_daemon_tok.as_deref(),
    );
    let env_allow_unauth_local = std::env::var("TURBO_LEAN_ALLOW_UNAUTHENTICATED_LOCAL")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let effective_allow_unauth_local =
        (allow_unauthenticated_local || env_allow_unauth_local) && is_loopback_bind;
    if resolved_token.is_none() && !effective_allow_unauth_local && !is_loopback_bind {
        anyhow::bail!(
            "Refusing to bind unauthenticated turbo-lean server to non-loopback address `{}`: configure --api-token / TURBO_LEAN_API_TOKEN",
            listen_addr
        );
    }
    #[cfg(target_os = "linux")]
    if std::env::var("TURBO_LEAN_DAEMON").is_ok() {
        unsafe {
            let _ = libc::syscall(libc::SYS_close_range, 3usize, !0u32 as usize, 0usize);
        }
    }
    // One daemon per discovery record: a second one exits before touching the leader's socket
    // or records, and the spawning client adopts the leader. A lock that cannot be established
    // is an error: a daemon never serves (or unlinks a socket) unlocked (H-C3c-01).
    let mut leadership = match crate::zygote::claim_daemon_leadership(is_daemon)
        .context("Refusing to serve: daemon leadership cannot be established")?
    {
        crate::zygote::LeaderClaim::Acquired(guard) => Some(guard),
        crate::zygote::LeaderClaim::Contended => {
            eprintln!("turbo-lean: another daemon already serves this store; exiting");
            return Ok(());
        }
        crate::zygote::LeaderClaim::NotApplicable => None,
    };
    // Identity before any socket is touched: a binary other than the one the spawner selected
    // must not unlink or publish anything.
    let mut publication = is_daemon
        .then(|| crate::zygote::DaemonPublication::from_env(listen_addr, store_root))
        .transpose()?;
    let startup_lifecycle = crate::zygote::lifecycle_lock(false)?;
    crate::zygote::ensure_staging_namespace_dir(true)?;
    let listener = TcpListener::bind(listen_addr)
        .with_context(|| format!("Failed to bind turbo-lean server on {}", listen_addr))?;
    let socket_path = is_daemon.then(|| std::env::var_os("TURBO_LEAN_DAEMON_SOCKET")).flatten().map(std::path::PathBuf::from);
    if let Some(sr) = store_root { crate::shm_cache::register_store_root(sr); }
    let unix_listener = socket_path.as_ref().map(|path| -> Result<_> {
        use std::os::unix::fs::PermissionsExt;
        let _ = crate::zygote::unlink_daemon_socket_nofollow(store_root, path);
        let (bind_path, _directory) = crate::zygote::unix_socket_path(path)?;
        let listener = std::os::unix::net::UnixListener::bind(bind_path)?;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
        listener.set_nonblocking(true)?;
        Ok(listener)
    }).transpose()?;
    // The leader is the only publisher of its records, once it listens (H-C3c-03).
    if let Some(publication) = &publication {
        if let Err(error) = publication.publish() {
            if let Some(path) = &socket_path {
                let _ = crate::zygote::unlink_daemon_socket_nofollow(store_root, path);
            }
            return Err(error);
        }
    }
    let health_identity = publication.as_ref().map(|p| serde_json::json!(p.identity));
    let store = TurboStore::open(store_root)?;

    // Automatic daemons warm workers on demand. A detached prewarm could still spawn
    // children and recreate staging while the idle watchdog was shutting them down.
    #[cfg(not(test))]
    if !is_daemon {
        let store_root_owned = store_root.map(|p| p.to_path_buf());
        let prewarm = std::thread::spawn(move || {
            if let Ok(bg_store) = TurboStore::open(store_root_owned.as_deref()) {
                let lp = std::env::current_dir()
                    .ok()
                    .map(|r| r.join("lean"))
                    .filter(|p| {
                        p.join(".lake/build/lib/lean/TurboLean/Reflection.olean")
                            .exists()
                    })
                    .or_else(|| {
                        Path::new(env!("CARGO_MANIFEST_DIR"))
                            .parent()
                            .and_then(|p| p.parent())
                            .map(|r| r.join("lean"))
                            .filter(|p| {
                                p.join(".lake/build/lib/lean/TurboLean/Reflection.olean")
                                    .exists()
                            })
                    })
                    .map(|p| crate::lake_build::resolve_remote_lean_path(&p, None))
                    .unwrap_or_default();
                let (env_vars, lean_bin) = match resolve_server_lean_env_and_bin(
                    &bg_store,
                    "leanprover/lean4:v4.36.0",
                    &lp,
                ) {
                    Ok(resolved) => resolved,
                    Err(error) => {
                        eprintln!("Verifier prewarm failed: {error:#}");
                        return;
                    }
                };
                let _ = crate::zygote::ensure_zygote_binary(&bg_store, &lean_bin, &env_vars);
                if !lp.is_empty() {
                    // Ensure at least two idle workers in the server's Zygote pool have
                    // `TurboLean.FastCheck` and `TurboLean.Reflection` warm in their in-memory `envCache`.
                    std::thread::scope(|s| {
                        let root_ref = store_root_owned.as_deref();
                        let lp_ref = &lp;
                        let env_ref = &env_vars;
                        let bin_ref = &lean_bin;
                        let h1 = s.spawn(move || {
                            if let Ok(st1) = TurboStore::open(root_ref) {
                                let _ = crate::zygote::eval_with_zygote_pool(
                                    &st1,
                                    "leanprover/lean4:v4.36.0",
                                    lp_ref,
                                    env_ref,
                                    bin_ref,
                                    "import TurboLean.FastCheck\nnamespace TurboLean.FastCheck\ntheorem _turbo_prewarm_fc_w1 (a : Word256) : (Word256.addWithCarry a Word256.zero).2 = false := addWithCarry_zero_right a\nend TurboLean.FastCheck",
                                    true,
                                );
                            }
                        });
                        let h2 = s.spawn(move || {
                            if let Ok(st2) = TurboStore::open(root_ref) {
                                let _ = crate::zygote::eval_with_zygote_pool(
                                    &st2,
                                    "leanprover/lean4:v4.36.0",
                                    lp_ref,
                                    env_ref,
                                    bin_ref,
                                    "import TurboLean.FastCheck\nnamespace TurboLean.FastCheck\ntheorem _turbo_prewarm_fc_w2 (a b : Word256) : (Word256.addWithCarry a b).1.w0 = (Word256.addWithCarry b a).1.w0 := addWithCarry_comm_low a b\nend TurboLean.FastCheck",
                                    true,
                                );
                            }
                        });
                        let _ = h1.join();
                        let _ = h2.join();
                    });
                }
                let _ =
                    crate::pack::prewarm_shared_fastcheck_harness(&bg_store, &lean_bin, &env_vars);
            }
        });
        let _ = prewarm.join();
    }
    println!(
        "{{\"status\":\"listening\",\"addr\":\"{}\",\"arch\":\"{}\",\"gpu_enabled\":{}}}",
        listen_addr,
        std::env::consts::ARCH,
        gpu_enable
    );

    let store_root_buf = Some(store.root.clone());
    drop(store);
    let expected_token = resolved_token;
    // Count requests and update a monotonic idle clock under one lock: a long request
    // receives a full idle period after completion, and expiry cannot race request entry.
    let activity = std::sync::Arc::new(std::sync::Mutex::new(ServerActivity {
        last_completed: std::time::Instant::now(),
        active: 0,
    }));

    let idle_timeout = is_daemon
        .then(|| {
            std::env::var("TURBO_LEAN_DAEMON_IDLE_SECS")
                .ok()
                .and_then(|v| v.trim().parse::<u64>().ok())
                .unwrap_or(900)
        })
        .filter(|secs| *secs > 0)
        .map(std::time::Duration::from_secs);
    drop(startup_lifecycle);
    listener.set_nonblocking(true)?;
    let mut listener = Some(listener);
    let mut unix_listener = unix_listener;
    // Set by an authenticated `/shutdown` naming this generation: admit nothing more and shut
    // down as on idle expiry once in-flight requests finish.
    let retire = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    loop {
        // Admission and expiry have one owner and one lock. No accepted connection can
        // be waiting for this lock when we decide to close the listening socket.
        let mut state = activity.lock().unwrap();
        let retiring = retire.load(std::sync::atomic::Ordering::Acquire);
        let accepted = unix_listener.as_ref().map(|l| l.accept().map(|(s, _)| LocalOrTcpStream::Unix(s)))
            .filter(|r| !matches!(r, Err(e) if e.kind() == std::io::ErrorKind::WouldBlock))
            .unwrap_or_else(|| {
                listener
                    .as_ref()
                    .unwrap()
                    .accept()
                    .map(|(s, _)| LocalOrTcpStream::Tcp(s))
            });
        let mut stream = match accepted {
            Ok(stream) => stream,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if state.expired(std::time::Instant::now(), idle_timeout) || (retiring && state.active == 0) {
                    // Closing refuses any connections queued after accept returned WouldBlock.
                    // Withdraw every discovery file before committing to shutdown.
                    drop(listener.take());
                    drop(unix_listener.take());
                    if let Some(path) = &socket_path {
                        let _ = crate::zygote::unlink_daemon_socket_nofollow(store_root_buf.as_deref(), path);
                    }
                    // Only records still naming this generation: an overlapping successor's
                    // publication survives this shutdown (H-C3c-04).
                    if let Some(publication) = &publication {
                        let extra: Vec<_> = store_root_buf.iter().map(|root| root.join("zygote_daemon.json")).collect();
                        publication.withdraw(&extra);
                    }
                    // Withdrawn and no longer serving: a successor may lead (and publish its own
                    // records, which this shutdown must not unlink) from here on. Released before
                    // the exclusive lifecycle lock, which a client waiting on leadership shares.
                    drop(leadership.take());
                    let lifecycle = crate::zygote::lifecycle_exclusive_lock()?;
                    drop(state);
                    crate::zygote::shutdown_local_daemon(&lifecycle);
                    break;
                }
                drop(state);
                if let Some(publication) = publication.as_mut() {
                    publication.refresh();
                }
                std::thread::sleep(std::time::Duration::from_millis(2));
                continue;
            }
            Err(e) => return Err(e.into()),
        };
        let local_transport = matches!(stream, LocalOrTcpStream::Unix(_));
        match &stream {
            LocalOrTcpStream::Tcp(s) => {
                let _ = s.set_nonblocking(false);
                let _ = s.set_nodelay(true);
                let _ = s.set_read_timeout(Some(std::time::Duration::from_secs(2)));
                let _ = s.set_write_timeout(Some(std::time::Duration::from_secs(30)));
            }
            LocalOrTcpStream::Unix(s) => {
                let _ = s.set_nonblocking(false);
                let _ = s.set_read_timeout(Some(std::time::Duration::from_secs(2)));
                let _ = s.set_write_timeout(Some(std::time::Duration::from_secs(30)));
            }
        }
        if retiring || !state.admit() {
            drop(state);
            let _ = write_http_response(
                &mut stream,
                503,
                "application/json",
                b"{\"ok\":false,\"error\":\"server_busy\"}",
            );
            continue;
        }
        drop(state);
        let activity_guard = activity.clone();
        let store_root_clone = store_root_buf.clone();
        let expected_token_clone = expected_token.clone();
        let health_identity_clone = health_identity.clone();
        let retire_clone = retire.clone();

        std::thread::spawn(move || {
            // New request, new Lake-input memo window: a daemon must never answer from the input
            // bytes a previous request read. Opened here on the handler thread rather than on the
            // accept loop, so the window belongs to the request that does the reading and a
            // rejected 503 opens none. Concurrent handlers are safe because every memo entry
            // records its window; see `module_builder::reset_lake_inputs_tag_memo`.
            crate::module_builder::reset_lake_inputs_tag_memo();
            struct ConnDropGuard(std::sync::Arc<std::sync::Mutex<ServerActivity>>, Option<std::os::unix::net::UnixStream>);
            impl Drop for ConnDropGuard {
                fn drop(&mut self) {
                    crate::zygote::clear_inbound_policy();
                    LOCAL_REPLY.with(|slot| {
                        let payload = slot.borrow_mut().take().flatten();
                        if payload.is_some() {
                            if let Some(stream) = &mut self.1 {
                                let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(30)));
                                let _ = stream.read_exact(&mut [0u8; 1]);
                            }
                        }
                    });
                    let mut state = self.0.lock().unwrap();
                    state.complete(std::time::Instant::now());
                }
            }
            crate::zygote::clear_inbound_policy();
            let reply_stream = match &stream { LocalOrTcpStream::Unix(s) => s.try_clone().ok(), _ => None };
            LOCAL_REPLY.with(|slot| *slot.borrow_mut() = local_transport.then_some(None));
            let _conn_guard = ConnDropGuard(activity_guard, reply_stream);
            let request_started = std::time::Instant::now();
            let Ok(_lifecycle) = crate::zygote::lifecycle_lock(false) else {
                return;
            };

            let mut body: Vec<u8>;
            let head = {
                let mut reader = BufReader::new(&mut stream);
                let head = match read_request_head(&mut reader) {
                    Ok(head) => head,
                    Err(error) => {
                        drain_request_remainder(&mut reader);
                        write_head_rejection(&mut stream, &error);
                        return;
                    }
                };
                if head.content_len > 64 * 1024 * 1024 {
                    let _ = write_http_response(
                        &mut stream,
                        413,
                        "application/json",
                        b"{\"ok\":false,\"error\":\"payload_too_large\"}",
                    );
                    return;
                }
                body = vec![0u8; head.content_len];
                if head.content_len > 0 && reader.read_exact(&mut body).is_err() {
                    let _ = write_json_response(
                        &mut stream,
                        400,
                        &serde_json::json!({"ok": false, "error": "bad_request", "detail": "truncated request body"}),
                    );
                    return;
                }
                head
            };
            let (method, path) = (head.method.as_str(), head.path.as_str());

            let caller_token = head.token.as_deref().or(head.bearer.as_deref());
            let token_verified = match expected_token_clone.as_deref() {
                Some(exp_tok) => caller_token
                    .map(|ct| constant_time_eq(ct.as_bytes(), exp_tok.as_bytes()))
                    .unwrap_or(false),
                None => false,
            };
            let is_protected_route = method == "POST" || path == "/export-local";
            if is_protected_route {
                if expected_token_clone.is_some() {
                    if !token_verified {
                        let _ = write_http_response(
                            &mut stream,
                            401,
                            "application/json",
                            b"{\"ok\":false,\"error\":\"unauthorized: missing or invalid token\"}",
                        );
                        return;
                    }
                } else if !effective_allow_unauth_local {
                    let _ = write_http_response(
                        &mut stream,
                        403,
                        "application/json",
                        b"{\"ok\":false,\"error\":\"forbidden: server has no API token configured\"}",
                    );
                    return;
                }
            }
            let caller_authorized_trusted = token_verified || (is_daemon && is_loopback_bind);
            if head.shared_payload.is_some() && (!local_transport || !token_verified) {
                let _ = write_http_response(
                    &mut stream,
                    403,
                    "application/json",
                    b"{\"error\":\"local payload requires authenticated Unix transport\"}",
                );
                return;
            }
            let request_timeout_ms;
            match materialize_request_body(body, head.shared_payload.as_deref()) {
                Ok((bytes, timeout)) => {
                    body = bytes;
                    request_timeout_ms = timeout;
                }
                Err(error) => {
                    let _ = write_json_response(
                        &mut stream,
                        400,
                        &serde_json::json!({"error": error.to_string()}),
                    );
                    return;
                }
            }
            if let Some(mut policy) = serde_json::from_slice::<serde_json::Value>(&body)
                .ok()
                .and_then(|v| {
                    v.get("policy_tags")
                        .cloned()
                        .and_then(|p| {
                            let is_null = p.is_null();
                            serde_json::from_value::<std::collections::BTreeMap<String, String>>(p)
                                .map_err(|_| {
                                    // PRESENT but not a string-to-string map: the empty
                                    // (untrusted) posture applies below, named once per
                                    // process. An explicit `null` stays silent — the
                                    // tolerated nothing-to-send spelling.
                                    if !is_null {
                                        crate::zygote::warn_malformed_policy_tags_once(
                                            "the raw-body peek",
                                        );
                                    }
                                })
                                .ok()
                        })
                        .or_else(|| {
                            (!caller_authorized_trusted || path == "/mcp")
                                .then(std::collections::BTreeMap::new)
                        })
                })
            {
                policy.retain(|key, _| {
                    crate::zygote::REQUEST_POLICY_KEYS.contains(&key.as_str())
                        || crate::zygote::MCP_RUNTIME_POLICY_KEYS.contains(&key.as_str())
                });
                if !caller_authorized_trusted {
                    policy.clear();
                }
                crate::zygote::set_inbound_policy(policy);
            } else if !caller_authorized_trusted || path == "/mcp" {
                crate::zygote::set_inbound_policy(std::collections::BTreeMap::new());
            }

            match (method, path) {
                ("POST", "/mcp") if local_transport && token_verified => {
                    // The whole body comes through the ONE shared struct the client
                    // serializes (`McpForwardBody`, the carry flattened inside it), so
                    // none of the wire names can drift between the two sides. Its
                    // `policy_tags` and `timeout_ms` are consumed by the raw-body peeks
                    // above this match, which serve every POST path; the handler reads
                    // the rest.
                    let handled = serde_json::from_slice::<crate::zygote::McpForwardBody>(&body).map_err(anyhow::Error::from).and_then(|mut req| {
                        anyhow::ensure!(req.carry.caller_cwd.is_absolute(), "MCP caller_cwd must be absolute");
                        crate::module_builder::path_to_utf8_lean_path_entry(&req.carry.caller_cwd)?;
                        let scoped_lp = req.carry.lean_path.as_deref()
                            .map(|lp| crate::module_builder::anchor_lean_path_str(lp, Some(&req.carry.caller_cwd)))
                            .transpose()?;
                        let _lp_guard = crate::module_builder::ScopedCallerEnvGuard::new(crate::module_builder::ScopedCallerEnv {
                            lean_path: scoped_lp,
                            // Carried as sent: the serve-side consumers re-split the library
                            // path through the same keep rule the client filtered with, so a
                            // raw request from another client degrades to its valid subset.
                            ld_library_path: req.carry.ld_library_path.take(),
                            lean_stack_size_kb: req.carry.lean_stack_size_kb.take(),
                            caller_cwd: Some(req.carry.caller_cwd.clone()),
                        });
                        let explicit_project_dir = normalize_mcp_workspace(&mut req.request, req.project_dir.as_deref(), &req.carry.caller_cwd);
                        apply_mcp_timeout(&mut req.request, request_timeout_ms);
                        Ok(crate::mcp::handle_mcp_jsonrpc_request(
                            &req.request,
                            explicit_project_dir.as_deref().or(Some(&req.carry.caller_cwd)),
                            Some(&req.cache_dir),
                        ))
                    });
                    match handled {
                        Ok(reply) => { let _ = write_json_response(&mut stream, 200, &reply); }
                        Err(error) => { let _ = write_json_response(&mut stream, 400, &serde_json::json!({"error": format!("{error:#}")})); }
                    }
                }
                ("GET", "/health") | ("GET", "/status") => {
                    if let Ok(st_store) = TurboStore::open(store_root_clone.as_deref()) {
                        if let Ok(st) = st_store.storage_status() {
                            let _ = write_json_response(
                                &mut stream,
                                200,
                                &serde_json::json!({
                                    "ok": true,
                                    "schema_version": crate::shm_cache::SHM_CACHE_SCHEMA_VERSION,
                                    "arch": std::env::consts::ARCH,
                                    "gpu_enabled": gpu_enable,
                                    "storage": st,
                                    // Generation proof, for the token holder only (H-C3c-03).
                                    "daemon": health_identity_clone.as_ref().filter(|_| token_verified),
                                }),
                            );
                        }
                    }
                }
                // Authenticated replacement (another binary or epoch takes this record over): only
                // a holder of this daemon's token, on its private socket, naming its own
                // generation, retires it; the reply proves who stopped (H-C3c-02/03).
                ("POST", "/shutdown") if local_transport && token_verified => {
                    let named = serde_json::from_slice::<serde_json::Value>(&body)
                        .ok()
                        .and_then(|v| v.get("generation")?.as_str().map(str::to_owned));
                    match health_identity_clone.as_ref().filter(|id| {
                        named.is_some() && id.get("generation").and_then(|g| g.as_str()) == named.as_deref()
                    }) {
                        Some(identity) => {
                            retire_clone.store(true, std::sync::atomic::Ordering::Release);
                            let _ = write_json_response(&mut stream, 200, &serde_json::json!({"ok": true, "daemon": identity}));
                        }
                        None => {
                            let _ = write_json_response(&mut stream, 409, &serde_json::json!({"ok": false, "error": "not_this_generation"}));
                        }
                    }
                }
                ("GET", "/manifest") => {
                    if let Ok(reader) = TurboStore::open(store_root_clone.as_deref()) {
                        if let Ok(manifest) = get_store_manifest(&reader, true) {
                            let _ = write_json_response(&mut stream, 200, &manifest);
                        }
                    }
                }
                ("GET", "/export-local") | ("GET", "/export") => {
                    if let Ok(reader) = TurboStore::open(store_root_clone.as_deref()) {
                        if let Ok((_, _, _, bytes)) = export_pack_filtered_with_mode(
                                &reader,
                                true,
                                &HashSet::new(),
                                &HashSet::new(),
                                path == "/export-local",
                            ) {
                            let _ = write_pack_response(&mut stream, 200, &bytes);
                        }
                    }
                }
                ("POST", "/export-delta") | ("POST", "/pull-delta") => {
                    let req: ExportDeltaRequest = serde_json::from_slice(&body).unwrap_or_default();
                    let ex_actions: HashSet<String> = req.exclude_actions.into_iter().collect();
                    let ex_blobs: HashSet<String> = req.exclude_blobs.into_iter().collect();
                    if let Ok(st_store) = TurboStore::open(store_root_clone.as_deref()) {
                        if let Ok((actions, blobs, _, bytes)) =
                            export_pack_filtered_bytes(&st_store, true, &ex_actions, &ex_blobs)
                        {
                            let payload = if path == "/pull-delta" && actions == 0 && blobs == 0 { &[][..] } else { &bytes };
                            let _ = write_pack_response(&mut stream, 200, payload);
                        }
                    }
                }
                ("POST", "/import") | ("POST", "/import-delta") => {
                    if let Ok(mut store) = TurboStore::open(store_root_clone.as_deref()) {
                        let v3_res: Option<Result<(usize, usize)>> = try_parse_v3_header(&body)
                            .filter(|_| shared_cas_blobs_dir().exists())
                            .and_then(|manifest| {
                                match resolve_pack_import_trust_domain(&manifest, None, None, false)
                                {
                                    Ok(td) => match try_import_from_shared_cas_with_domain(
                                        &mut store,
                                        &manifest,
                                        td,
                                    ) {
                                        Ok(Some(v)) => Some(Ok(v)),
                                        Ok(None) => None,
                                        Err(e) => Some(Err(e)),
                                    },
                                    Err(e) => Some(Err(e)),
                                }
                            });
                        let import_res = match v3_res {
                            Some(r) => r,
                            None => {
                                import_pack_bytes_with_policy(&mut store, &body, None, None, false)
                            }
                        };
                        match import_res {
                            Ok((acts, blobs)) => {
                                let _ = write_json_response(
                                    &mut stream,
                                    200,
                                    &serde_json::json!({
                                        "status": "ok",
                                        "ok": true,
                                        "imported_actions": acts,
                                        "imported_blobs": blobs
                                    }),
                                );
                                drop(stream);
                            }
                            Err(e) => {
                                let _ = write_json_response(
                                    &mut stream,
                                    400,
                                    &serde_json::json!({
                                        "status": "error",
                                        "ok": false,
                                        "error": e.to_string()
                                    }),
                                );
                            }
                        }
                    }
                }
                ("POST", "/fast-check") => {
                    let req: FastCheckHttpRequest = match serde_json::from_slice(&body) {
                        Ok(r) => r,
                        Err(e) => {
                            let _ = write_json_response(
                                &mut stream,
                                400,
                                &serde_json::json!({"status": "error", "ok": false, "error": format!("invalid json: {}", e)}),
                            );
                            return;
                        }
                    };
                    if !req.local_path.is_empty() {
                        let _ = write_json_response(
                            &mut stream,
                            400,
                            &serde_json::json!({"status": "error", "ok": false, "error": "local_path is forbidden on HTTP /fast-check"}),
                        );
                        return;
                    }
                    if !req.precomputed_bin_key.is_empty() {
                        if let Err(e) = validate_precomputed_bin_key(&req.precomputed_bin_key) {
                            let _ = write_json_response(
                                &mut stream,
                                400,
                                &serde_json::json!({"status": "error", "ok": false, "error": e.to_string()}),
                            );
                            return;
                        }
                    }
                    let fname = req.filename.as_str();
                    if fname.contains('/')
                        || fname.contains('\\')
                        || fname.contains("..")
                        || fname.contains('\0')
                    {
                        let _ = write_json_response(
                            &mut stream,
                            400,
                            &serde_json::json!({"status": "error", "ok": false, "error": "invalid filename in /fast-check"}),
                        );
                        return;
                    }
                    let Some(req_store) =
                        open_request_store(&mut stream, store_root_clone.as_deref())
                    else {
                        return;
                    };
                    match execute_fastcheck_payload_deferred(&req_store, &req) {
                        Ok((val, deferred_pop)) => {
                            let _ = write_json_response(&mut stream, 200, &val);
                            drop(stream);
                            if let Some((staging, cgen_src, pop_root, bin_key)) = deferred_pop {
                                let _ = try_populate_cached_bin_from_shared(
                                    &staging,
                                    &cgen_src,
                                    &pop_root,
                                    &bin_key,
                                );
                            }
                        }
                        Err(e) => {
                            let msg = e.to_string();
                            let status = if msg.contains("precomputed_bin_key")
                                || msg.contains("local_path")
                                || msg.contains("Invalid filename")
                            {
                                400
                            } else {
                                500
                            };
                            let _ = write_json_response(
                                &mut stream,
                                status,
                                &serde_json::json!({"status": "error", "ok": false, "error": msg}),
                            );
                        }
                    }
                }
                ("POST", "/check-shard") => {
                    let mut req: CheckShardHttpRequest =
                        serde_json::from_slice(&body).unwrap_or_default();
                    let req_cwd = serde_json::from_slice::<serde_json::Value>(&body).ok()
                        .and_then(|v| v.get("cwd").and_then(|c| c.as_str()).filter(|s| !s.is_empty()).map(std::path::PathBuf::from));
                    let Ok(anchored) = crate::module_builder::anchor_lean_path_str(&req.lean_path, req_cwd.as_deref())
                        .map_err(|e| write_json_response(&mut stream, 400, &serde_json::json!({"status": "error", "error": format!("{e:#}")})))
                    else { return; };
                    req.lean_path = anchored;
                    let Some(mut req_store) =
                        open_request_store(&mut stream, store_root_clone.as_deref())
                    else {
                        return;
                    };
                    let shard_domain = if caller_authorized_trusted {
                        "trusted"
                    } else {
                        "untrusted"
                    };
                    match execute_check_shard_payload_deferred_with_domain(
                        &mut req_store,
                        &req,
                        shard_domain,
                        request_timeout_ms,
                    ) {
                        Ok((val, deferred_pub, deferred_hit)) => {
                            if let Some((tc, items)) = deferred_pub {
                                log_deferred_store_error(
                                    "Receipt publish for /check-shard",
                                    req_store.batch_publish_theorem_shards(
                                        &tc,
                                        shard_domain,
                                        &items,
                                    ),
                                );
                            }
                            let _ = write_json_response(&mut stream, 200, &val);
                            drop(stream);
                            if let Some(hit_key) = deferred_hit {
                                log_deferred_store_error(
                                    "Hit-count update for /check-shard",
                                    req_store.batch_increment_action_hits(&[hit_key]),
                                );
                            }
                        }
                        Err(e) => {
                            let mut body =
                                serde_json::json!({"status": "error", "error": e.to_string()});
                            if e.is::<crate::zygote::ZygoteImportUnavailable>() {
                                body["code"] = crate::zygote::IMPORT_UNAVAILABLE_CODE.into();
                            }
                            let _ = write_json_response(&mut stream, 500, &body);
                        }
                    }
                }
                ("POST", "/check-shards-batch") => {
                    let mut req: CheckShardsBatchRequest =
                        serde_json::from_slice(&body).unwrap_or_default();
                    let req_cwd = serde_json::from_slice::<serde_json::Value>(&body).ok()
                        .and_then(|v| v.get("cwd").and_then(|c| c.as_str()).filter(|s| !s.is_empty()).map(std::path::PathBuf::from));
                    let Ok(anchored) = crate::module_builder::anchor_lean_path_str(&req.lean_path, req_cwd.as_deref()).map_err(|e| {
                        write_json_response(&mut stream, 400, &CheckShardsBatchResponse {
                            ok: false, verified_count: 0, cache_hits: 0, elapsed_ms: 0.0, exit_code: -1,
                            stdout: String::new(), stderr: String::new(), error: Some(format!("{e:#}")),
                            verified_decl_types: std::collections::BTreeMap::new(),
                        })
                    }) else { return; };
                    req.lean_path = anchored;
                    if !caller_authorized_trusted {
                        req.trust_domain = "untrusted".to_string();
                    }
                    let Some(mut req_store) =
                        open_request_store(&mut stream, store_root_clone.as_deref())
                    else {
                        return;
                    };
                    match execute_check_shards_batch_payload_deferred(
                        &mut req_store,
                        &req,
                        request_timeout_ms,
                    ) {
                        Ok((resp, deferred_pub, deferred_hits)) => {
                            if let Some((tc, td, items)) = deferred_pub {
                                log_deferred_store_error(
                                    "Receipt publish for /check-shards-batch",
                                    req_store.batch_publish_theorem_shards(&tc, &td, &items),
                                );
                            }
                            let _ = write_json_response(&mut stream, 200, &resp);
                            drop(stream);
                            if !deferred_hits.is_empty() {
                                log_deferred_store_error(
                                    "Hit-count update for /check-shards-batch",
                                    req_store.batch_increment_action_hits(&deferred_hits),
                                );
                            }
                        }
                        Err(e) => {
                            let _ = write_json_response(
                                &mut stream,
                                500,
                                &CheckShardsBatchResponse {
                                    ok: false,
                                    verified_count: 0,
                                    cache_hits: 0,
                                    elapsed_ms: 0.0,
                                    exit_code: -1,
                                    stdout: String::new(),
                                    stderr: String::new(),
                                    error: Some(e.to_string()),
                                    verified_decl_types: std::collections::BTreeMap::new(),
                                },
                            );
                        }
                    }
                }
                ("POST", "/eval") => {
                    #[derive(serde::Deserialize, Default)]
                    struct EvalHttpRequest {
                        #[serde(default)]
                        toolchain: String,
                        #[serde(default)]
                        lean_path: String,
                        #[serde(default)]
                        source: String,
                        #[serde(default)]
                        execution_identity: Option<String>,
                        #[serde(default)]
                        code: String,
                        #[serde(default)]
                        file_name: Option<String>,
                        #[serde(default)]
                        cwd: Option<String>,
                        #[serde(default)]
                        env_vars: Option<std::collections::HashMap<String, String>>,
                        #[serde(default)]
                        allowed_axioms: Option<Vec<String>>,
                        #[serde(default)]
                        policy_tags: std::collections::BTreeMap<String, String>,
                        #[serde(default)]
                        timeout_ms: Option<u64>,
                        #[serde(default)]
                        verify_determinism: bool,
                        #[serde(default)]
                        lean_args: Vec<String>,
                    }
                    let req: EvalHttpRequest = serde_json::from_slice(&body).unwrap_or_default();
                    if let Err(error) = crate::module_builder::validate_lean_args(&req.lean_args) {
                        let _ = write_json_response(
                            &mut stream,
                            400,
                            &crate::zygote::ZygoteEvalReply {
                                errors: vec![format!("{error:#}")],
                                ..Default::default()
                            },
                        );
                        return;
                    }
                    let filtered_eval_args =
                        match crate::module_builder::validate_effective_lean_args(&req.lean_args) {
                            Ok(args) => args,
                            Err(error) => {
                                let _ = write_json_response(
                                    &mut stream,
                                    400,
                                    &serde_json::json!({
                                        "ok": false,
                                        "status": "error",
                                        "error": error.to_string()
                                    }),
                                );
                                return;
                            }
                        };
                    let Some(req_store) =
                        open_request_store(&mut stream, store_root_clone.as_deref())
                    else {
                        return;
                    };
                    let src = if !req.source.is_empty() {
                        req.source.as_str()
                    } else {
                        req.code.as_str()
                    };
                    let tc = if req.toolchain.is_empty() || req.toolchain == "unknown" {
                        "leanprover/lean4:v4.36.0"
                    } else {
                        req.toolchain.as_str()
                    };
                    if !is_toolchain_installed(tc) {
                        let msg = format!("error: toolchain '{}' is not installed\n", tc);
                        let _ = write_json_response(
                            &mut stream,
                            200,
                            &serde_json::json!({
                                "ok": false,
                                "kernel_gate_active": false,
                                "import_ok": false,
                                "env_cache_hit": false,
                                "prefix_cache_hit": false,
                                "import_us": 0,
                                "prefix_us": 0,
                                "elab_us": 0,
                                "heartbeats": 0,
                                "stdout": "",
                                "messages": [msg],
                                "errors": [msg],
                                "timed_out": false,
                                "crashed": false,
                                "deterministic": true
                            }),
                        );
                        return;
                    }
                    let raw_eval_cwd = req.cwd.as_deref().filter(|s| !s.is_empty()).or_else(|| {
                        req.env_vars.as_ref().and_then(|m| m.get("TURBO_LEAN_CALLER_CWD").map(String::as_str)).filter(|s| !s.is_empty())
                    });
                    let Ok((eval_cwd_path, anchored_req_lp)) = (|| -> Result<(Option<std::path::PathBuf>, String)> {
                        let cwd_pb = match raw_eval_cwd {
                            Some(c) => {
                                let pb = std::path::PathBuf::from(c);
                                anyhow::ensure!(pb.is_absolute(), "eval cwd must be an absolute path");
                                crate::module_builder::path_to_utf8_lean_path_entry(&pb)?;
                                Some(pb)
                            }
                            None => None,
                        };
                        let lp = crate::module_builder::anchor_lean_path_str(&req.lean_path, cwd_pb.as_deref())?;
                        Ok((cwd_pb, lp))
                    })().map_err(|error| {
                        write_json_response(&mut stream, 400, &serde_json::json!({"ok": false, "status": "error", "error": format!("{error:#}")}))
                    }) else { return; };
                    let (mut env_vars, lean_bin) = match resolve_server_lean_env_and_bin(
                        &req_store,
                        tc,
                        &anchored_req_lp,
                    ) {
                        Ok(resolved) => resolved,
                        Err(error) => {
                            let _ = write_json_response(
                                &mut stream,
                                400,
                                &serde_json::json!({"ok": false, "error": format!("{error:#}")}),
                            );
                            return;
                        }
                    };
                    if let Some(caller_env) = req.env_vars {
                        for (k, v) in caller_env {
                            if !is_safe_lean_env_key(&k) {
                                let _ = write_json_response(
                                    &mut stream,
                                    400,
                                    &serde_json::json!({
                                        "ok": false,
                                        "status": "error",
                                        "error": format!("disallowed environment variable in /eval: {}", k)
                                    }),
                                );
                                return;
                            }
                            env_vars.insert(k, v);
                        }
                    }
                    if let Some(ref c) = eval_cwd_path {
                        env_vars.insert("TURBO_LEAN_CALLER_CWD".to_string(), c.to_string_lossy().into_owned());
                    }
                    let eval_proj_opt = env_vars
                        .get("TURBO_LEAN_PROJECT_DIR")
                        .filter(|s| !s.is_empty())
                        .map(std::path::PathBuf::from)
                        .or_else(|| {
                            req.file_name
                                .as_deref()
                                .filter(|s| !s.is_empty())
                                .and_then(|f| {
                                    let p = Path::new(f);
                                    if p.is_absolute() {
                                        Some(crate::lake_build::infer_project_dir_from_lean_file(p))
                                    } else {
                                        req.cwd.as_deref().map(|c| {
                                            crate::lake_build::infer_project_dir_from_lean_file(
                                                &Path::new(c).join(p),
                                            )
                                        })
                                    }
                                })
                        })
                        .or_else(|| {
                            req.cwd
                                .as_deref()
                                .filter(|s| !s.is_empty())
                                .map(Path::new)
                                .filter(|p| crate::lake_build::has_lake_config(p))
                                .map(crate::lake_build::find_project_root)
                        });
                    if let Some(ref proj_dir) = eval_proj_opt {
                        if let Err(e) = crate::module_builder::try_project_lake_inputs_tag(proj_dir)
                        {
                            let msg = format!("{:#}", e);
                            let _ = write_json_response(
                                &mut stream,
                                200,
                                &serde_json::json!({
                                    "ok": false,
                                    "kernel_gate_active": false,
                                    "import_ok": false,
                                    "env_cache_hit": false,
                                    "prefix_cache_hit": false,
                                    "import_us": 0,
                                    "prefix_us": 0,
                                    "elab_us": 0,
                                    "heartbeats": 0,
                                    "stdout": "",
                                    "messages": [msg.clone()],
                                    "errors": [msg],
                                    "timed_out": false,
                                    "crashed": false,
                                    "deterministic": true
                                }),
                            );
                            return;
                        }
                        env_vars
                            .entry("TURBO_LEAN_PROJECT_DIR".to_string())
                            .or_insert_with(|| proj_dir.to_string_lossy().to_string());
                    }
                    env_vars.insert("LEAN_PATH".to_string(), anchored_req_lp.clone());
                    let eval_trust_domain = if caller_authorized_trusted {
                        "trusted"
                    } else {
                        "unverified"
                    };
                    let (_, eval_allowed_csv) = resolve_request_axiom_policy(
                        req.allowed_axioms.as_deref(),
                        eval_trust_domain,
                    );
                    env_vars.insert(
                        crate::splitter::ALLOWED_AXIOMS_ENV.to_string(),
                        eval_allowed_csv,
                    );
                    for key in crate::zygote::REQUEST_POLICY_KEYS.into_iter().skip(1) {
                        env_vars.insert(key.to_string(), if caller_authorized_trusted {
                            req.policy_tags.get(key).cloned().unwrap_or_default()
                        } else {
                            String::new()
                        });
                    }
                    let pre_resolved = if let Some(expected) = req.execution_identity.as_deref() {
                        let (imports, _) = crate::zygote::split_shard_for_zygote(src);
                        let actual = match crate::zygote::try_resolve_zygote_context(
                            tc,
                            &anchored_req_lp,
                            &env_vars,
                            &lean_bin,
                            &imports,
                        ) {
                            Ok(ctx) => ctx,
                            Err(error) => {
                                let _ = write_json_response(&mut stream, 400, &serde_json::json!({"ok": false, "status": "error", "error": format!("{error:#}")}));
                                return;
                            }
                        };
                        if expected != actual.identity {
                            let _ = write_json_response(
                                &mut stream,
                                409,
                                &eval_identity_mismatch_body(expected, &actual.identity),
                            );
                            return;
                        }
                        Some(actual)
                    } else {
                        None
                    };
                    match crate::zygote::eval_with_resolved_context_opts_with_args(
                        &req_store,
                        tc,
                        &anchored_req_lp,
                        &env_vars,
                        &lean_bin,
                        src,
                        false,
                        true,
                        req.file_name.as_deref(),
                        Some(crate::zygote::remaining_timeout_ms(
                            req.timeout_ms
                                .filter(|ms| *ms > 0)
                                .or_else(crate::zygote::invocation_timeout_ms)
                                .or(Some(900_000)),
                            request_started,
                        )),
                        &filtered_eval_args,
                        pre_resolved.as_ref(),
                    ) {
                        Ok((zreply, executed_binding, executed_identity)) => {
                            if let Some(expected) = req.execution_identity.as_deref() {
                                if executed_identity != expected {
                                    let _ = write_json_response(
                                        &mut stream,
                                        409,
                                        &eval_identity_mismatch_body(expected, &executed_identity),
                                    );
                                    return;
                                }
                            }
                            let mut deterministic = true;
                            if req.verify_determinism && !zreply.timed_out {
                                let audit = crate::splitter::split_lean_source(src, &[])
                                    .shards
                                    .into_iter()
                                    .map(|sh| sh.name)
                                    .collect();
                                let budget = req
                                    .timeout_ms
                                    .filter(|ms| *ms > 0)
                                    .or_else(crate::zygote::invocation_timeout_ms)
                                    .or(Some(900_000));
                                deterministic = crate::zygote::run_audited_lean_shard(
                                    &req_store,
                                    &lean_bin,
                                    &env_vars,
                                    eval_cwd_path.as_deref(),
                                    src,
                                    &audit,
                                    &filtered_eval_args,
                                    Some(crate::zygote::remaining_timeout_ms(
                                        budget,
                                        request_started,
                                    )),
                                )
                                .map(|out| out.status.success() == zreply.ok)
                                .unwrap_or(false);
                            }
                            let _ = write_json_response(
                                &mut stream,
                                200,
                                &serde_json::json!({
                                    "ok": zreply.ok && deterministic,
                                    "kernel_gate_active": zreply.kernel_gate_active,
                                    "import_ok": zreply.import_ok,
                                    "env_cache_hit": zreply.env_cache_hit,
                                    "prefix_cache_hit": zreply.prefix_cache_hit,
                                    "import_us": zreply.import_us,
                                    "prefix_us": zreply.prefix_us,
                                    "elab_us": zreply.elab_us,
                                    "heartbeats": zreply.heartbeats,
                                    "stdout": zreply.stdout,
                                    "messages": zreply.messages,
                                    "errors": zreply.errors,
                                    "timed_out": zreply.timed_out,
                                    "crashed": zreply.crashed,
                                    "scanner_version": zreply.scanner_version,
                                    "replay_version": zreply.replay_version,
                                    "decl_types": zreply.decl_types,
                                    "used_sorry": zreply.used_sorry,
                                    "sorry_decls": zreply.sorry_decls,
                                    "timeout_hotspots": zreply.timeout_hotspots,
                                    "simp_hotspots": zreply.simp_hotspots,
                                    "executed_execution_identity": executed_identity,
                                    "binding_ok": executed_binding == crate::zygote::ClosureBinding::Bound,
                                    "deterministic": deterministic
                                }),
                            );
                        }
                        Err(e) => {
                            let msg = e.to_string();
                            let _ = write_json_response(
                                &mut stream,
                                200,
                                &serde_json::json!({
                                    "ok": false,
                                    "kernel_gate_active": false,
                                    "import_ok": false,
                                    "env_cache_hit": false,
                                    "prefix_cache_hit": false,
                                    "import_us": 0,
                                    "prefix_us": 0,
                                    "elab_us": 0,
                                    "heartbeats": 0,
                                    "stdout": "",
                                    "messages": [],
                                    "error": msg,
                                    "errors": [msg],
                                    "timed_out": false,
                                    "crashed": true,
                                    "deterministic": false
                                }),
                            );
                        }
                    }
                }
                _ => {
                    let _ = write_http_response(
                        &mut stream,
                        404,
                        "application/json",
                        b"{\"error\":\"not_found\"}",
                    );
                }
            }
        });
    }
    Ok(())
}

/// Entrypoint alias for `turbo-lean serve`.
pub fn run_server(store_root: Option<&Path>, listen_addr: &str, gpu_enable: bool) -> Result<()> {
    serve_cas_http(store_root, listen_addr, gpu_enable)
}

pub fn run_server_with_auth(
    store_root: Option<&Path>,
    listen_addr: &str,
    gpu_enable: bool,
    api_token: Option<&str>,
    allow_unauthenticated_local: bool,
) -> Result<()> {
    serve_cas_http_with_auth(
        store_root,
        listen_addr,
        gpu_enable,
        api_token,
        allow_unauthenticated_local,
    )
}

/// Availability uses the same strict resolver as execution; no unrelated-toolchain fallback.
pub fn is_toolchain_installed(toolchain: &str) -> bool {
    std::env::current_dir()
        .ok()
        .and_then(|project| {
            crate::module_builder::ToolchainExecutables::resolve(&project, toolchain).ok()
        })
        .is_some()
}

pub(crate) fn resolve_server_lean_env_and_bin(
    _store: &TurboStore,
    toolchain: &str,
    lean_path: &str,
) -> Result<(
    std::collections::HashMap<String, String>,
    std::path::PathBuf,
)> {
    let tools =
        crate::module_builder::ToolchainExecutables::resolve(&std::env::current_dir()?, toolchain)?;
    let mut env_vars =
        std::collections::HashMap::from([("LEAN_PATH".to_string(), lean_path.to_string())]);
    tools.apply_env(&mut env_vars);
    Ok((env_vars, tools.lean))
}

/// Store key of a receipt this server publishes for a caller-supplied shard key. The epoch makes
/// receipts written before canonical rooted target + server-computed content binding unreachable.
fn server_receipt_key(shard_key: &str) -> String {
    format!("srv-v9:{}", shard_key)
}

/// Body of the HTTP 409 returned when the execution identity a `/eval` request pins no longer
/// matches the one actually resolved (or executed). Both identities are included so callers can
/// tell *what* changed -- a moved workspace, different declared Lake inputs, extra axioms,
/// toolchain -- instead of guessing from the bare message; matching on `error` alone stays valid.
pub(crate) fn eval_identity_mismatch_body(expected: &str, actual: &str) -> serde_json::Value {
    serde_json::json!({
        "ok": false,
        "error": "eval execution identity changed",
        "expected_identity": expected,
        "actual_identity": actual,
    })
}

/// Pin the request's toolchain for an elan-proxied `lean` unless the environment already does.
fn set_elan_toolchain(env_vars: &mut std::collections::HashMap<String, String>, toolchain: &str) {
    if !toolchain.is_empty() && toolchain != "unknown" {
        env_vars
            .entry("ELAN_TOOLCHAIN".to_string())
            .or_insert_with(|| toolchain.trim().to_string());
    }
}

fn resolve_request_axiom_policy(
    req_extra: Option<&[String]>,
    trust_domain: &str,
) -> (Vec<String>, String) {
    if trust_domain != "trusted" {
        return (
            crate::splitter::allowed_axioms_with_extra(&[]),
            String::new(),
        );
    }
    let mut cleaned: Vec<String> = match req_extra {
        Some(extra) => extra
            .iter()
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect(),
        None => crate::zygote::request_policy(&Default::default())
            .remove(crate::splitter::ALLOWED_AXIOMS_ENV)
            .unwrap_or_default()
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect(),
    };
    cleaned.sort();
    cleaned.dedup();
    let csv = cleaned.join(",");
    (crate::splitter::allowed_axioms_with_extra(&cleaned), csv)
}

fn source_may_have_hygiene_issue(s: &str) -> bool {
    s.contains("sorry")
        || s.contains("native_decide")
        || s.contains("bv_decide")
        || s.contains("trustCompiler")
        || s.contains("unsafe")
        || s.contains("extern")
        || s.contains("implemented_by")
        || s.contains("axiom")
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HttpShardReceiptContext {
    lean_args_digest: String,
    allowed_axioms: Vec<String>,
    target_context: Vec<String>,
    target_content_digests: Vec<String>,
    toolchain_policy: String,
    import_context: String,
}

#[derive(Debug, Clone, Default)]
struct ServerTargetDigest {
    canon_rooted: String,
    gen_rooted: String,
    prefix_env_hash: String,
    stmt_hash: String,
    proof_hash: String,
}

impl ServerTargetDigest {
    fn framed_entry(&self) -> String {
        format!(
            "{}|{}|{}|{}|{}",
            self.canon_rooted,
            self.gen_rooted,
            self.prefix_env_hash,
            self.stmt_hash,
            self.proof_hash
        )
    }
}

fn compute_server_target_digest(
    canon_rooted: &str,
    shards: &[crate::splitter::TheoremShard],
    fast_map: &crate::splitter::FastVerifyMap,
) -> Result<ServerTargetDigest> {
    let lookup_rooted = fast_map.gen_for_orig(canon_rooted).unwrap_or(canon_rooted);
    let gen_rooted = if lookup_rooted == canon_rooted {
        String::new()
    } else {
        lookup_rooted.to_string()
    };
    let sh = shards
        .iter()
        .find(|s| s.rooted_name() == lookup_rooted)
        .ok_or_else(|| {
            anyhow::anyhow!(
                "Resolved target `{}` (lookup `{}`) missing from parsed shard declarations",
                canon_rooted,
                lookup_rooted
            )
        })?;
    Ok(ServerTargetDigest {
        canon_rooted: canon_rooted.to_string(),
        gen_rooted,
        prefix_env_hash: sh.prefix_env_hash.clone(),
        stmt_hash: sh.stmt_hash.clone(),
        proof_hash: sh.proof_hash.clone(),
    })
}

impl HttpShardReceiptContext {
    fn resolve_base(
        store: &TurboStore,
        toolchain: &str,
        req_lean_path: &str,
        shard_source: &str,
        lean_args_digest: Option<&str>,
        allowed_axioms: &[String],
        allowed_axioms_csv: &str,
        trust_domain: &str,
    ) -> Result<(
        Self,
        std::collections::HashMap<String, String>,
        std::path::PathBuf,
    )> {
        let anchored_lp = crate::module_builder::anchor_lean_path_str(req_lean_path, None)?;
        let (mut env_vars, lean_bin) =
            resolve_server_lean_env_and_bin(store, toolchain, &anchored_lp)?;
        env_vars.insert("LEAN_PATH".to_string(), anchored_lp.clone());
        for (key, value) in crate::zygote::request_policy(&env_vars) {
            env_vars.insert(key, if trust_domain == "trusted" { value } else { String::new() });
        }
        env_vars.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.to_string(),
            allowed_axioms_csv.to_string(),
        );
        let (raw_imports_csv, _) = crate::zygote::split_shard_for_zygote(shard_source);
        let zctx = crate::zygote::try_resolve_zygote_context(
            toolchain,
            &anchored_lp,
            &env_vars,
            &lean_bin,
            &raw_imports_csv,
        )?;
        let mut canon_axioms: Vec<String> = allowed_axioms
            .iter()
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        canon_axioms.sort();
        canon_axioms.dedup();
        let import_context = format!(
            "{}|{}|{}",
            zctx.lean_path, zctx.imports_csv, zctx.olean_digest
        );
        Ok((
            Self {
                lean_args_digest: lean_args_digest.unwrap_or("").to_string(),
                allowed_axioms: canon_axioms,
                target_context: Vec::new(),
                target_content_digests: Vec::new(),
                toolchain_policy: zctx.toolchain_policy,
                import_context,
            },
            env_vars,
            lean_bin,
        ))
    }

    fn with_targets_and_digests(
        &self,
        targets: &[String],
        shards: &[crate::splitter::TheoremShard],
        fast_map: &crate::splitter::FastVerifyMap,
    ) -> Result<(Self, Vec<ServerTargetDigest>)> {
        let mut canon_targets: Vec<String> = targets
            .iter()
            .map(|t| t.trim())
            .filter(|t| !t.is_empty())
            .map(String::from)
            .collect();
        canon_targets.sort();
        canon_targets.dedup();
        let mut digests = Vec::with_capacity(canon_targets.len());
        let mut content_entries = Vec::with_capacity(canon_targets.len());
        for canon in &canon_targets {
            let td = compute_server_target_digest(canon, shards, fast_map)?;
            content_entries.push(td.framed_entry());
            digests.push(td);
        }
        let mut out = self.clone();
        out.target_context = canon_targets;
        out.target_content_digests = content_entries;
        Ok((out, digests))
    }
}

fn hash_framed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_framed_slice(h: &mut blake3::Hasher, items: &[String]) {
    h.update(&(items.len() as u64).to_le_bytes());
    for item in items {
        hash_framed_str(h, item);
    }
}

// Caller keys are opaque; the server binds every cached HTTP receipt to its full effective
// verification context (verifier provenance, options, allowed axioms, audited targets,
// server-computed content digests, toolchain/compiler, and LEAN_PATH).
fn context_bound_http_key(key: &str, ctx: &HttpShardReceiptContext) -> String {
    let base = server_receipt_key(key);
    let mut h = blake3::Hasher::new();
    h.update(b"http-shard-context-v10:");
    h.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    h.update(b":");
    h.update(&crate::zygote::ZYGOTE_SCANNER_VERSION.to_le_bytes());
    h.update(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
    hash_framed_str(&mut h, &base);
    hash_framed_str(&mut h, &ctx.lean_args_digest);
    hash_framed_slice(&mut h, &ctx.allowed_axioms);
    hash_framed_slice(&mut h, &ctx.target_context);
    hash_framed_slice(&mut h, &ctx.target_content_digests);
    hash_framed_str(&mut h, &ctx.toolchain_policy);
    hash_framed_str(&mut h, &ctx.import_context);
    h.finalize().to_hex().to_string()
}

fn context_bound_receipt(
    mut receipt: serde_json::Value,
    ctx: &HttpShardReceiptContext,
) -> Result<Vec<u8>> {
    if !receipt.is_object() {
        anyhow::bail!("HTTP shard receipt must serialize as a JSON object");
    }
    receipt["receipt_schema"] = serde_json::Value::String("srv-v9".to_string());
    receipt["scanner_version"] = crate::zygote::ZYGOTE_SCANNER_VERSION.into();
    receipt["replay_version"] = crate::zygote::ZYGOTE_REPLAY_VERSION.into();
    receipt["lean_args_digest"] = serde_json::Value::String(ctx.lean_args_digest.clone());
    receipt["allowed_axioms"] = serde_json::json!(ctx.allowed_axioms);
    receipt["target_context"] = serde_json::json!(ctx.target_context);
    receipt["target_content_digests"] = serde_json::json!(ctx.target_content_digests);
    receipt["toolchain_policy"] = serde_json::Value::String(ctx.toolchain_policy.clone());
    receipt["import_context"] = serde_json::Value::String(ctx.import_context.clone());
    Ok(serde_json::to_vec(&receipt)?)
}

fn receipt_matches_http_context(
    receipt: &serde_json::Value,
    ctx: &HttpShardReceiptContext,
) -> bool {
    let version = |field: &str| receipt[field].as_u64().and_then(|v| u32::try_from(v).ok());
    let str_vec_eq = |field: &serde_json::Value, expected: &[String]| -> bool {
        field
            .as_array()
            .map(|arr| {
                arr.len() == expected.len()
                    && arr
                        .iter()
                        .zip(expected)
                        .all(|(v, exp)| v.as_str() == Some(exp.as_str()))
            })
            .unwrap_or(false)
    };
    receipt["receipt_schema"].as_str() == Some("srv-v9")
        && crate::zygote::verifier_provenance_ok(
            version("scanner_version").unwrap_or(0),
            version("replay_version").unwrap_or(0),
        )
        && receipt["lean_args_digest"].as_str() == Some(ctx.lean_args_digest.as_str())
        && str_vec_eq(&receipt["allowed_axioms"], &ctx.allowed_axioms)
        && str_vec_eq(&receipt["target_context"], &ctx.target_context)
        && str_vec_eq(
            &receipt["target_content_digests"],
            &ctx.target_content_digests,
        )
        && receipt["toolchain_policy"].as_str() == Some(ctx.toolchain_policy.as_str())
        && receipt["import_context"].as_str() == Some(ctx.import_context.as_str())
}

fn context_matching_http_hits(
    store: &TurboStore,
    key_contexts: &[(String, HttpShardReceiptContext)],
    trust_domain: &str,
) -> Result<std::collections::HashMap<String, serde_json::Value>> {
    let keys: Vec<String> = key_contexts.iter().map(|(k, _)| k.clone()).collect();
    let expected_by_key: std::collections::HashMap<&str, &HttpShardReceiptContext> = key_contexts
        .iter()
        .map(|(k, ctx)| (k.as_str(), ctx))
        .collect();
    let raw_hits = store.batch_get_theorem_shards_readonly(&keys, trust_domain)?;
    let mut hits = std::collections::HashMap::with_capacity(raw_hits.len());
    for (k, blob_hash) in raw_hits {
        let Some(expected) = expected_by_key.get(k.as_str()) else {
            continue;
        };
        let Some(receipt) = store
            .read_verified_blob(&blob_hash)
            .and_then(|bytes| serde_json::from_slice::<serde_json::Value>(&bytes).ok())
        else {
            continue;
        };
        if receipt_matches_http_context(&receipt, expected) {
            hits.insert(k, receipt);
        }
    }
    Ok(hits)
}

fn receipt_matches_expected_type(
    receipt: &serde_json::Value,
    expected_decl: &str,
    expected_kernel_type_hash: Option<&str>,
) -> bool {
    match expected_kernel_type_hash {
        None => true,
        Some(exp_hash) => {
            receipt["decl"].as_str().is_some_and(|d| {
                crate::splitter::canonicalize_lean_name(d)
                    == crate::splitter::canonicalize_lean_name(expected_decl)
            }) && receipt["kernel_type_hash"].as_str() == Some(exp_hash)
        }
    }
}

#[allow(clippy::type_complexity)]
fn execute_check_shard_payload_deferred_with_domain(
    store: &mut TurboStore,
    req: &CheckShardHttpRequest,
    trust_domain: &str,
    timeout_ms: Option<u64>,
) -> Result<(
    serde_json::Value,
    Option<(String, Vec<(String, String, Vec<u8>, i64)>)>,
    Option<String>,
)> {
    crate::module_builder::validate_lean_args(&req.lean_args)?;
    crate::splitter::reject_checking_weakening(&req.shard_source)?;
    let t0 = std::time::Instant::now();
    if req.shard_key.is_empty() || req.shard_source.is_empty() {
        anyhow::bail!("Missing shard_key or shard_source in /check-shard request");
    }

    // The Lake file inputs a shard's project declares reach this cache through `req.shard_key`,
    // which the client derives from `prefix_env_hash` -- and that now folds in
    // `module_builder::project_lake_inputs_tag`. The server deliberately does not re-derive it: it
    // has the shard source and nothing else, no checkout and no lakefile, so it cannot know what
    // the requester declared. It is a content-addressed store keyed by whatever the requester
    // computed, and a requester whose inputs changed presents a different key here.
    //
    // The converse also holds for the elaboration below: a shard that reads a declared input
    // cannot be verified remotely at all, because the file is not on this host -- `include_str`
    // fails to resolve rather than silently reading different bytes.
    let filtered_req_args = crate::module_builder::validate_effective_lean_args(&req.lean_args)?;
    let req_args_digest_opt = crate::module_builder::compute_lean_args_digest(&filtered_req_args)?;

    let (req_allowed, req_allowed_csv) =
        resolve_request_axiom_policy(req.allowed_axioms.as_deref(), trust_domain);
    // A named target is gated (and checked with its name) on every path, the local daemon's
    // `skip_cas_lock` requests included. A batch names its targets in `targets`; one that names none
    // has every declaration of its source treated as a target (so no `sorry` stub is admitted).
    let parsed_source = crate::splitter::split_lean_source_fast_no_cone(&req.shard_source, &[]);
    let fast_map = crate::splitter::FastVerifyMap::parse_and_validate(
        &req.shard_source,
        &parsed_source.shards,
    )?;
    let named_target = !matches!(req.decl.as_str(), "" | "__batch__" | "__coalesced_batch__");
    let decl_resolved = if named_target {
        Some(crate::splitter::resolve_shard_rooted_targets_with_map(
            &parsed_source.shards,
            std::slice::from_ref(&req.decl),
            &fast_map,
        )?)
    } else {
        None
    };
    let explicit_targets = if !req.targets.is_empty() {
        Some(crate::splitter::resolve_shard_rooted_targets_with_map(
            &parsed_source.shards,
            &req.targets,
            &fast_map,
        )?)
    } else {
        None
    };
    let mut stub_targets: Vec<String> = match (decl_resolved, explicit_targets) {
        (Some(d), Some(mut t)) => {
            t.sort();
            t.dedup();
            if t != d {
                anyhow::bail!(
                    "Contradictory /check-shard request: `decl` resolves to {:?} while `targets` resolves to {:?}",
                    d,
                    t
                );
            }
            d
        }
        (Some(d), None) => d,
        (None, Some(mut t)) => {
            t.sort();
            t.dedup();
            t
        }
        (None, None) => parsed_source
            .shards
            .iter()
            .map(|sh| fast_map.canonical_rooted_for_shard(sh))
            .collect(),
    };
    stub_targets.sort();
    stub_targets.dedup();
    if stub_targets.is_empty() {
        anyhow::bail!("No theorem declarations found in /check-shard request");
    }
    let canonical_decl: String = if stub_targets.len() == 1 {
        stub_targets[0]
            .strip_prefix("_root_.")
            .unwrap_or(stub_targets[0].as_str())
            .to_string()
    } else {
        "__batch__".to_string()
    };

    if source_may_have_hygiene_issue(&req.shard_source) {
        let clean_source = crate::splitter::strip_lean_comments(&req.shard_source);
        let source_violations = crate::splitter::audit_hygiene(&clean_source);
        if source_violations.native_violation_under(&req_allowed)
            || source_violations.has_trust_compiler
            || source_violations.has_unsafe
            || source_violations.has_extern_or_implemented_by
        {
            anyhow::bail!(
                "Soundness hygiene violation in remote shard `{}`: {:?}",
                canonical_decl,
                source_violations.flagged_items
            );
        }

        if source_violations.has_sorry {
            let target_body = if parsed_source.shards.len() == 1 {
                let s = &parsed_source.shards[0];
                format!("{}\n{}", s.signature_text, s.proof_text)
            } else {
                let req_set: std::collections::HashSet<String> =
                    stub_targets.iter().cloned().collect();
                let matched: Vec<String> = parsed_source
                    .shards
                    .iter()
                    .filter(|s| fast_map.shard_matches_targets(s, &req_set))
                    .map(|s| format!("{}\n{}", s.signature_text, s.proof_text))
                    .collect();
                if matched.is_empty() {
                    clean_source.clone()
                } else {
                    matched.join("\n")
                }
            };
            let clean_target = crate::splitter::strip_lean_comments(&target_body);
            let violations = crate::splitter::audit_hygiene(&clean_target);
            if !violations.disallowed_items_under(&req_allowed).is_empty() {
                anyhow::bail!(
                    "Soundness hygiene violation in remote shard `{}`: {:?}",
                    canonical_decl,
                    violations.flagged_items
                );
            }
        }
    }

    let toolchain = if req.toolchain.is_empty() || req.toolchain == "unknown" {
        "leanprover/lean4:v4.36.0"
    } else {
        req.toolchain.as_str()
    };

    let (base_ctx, mut env_vars, lean_bin) = HttpShardReceiptContext::resolve_base(
        store,
        toolchain,
        &req.lean_path,
        &req.shard_source,
        req_args_digest_opt.as_deref(),
        &req_allowed,
        &req_allowed_csv,
        trust_domain,
    )?;
    let (receipt_ctx, target_digests) =
        base_ctx.with_targets_and_digests(&stub_targets, &parsed_source.shards, &fast_map)?;
    let (server_prefix_hash, server_stmt_hash, server_proof_hash) = if target_digests.len() == 1 {
        let d = &target_digests[0];
        (
            d.prefix_env_hash.clone(),
            d.stmt_hash.clone(),
            d.proof_hash.clone(),
        )
    } else {
        let mut h_pre = blake3::Hasher::new();
        let mut h_stmt = blake3::Hasher::new();
        let mut h_prf = blake3::Hasher::new();
        for d in &target_digests {
            hash_framed_str(&mut h_pre, &d.prefix_env_hash);
            hash_framed_str(&mut h_stmt, &d.stmt_hash);
            hash_framed_str(&mut h_prf, &d.proof_hash);
        }
        (
            h_pre.finalize().to_hex().to_string(),
            h_stmt.finalize().to_hex().to_string(),
            h_prf.finalize().to_hex().to_string(),
        )
    };
    let cache_key = context_bound_http_key(&req.shard_key, &receipt_ctx);

    if !req.skip_cas_lock {
        if let Some(hit_receipt) = context_matching_http_hits(
            store,
            &[(cache_key.clone(), receipt_ctx.clone())],
            trust_domain,
        )?
        .get(&cache_key)
        .filter(|r| {
            receipt_matches_expected_type(
                r,
                &canonical_decl,
                req.expected_kernel_type_hash.as_deref(),
            )
        }) {
            let cached_kth = hit_receipt["kernel_type_hash"]
                .as_str()
                .map(String::from)
                .or_else(|| req.expected_kernel_type_hash.clone());
            return Ok((
                serde_json::json!({
                    "status": "remote_theorem_cache_hit",
                    "decl": canonical_decl,
                    "verified_targets": stub_targets,
                    "shard_key": req.shard_key,
                    "coalesced": false,
                    "interface_hash": req.interface_hash,
                    "prefix_env_hash": server_prefix_hash,
                    "kernel_type_hash": cached_kth,
                    "server_arch": std::env::consts::ARCH,
                    "server_elapsed_ms": t0.elapsed().as_millis()
                }),
                None,
                Some(cache_key.clone()),
            ));
        }
    }

    let expected_types: Vec<(String, String)> = match req.expected_kernel_type_hash.as_ref() {
        Some(kth) if stub_targets.len() == 1 => vec![(canonical_decl.clone(), kth.clone())],
        Some(kth) if !req.decl.is_empty() => vec![(req.decl.clone(), kth.clone())],
        _ => Vec::new(),
    };

    let mut zygote_used = false;
    let mut zygote_env_cache_hit = false;
    let mut zygote_import_us = 0u64;
    let mut zygote_elab_us = 0u64;
    let mut zygote_heartbeats = 0u64;
    let mut zygote_proof_nodes = 0u64;
    let mut zygote_rss_delta = 0i64;
    let mut zygote_peak_rss = 0u64;
    let mut zygote_used_constants: Vec<String> = Vec::new();
    let mut verified_decl_types: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();

    match crate::zygote::eval_with_zygote_pool_for_targets(
        store,
        toolchain,
        &req.lean_path,
        &env_vars,
        &lean_bin,
        &req.shard_source,
        &stub_targets,
        Some(crate::zygote::remaining_timeout_ms(timeout_ms, t0)),
        &filtered_req_args,
    ) {
        Ok(zreply) if zreply.import_ok && !zreply.crashed && !zreply.timed_out => {
            if !zreply.ok {
                let diag = crate::zygote::format_hotspot_diagnostics(
                    &zreply.timeout_hotspots,
                    &zreply.simp_hotspots,
                );
                if diag.is_empty() {
                    anyhow::bail!(
                        "Remote `lean` shard verification failed for `{}`:\n{}",
                        req.decl,
                        zreply.errors.join("\n")
                    );
                } else {
                    anyhow::bail!(
                        "Remote `lean` shard verification failed for `{}`:\n{}\n{}",
                        req.decl,
                        zreply.errors.join("\n"),
                        diag
                    );
                }
            }
            if !expected_types.is_empty() {
                crate::zygote::verify_attested_decl_types(&zreply.decl_types, &expected_types)?;
            }
            zygote_used = true;
            zygote_env_cache_hit = zreply.env_cache_hit;
            zygote_import_us = zreply.import_us;
            zygote_elab_us = zreply.elab_us;
            zygote_heartbeats = zreply.heartbeats;
            zygote_proof_nodes = zreply.proof_term_nodes;
            zygote_rss_delta = zreply.rss_delta_mb;
            zygote_peak_rss = zreply.peak_rss_mb;
            zygote_used_constants = zreply.used_constants;
            verified_decl_types = zreply.decl_types;
        }
        Ok(zreply) if zreply.crashed || zreply.timed_out => {
            let diag = crate::zygote::format_hotspot_diagnostics(
                &zreply.timeout_hotspots,
                &zreply.simp_hotspots,
            );
            if diag.is_empty() {
                anyhow::bail!(
                    "Remote `lean` shard verification failed for `{}`:\n{}",
                    req.decl,
                    zreply.errors.join("\n")
                );
            } else {
                anyhow::bail!(
                    "Remote `lean` shard verification failed for `{}`:\n{}\n{}",
                    req.decl,
                    zreply.errors.join("\n"),
                    diag
                );
            }
        }
        Ok(_) if req.skip_cas_lock => {
            return Err(crate::zygote::ZygoteImportUnavailable(req.decl.clone()).into());
        }
        Ok(_) => {}
        Err(e) => return Err(e),
    }

    if !zygote_used {
        let audit_set: std::collections::HashSet<String> = stub_targets.iter().cloned().collect();
        set_elan_toolchain(&mut env_vars, &req.toolchain);
        let (out, cli_decl_types) = crate::zygote::run_audited_lean_shard_with_types_report(
            store,
            &lean_bin,
            &env_vars,
            None,
            &req.shard_source,
            &audit_set,
            &expected_types,
            &filtered_req_args,
            Some(crate::zygote::remaining_timeout_ms(timeout_ms, t0)),
        )?;
        if !out.status.success() {
            anyhow::bail!(
                "Remote `lean` shard verification failed for `{}`:\n{}\n{}",
                req.decl,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        verified_decl_types = cli_decl_types;
    }

    let attested_single_kth = req.expected_kernel_type_hash.clone().or_else(|| {
        if stub_targets.len() == 1 {
            verified_decl_types
                .get(&canonical_decl)
                .or_else(|| verified_decl_types.get(&stub_targets[0]))
                .cloned()
        } else {
            None
        }
    });

    let dur_ms = t0.elapsed().as_millis() as i64;
    let dur_us = t0.elapsed().as_micros() as u64;
    let deferred = if req.skip_cas_lock {
        None
    } else {
        let mut receipt_obj = serde_json::json!({
            "decl": canonical_decl,
            "prefix_env_hash": server_prefix_hash,
            "stmt_hash": server_stmt_hash,
            "proof_hash": server_proof_hash,
            "verified_at": now_unix()
        });
        if let Some(ref kth) = attested_single_kth {
            receipt_obj["kernel_type_hash"] = serde_json::Value::String(kth.clone());
        }
        let receipt = context_bound_receipt(receipt_obj, &receipt_ctx)?;
        Some((
            toolchain.to_string(),
            vec![(cache_key, canonical_decl.clone(), receipt, dur_ms)],
        ))
    };

    Ok((
        serde_json::json!({
            "status": "remote_theorem_verified",
            "decl": canonical_decl,
            "verified_targets": stub_targets,
            "shard_key": req.shard_key,
            "interface_hash": req.interface_hash,
            "prefix_env_hash": server_prefix_hash,
            "kernel_type_hash": attested_single_kth,
            "decl_types": verified_decl_types,
            "server_arch": std::env::consts::ARCH,
            "server_elapsed_ms": dur_ms,
            "server_elapsed_us": dur_us,
            "zygote_used": zygote_used,
            "zygote_env_cache_hit": zygote_env_cache_hit,
            "zygote_import_us": zygote_import_us,
            "zygote_elab_us": zygote_elab_us,
            "heartbeats": zygote_heartbeats,
            "proof_term_nodes": zygote_proof_nodes,
            "rss_delta_mb": zygote_rss_delta,
            "peak_rss_mb": zygote_peak_rss,
            "used_constants": zygote_used_constants
        }),
        deferred,
        None,
    ))
}

#[cfg(test)]
pub(crate) fn execute_check_shard_payload(
    store: &mut TurboStore,
    req: &CheckShardHttpRequest,
) -> Result<serde_json::Value> {
    let (val, deferred, deferred_hit) =
        execute_check_shard_payload_deferred_with_domain(store, req, "trusted", None)?;
    if let Some((tc, items)) = deferred {
        store.batch_publish_theorem_shards(&tc, "trusted", &items)?;
    }
    if let Some(hk) = deferred_hit {
        store.batch_increment_action_hits(&[hk])?;
    }
    Ok(val)
}

#[allow(clippy::type_complexity)]
fn execute_check_shards_batch_payload_deferred(
    store: &mut TurboStore,
    req: &CheckShardsBatchRequest,
    timeout_ms: Option<u64>,
) -> Result<(
    CheckShardsBatchResponse,
    Option<(String, String, Vec<(String, String, Vec<u8>, i64)>)>,
    Vec<String>,
)> {
    crate::module_builder::validate_lean_args(&req.lean_args)?;
    crate::splitter::reject_checking_weakening(&req.coalesced_shard_source)?;
    let t0 = std::time::Instant::now();
    if req.items.is_empty() || req.coalesced_shard_source.is_empty() {
        anyhow::bail!("Missing items or coalesced_shard_source in /check-shards-batch request");
    }

    let trust_domain = if req.trust_domain.is_empty() {
        "trusted"
    } else {
        req.trust_domain.as_str()
    };
    let toolchain = if req.toolchain.is_empty() || req.toolchain == "unknown" {
        "leanprover/lean4:v4.36.0"
    } else {
        req.toolchain.as_str()
    };

    let filtered_batch_args = crate::module_builder::validate_effective_lean_args(&req.lean_args)?;
    let batch_args_digest_opt =
        crate::module_builder::compute_lean_args_digest(&filtered_batch_args)?;
    let (req_allowed, req_allowed_csv) =
        resolve_request_axiom_policy(req.allowed_axioms.as_deref(), trust_domain);
    let parsed_batch =
        crate::splitter::split_lean_source_fast_no_cone(&req.coalesced_shard_source, &[]);
    let raw_item_targets: Vec<String> = req.items.iter().map(|i| i.decl_name.clone()).collect();
    let (resolved_item_decls, batch_fast_map) = crate::splitter::resolve_shard_rooted_targets(
        &req.coalesced_shard_source,
        &parsed_batch.shards,
        &raw_item_targets,
    )?;
    let (base_ctx, mut env_vars, lean_bin) = HttpShardReceiptContext::resolve_base(
        store,
        toolchain,
        &req.lean_path,
        &req.coalesced_shard_source,
        batch_args_digest_opt.as_deref(),
        &req_allowed,
        &req_allowed_csv,
        trust_domain,
    )?;
    let mut item_key_contexts: Vec<(String, HttpShardReceiptContext)> =
        Vec::with_capacity(req.items.len());
    let mut item_server_digests: Vec<ServerTargetDigest> = Vec::with_capacity(req.items.len());
    for (i, canon_decl) in req.items.iter().zip(&resolved_item_decls) {
        let (ctx, mut d_vec) = base_ctx.with_targets_and_digests(
            std::slice::from_ref(canon_decl),
            &parsed_batch.shards,
            &batch_fast_map,
        )?;
        let td = d_vec.pop().unwrap_or_default();
        item_key_contexts.push((context_bound_http_key(&i.shard_key, &ctx), ctx));
        item_server_digests.push(td);
    }
    let mut bound_hits = context_matching_http_hits(store, &item_key_contexts, trust_domain)?;
    let mut hit_mask: Vec<bool> = Vec::with_capacity(req.items.len());
    let mut verified_decl_types: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    for ((item, canon_decl), (k, _)) in req
        .items
        .iter()
        .zip(&resolved_item_decls)
        .zip(&item_key_contexts)
    {
        let clean_decl = canon_decl.strip_prefix("_root_.").unwrap_or(canon_decl);
        let matched_receipt = bound_hits.remove(k).filter(|receipt| {
            receipt_matches_expected_type(
                receipt,
                clean_decl,
                item.expected_kernel_type_hash.as_deref(),
            )
        });
        if let Some(receipt) = matched_receipt {
            if let Some(kth) = receipt["kernel_type_hash"].as_str() {
                verified_decl_types.insert(clean_decl.to_string(), kth.to_string());
                if item.decl_name != clean_decl {
                    verified_decl_types.insert(item.decl_name.clone(), kth.to_string());
                }
            }
            hit_mask.push(true);
        } else {
            hit_mask.push(false);
        }
    }
    let hit_keys: Vec<String> = item_key_contexts
        .iter()
        .zip(&hit_mask)
        .filter(|&(_, &hit)| hit)
        .map(|((k, _), _)| k.clone())
        .collect();
    let cache_hits = hit_keys.len();

    if source_may_have_hygiene_issue(&req.coalesced_shard_source) {
        let stripped = crate::splitter::strip_lean_comments(&req.coalesced_shard_source);
        let violations = crate::splitter::audit_hygiene(&stripped);
        if violations.native_violation_under(&req_allowed)
            || violations.has_trust_compiler
            || violations.has_unsafe
            || violations.has_extern_or_implemented_by
        {
            anyhow::bail!(
                "Soundness hygiene violation in remote batch shard payload: {:?}",
                violations.flagged_items
            );
        }
        if violations.has_sorry {
            let target_set: HashSet<String> = resolved_item_decls
                .iter()
                .zip(&hit_mask)
                .filter(|&(_, &hit)| !hit)
                .map(|(d, _)| d.clone())
                .collect();
            let uncached_has_sorry = parsed_batch.shards.iter().any(|sh| {
                batch_fast_map.shard_matches_targets(sh, &target_set)
                    && crate::splitter::audit_hygiene(&crate::splitter::strip_lean_comments(
                        &sh.proof_text,
                    ))
                    .has_sorry
            });
            if uncached_has_sorry || parsed_batch.shards.is_empty() {
                anyhow::bail!(
                    "Soundness hygiene violation in remote batch shard payload: uncached theorem contains `sorry`"
                );
            }
        }
    }

    // Cached results are served only after the payload passed the hygiene gates above.
    if cache_hits == req.items.len() {
        return Ok((
            CheckShardsBatchResponse {
                ok: true,
                verified_count: 0,
                cache_hits,
                elapsed_ms: (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
                exit_code: 0,
                stdout: String::new(),
                stderr: String::new(),
                error: None,
                verified_decl_types,
            },
            None,
            hit_keys,
        ));
    }

    let server_uncached_decls: HashSet<String> = resolved_item_decls
        .iter()
        .zip(&hit_mask)
        .filter(|&(_, &hit)| !hit)
        .map(|(d, _)| d.clone())
        .collect();
    let effective_batch_source = if cache_hits > 0 {
        crate::splitter::build_coalesced_shard_source(
            &req.coalesced_shard_source,
            &server_uncached_decls,
        )
    } else {
        req.coalesced_shard_source.clone()
    };

    let expected_batch_types: Vec<(String, String)> = req
        .items
        .iter()
        .zip(&resolved_item_decls)
        .zip(&hit_mask)
        .filter(|&(_, &hit)| !hit)
        .filter_map(|((i, canon_decl), _)| {
            let clean_decl = canon_decl.strip_prefix("_root_.").unwrap_or(canon_decl);
            i.expected_kernel_type_hash
                .as_ref()
                .map(|kth| (clean_decl.to_string(), kth.clone()))
        })
        .collect();
    let mut zygote_handled = false;
    let mut stdout = String::new();
    let mut stderr = String::new();
    let mut exit_code = 0i32;

    let batch_audit = server_uncached_decls;
    let mut batch_targets: Vec<String> = batch_audit.iter().cloned().collect();
    batch_targets.sort();
    match crate::zygote::eval_with_zygote_pool_for_targets(
        store,
        toolchain,
        &req.lean_path,
        &env_vars,
        &lean_bin,
        &effective_batch_source,
        &batch_targets,
        Some(crate::zygote::remaining_timeout_ms(timeout_ms, t0)),
        &filtered_batch_args,
    ) {
        Ok(zreply) if zreply.import_ok || zreply.crashed || zreply.timed_out => {
            zygote_handled = true;
            if !zreply.ok || zreply.crashed || zreply.timed_out {
                exit_code = 1;
                stderr = zreply.errors.join("\n");
            } else {
                if !expected_batch_types.is_empty() {
                    if let Err(e) = crate::zygote::verify_attested_decl_types(
                        &zreply.decl_types,
                        &expected_batch_types,
                    ) {
                        exit_code = 1;
                        stderr = format!("{:#}", e);
                    }
                }
                if exit_code == 0 {
                    verified_decl_types.extend(zreply.decl_types);
                }
            }
        }
        Ok(_) => {}
        Err(e) => {
            zygote_handled = true;
            exit_code = 1;
            stderr = format!("{:#}", e);
        }
    }

    if !zygote_handled {
        if !req.lean_path.is_empty() {
            let full_lean_path = append_toolchain_lean_path(
                crate::module_builder::anchor_lean_path_str(&req.lean_path, None)?,
                &lean_bin,
            )?;
            env_vars.insert("LEAN_PATH".to_string(), full_lean_path);
        }

        set_elan_toolchain(&mut env_vars, &req.toolchain);
        match crate::zygote::run_audited_lean_shard_with_types_report(
            store,
            &lean_bin,
            &env_vars,
            None,
            &effective_batch_source,
            &batch_audit,
            &expected_batch_types,
            &filtered_batch_args,
            Some(crate::zygote::remaining_timeout_ms(timeout_ms, t0)),
        ) {
            Ok((out, cli_decl_types)) => {
                exit_code = out.status.code().unwrap_or(-1);
                stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                if exit_code == 0 {
                    verified_decl_types.extend(cli_decl_types);
                }
            }
            Err(e) => {
                exit_code = 1;
                stderr = format!("{:#}", e);
            }
        }
    }

    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0;

    if exit_code != 0 {
        return Ok((
            CheckShardsBatchResponse {
                ok: false,
                verified_count: 0,
                cache_hits,
                elapsed_ms,
                exit_code,
                stdout: stdout.clone(),
                stderr: stderr.clone(),
                error: Some(format!(
                    "Remote `lean` batch shard verification failed (exit {}):\n{}\n{}",
                    exit_code, stdout, stderr
                )),
                verified_decl_types: std::collections::BTreeMap::new(),
            },
            None,
            Vec::new(),
        ));
    }

    let uncached_count = req.items.len().saturating_sub(cache_hits);
    let per_shard_ms = ((t0.elapsed().as_millis() as i64) / (uncached_count.max(1) as i64)).max(1);
    let now = now_unix();
    let mut publish_items = Vec::with_capacity(uncached_count);
    for ((item, (canon_decl, srv_digest)), ((bound_key, item_ctx), &hit)) in req
        .items
        .iter()
        .zip(resolved_item_decls.iter().zip(&item_server_digests))
        .zip(item_key_contexts.iter().zip(&hit_mask))
    {
        if hit {
            continue;
        }
        let clean_decl = canon_decl.strip_prefix("_root_.").unwrap_or(canon_decl);
        let attested_kth = item.expected_kernel_type_hash.clone().or_else(|| {
            verified_decl_types
                .get(clean_decl)
                .or_else(|| verified_decl_types.get(canon_decl))
                .cloned()
        });
        let mut receipt_obj = serde_json::json!({
            "decl": clean_decl,
            "prefix_env_hash": srv_digest.prefix_env_hash,
            "stmt_hash": srv_digest.stmt_hash,
            "proof_hash": srv_digest.proof_hash,
            "verified_at": now
        });
        if let Some(ref kth) = attested_kth {
            receipt_obj["kernel_type_hash"] = serde_json::Value::String(kth.clone());
        }
        let receipt = context_bound_receipt(receipt_obj, item_ctx)?;
        publish_items.push((
            bound_key.clone(),
            clean_decl.to_string(),
            receipt,
            per_shard_ms,
        ));
    }

    Ok((
        CheckShardsBatchResponse {
            ok: true,
            verified_count: uncached_count,
            cache_hits,
            elapsed_ms,
            exit_code: 0,
            stdout,
            stderr,
            error: None,
            verified_decl_types,
        },
        Some((
            toolchain.to_string(),
            trust_domain.to_string(),
            publish_items,
        )),
        hit_keys,
    ))
}

/// The fallback compile's LEAN_PATH: the anchored request path with the toolchain's own
/// `lib/lean` dir appended, unless an entry already names it or the toolchain has none.
/// The appended dir is an entry like any other, so it takes the shared hard arm
/// (`checked_lean_path_entry`): a `:` in its text would split the joined value at a
/// boundary nobody wrote, so it is refused with the dir named. Not resolved first: this
/// path joins the SPELLED dir, so the spelled text is what must pass.
fn append_toolchain_lean_path(full_lean_path: String, lean_bin: &Path) -> Result<String> {
    let Some(tc_lib_lean) = lean_bin
        .parent()
        .and_then(|b| b.parent())
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|p| p.exists())
    else {
        return Ok(full_lean_path);
    };
    // `None` is an empty conversion, which a joined `lib/lean` never is; total anyway.
    let Some(tc_lib_str) = crate::module_builder::checked_lean_path_entry(&tc_lib_lean)? else {
        return Ok(full_lean_path);
    };
    if crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(&full_lean_path))
        .any(|e| e == tc_lib_lean)
    {
        return Ok(full_lean_path);
    }
    Ok(format!("{}:{}", full_lean_path, tc_lib_str))
}

#[cfg(test)]
mod toolchain_lean_path_tests {
    use super::append_toolchain_lean_path;
    use std::fs;
    use std::path::{Path, PathBuf};

    /// A fake toolchain at `root/<name>`: a placeholder `bin/lean` (never run) and an
    /// existing `lib/lean` dir, which is all the append derives from the compiler path.
    fn fake_toolchain(root: &Path, name: &str) -> PathBuf {
        let tc = root.join(name);
        fs::create_dir_all(tc.join("bin")).unwrap();
        fs::create_dir_all(tc.join("lib/lean")).unwrap();
        fs::write(tc.join("bin/lean"), b"").unwrap();
        tc.join("bin/lean")
    }

    /// The appended toolchain dir passes the entry rule like every other entry: a `:` in
    /// its text is refused with the dir named instead of splitting the joined LEAN_PATH.
    #[test]
    fn toolchain_dir_with_a_separator_is_refused_not_appended() {
        let root = std::env::temp_dir().join(format!(
            "turbo_srv_tc_sep_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let head = "/req/lib".to_string();
        // Control: a separator-free toolchain dir is appended once, and not again when an
        // entry already names it.
        let ok_bin = fake_toolchain(&root, "tc_ok");
        let ok_dir = root.join("tc_ok/lib/lean");
        let joined = format!("{head}:{}", ok_dir.display());
        assert_eq!(append_toolchain_lean_path(head.clone(), &ok_bin).unwrap(), joined);
        assert_eq!(append_toolchain_lean_path(joined.clone(), &ok_bin).unwrap(), joined);
        let bad_bin = fake_toolchain(&root, "tc:sep");
        let bad_dir = root.join("tc:sep/lib/lean").display().to_string();
        let err = append_toolchain_lean_path(head.clone(), &bad_bin)
            .expect_err("a `:`-carrying toolchain dir was appended to LEAN_PATH");
        let msg = format!("{err:#}");
        let needle = crate::module_builder::LakeEnvEntryError::Separator(':')
            .describe(&bad_dir, "LEAN_PATH");
        assert!(
            msg.contains(&needle) && msg.contains(&format!("`{bad_dir}` cannot be a LEAN_PATH entry")),
            "{msg}"
        );
        let _ = fs::remove_dir_all(&root);
    }
}

#[cfg(test)]
pub(crate) fn execute_fastcheck_payload(
    store: &TurboStore,
    req: &FastCheckHttpRequest,
) -> Result<serde_json::Value> {
    let (metrics, deferred) = execute_fastcheck_payload_deferred(store, req)?;
    if let Some((staging, cgen_src, pop_root, bin_key)) = deferred {
        try_populate_cached_bin_from_shared(&staging, &cgen_src, &pop_root, &bin_key)?;
    }
    Ok(metrics)
}

#[allow(clippy::type_complexity)]
fn execute_fastcheck_payload_deferred(
    store: &TurboStore,
    req: &FastCheckHttpRequest,
) -> Result<(
    serde_json::Value,
    Option<(std::path::PathBuf, String, std::path::PathBuf, String)>,
)> {
    let t0 = std::time::Instant::now();
    if !req.local_path.is_empty() {
        anyhow::bail!("local_path is forbidden on HTTP /fast-check");
    }
    if !req.precomputed_bin_key.is_empty() {
        validate_precomputed_bin_key(&req.precomputed_bin_key)?;
    }
    if req.filename.contains('/')
        || req.filename.contains('\\')
        || req.filename.contains("..")
        || req.filename.contains('\0')
    {
        anyhow::bail!("Invalid filename in /fast-check");
    }
    let is_cu = req.gpu || req.filename.ends_with(".cu");
    let staging = store.fast_staging_dir();
    let _ = crate::db::open_store_subdir_fd(&store.root, "fastcheck_bins", true)?;
    let pid = std::process::id();
    let ts = next_tmp_id();

    if is_cu {
        crate::shm_cache::ensure_private_dir_all(&staging)?;
        let expected_bin_key = compute_fastcheck_binary_key(true, &req.source);
        if !req.precomputed_bin_key.is_empty() && req.precomputed_bin_key != expected_bin_key {
            anyhow::bail!("precomputed_bin_key mismatch against server-computed CUDA source key");
        }
        let bin_key = expected_bin_key;
        validate_precomputed_bin_key(&bin_key)?;
        let compile_cache_hit = crate::pack::probe_store_fastcheck_bin_hit(&store.root, &bin_key)?;

        if !compile_cache_hit {
            let nvcc_bin = if Path::new("/usr/local/cuda/bin/nvcc").exists() {
                "/usr/local/cuda/bin/nvcc"
            } else {
                "nvcc"
            };
            let tmp_cu = crate::shm_cache::StagedTempFile::write(
                staging.join(format!("http_fc_{}_{}.cu", pid, ts)),
                &req.source,
            )?;
            let tmp_bin = crate::shm_cache::StagedTempFile::reserve(
                staging.join(format!("http_fc_{}_{}.bin", pid, ts)),
            )?;

            let mut nvcc_cmd = Command::new(nvcc_bin);
            crate::module_builder::scrub_untrusted_env(&mut nvcc_cmd);
            let compile_out = nvcc_cmd
                .arg("-O3")
                .arg("-arch=native")
                .arg(&tmp_cu)
                .arg("-lcuda")
                .arg("-o")
                .arg(&tmp_bin)
                .output()
                .with_context(|| format!("Failed to execute `{}`", nvcc_bin))?;
            drop(tmp_cu);
            if !compile_out.status.success() {
                let stderr = String::from_utf8_lossy(&compile_out.stderr);
                let stdout = String::from_utf8_lossy(&compile_out.stdout);
                anyhow::bail!("`nvcc -O3` failed:\n{}\n{}", stdout, stderr);
            }
            crate::pack::install_store_fastcheck_bin(&store.root, &bin_key, &tmp_bin)?;
            drop(tmp_bin);
        }

        let cached_bin = store.root.join("fastcheck_bins").join(&bin_key);
        crate::db::open_store_regular_nofollow(&store.root, &cached_bin)?;
        let run_t0 = std::time::Instant::now();
        let mut run_cmd = Command::new(&cached_bin);
        crate::module_builder::scrub_untrusted_env(&mut run_cmd);
        let out = run_cmd
            .env("CUDA_MODULE_LOADING", "LAZY")
            .output()
            .context("Failed to execute compiled CUDA fast-check binary")?;
        let exec_ms = run_t0.elapsed().as_millis();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        if !out.status.success() {
            anyhow::bail!("CUDA fast-check binary failed:\n{}\n{}", stdout, stderr);
        }

        let mut metrics = crate::parse_gpu_fastcheck_output(
            &stdout,
            exec_ms,
            t0.elapsed().as_millis(),
            Some("http_server"),
        );
        metrics["mode"] = serde_json::json!("http_remote_gpu_cuda");
        metrics["server_arch"] = serde_json::json!(std::env::consts::ARCH);
        metrics["compile_cache_hit"] = serde_json::json!(compile_cache_hit);
        metrics["binary_cache_key"] = serde_json::json!(bin_key);
        Ok((metrics, None))
    } else {
        let has_main = req
            .has_main
            .unwrap_or_else(|| req.source.contains("def main"));
        let expected_bin_key = if has_main {
            compute_fastcheck_binary_key(false, &req.source)
        } else {
            compute_fastcheck_binary_key_parts(false, &req.source, FASTCHECK_NO_MAIN_SUFFIX)
        };
        if !req.precomputed_bin_key.is_empty() && req.precomputed_bin_key != expected_bin_key {
            anyhow::bail!("precomputed_bin_key mismatch against server-computed Lean source key");
        }
        let bin_key = expected_bin_key;
        validate_precomputed_bin_key(&bin_key)?;
        let compile_cache_hit = crate::pack::probe_store_fastcheck_bin_hit(&store.root, &bin_key)?;
        let mut deferred_pop = None;

        if !compile_cache_hit {
            if !has_main {
                use std::os::unix::io::AsRawFd;
                let shared_bin = shared_fastcheck_cgen_path(&staging, FASTCHECK_PRELUDE_HARNESS);
                let shared_out = shared_bin.with_extension("out");
                if let (Ok(sfd), Some(bl), Some(ol)) = (
                    crate::pack::open_shared_bins_fd(&staging, false),
                    shared_bin.file_name().and_then(|s| s.to_str()),
                    shared_out.file_name().and_then(|s| s.to_str()),
                ) {
                    if crate::db::c_store_leaf(bl).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)).is_ok() {
                        ensure_shared_fastcheck_out(&shared_bin);
                    }
                    if crate::db::c_store_leaf(bl).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)).is_ok() {
                        let run_t0 = std::time::Instant::now();
                        if let Ok((mut of, _)) = crate::db::c_store_leaf(ol).and_then(|c| crate::db::open_regular_at_nofollow(sfd.as_raw_fd(), &c)) {
                            let mut cached_text = String::new();
                            if std::io::Read::read_to_string(&mut of, &mut cached_text).is_ok() {
                                if let Some((status_ok, body)) = is_valid_cached_fastcheck_out(&cached_text, true) {
                                    let exec_us = run_t0.elapsed().as_micros().max(1);
                                    deferred_pop = Some((staging, FASTCHECK_PRELUDE_HARNESS.to_string(), store.root.clone(), bin_key.clone()));
                                    return Ok((
                                        serde_json::json!({
                                            "status": if status_ok { "ok" } else { "execution_failed" },
                                            "ok": status_ok,
                                            "mode": "http_remote_cpu_perceus",
                                            "server_arch": std::env::consts::ARCH,
                                            "compile_cache_hit": false,
                                            "binary_cache_key": bin_key,
                                            "exec_us": exec_us,
                                            "total_ms": t0.elapsed().as_millis(),
                                            "lean_native_certified": false,
                                            "certification": "unavailable",
                                            "output": body.trim()
                                        }),
                                        deferred_pop,
                                    ));
                                }
                            }
                        }
                    }
                }
            }

            crate::shm_cache::ensure_private_dir_all(&staging)?;
            let raw_source = req.source.clone();
            let src_text = if has_main {
                raw_source.clone()
            } else {
                format!("{}{}", raw_source, FASTCHECK_NO_MAIN_SUFFIX)
            };
            let cgen_fast_src = if !has_main {
                Some(FASTCHECK_PRELUDE_HARNESS.to_string())
            } else if !raw_source.contains("import ") && !raw_source.contains("prelude") {
                Some(format!("prelude\nimport Init.System.IO\n{}", raw_source))
            } else {
                None
            };

            let shared_populated = match cgen_fast_src.as_deref() {
                Some(s) => try_populate_cached_bin_from_shared(&staging, s, &store.root, &bin_key)?,
                None => false,
            } || try_populate_cached_bin_from_shared(&staging, &src_text, &store.root, &bin_key)?;

            if !shared_populated {
                let tmp_lean = crate::shm_cache::StagedTempFile::reserve(
                    staging.join(format!("http_fc_{}_{}.lean", pid, ts)),
                )?;
                let tmp_c = crate::shm_cache::StagedTempFile::reserve(
                    staging.join(format!("http_fc_{}_{}.c", pid, ts)),
                )?;
                let tmp_bin = crate::shm_cache::StagedTempFile::reserve(
                    staging.join(format!("http_fc_{}_{}.bin", pid, ts)),
                )?;

                let (env_vars, lean_bin) =
                    resolve_server_lean_env_and_bin(store, "leanprover/lean4:v4.36.0", "")?;

                let mut out1_ok = false;
                if let Some(ref fast_src) = cgen_fast_src {
                    tmp_lean.overwrite(fast_src.as_bytes())?;
                    let mut c1 = Command::new(&lean_bin);
                    crate::module_builder::scrub_untrusted_env(&mut c1);
                    if let Ok(o) = c1
                        .arg(format!("--root={}", staging.display()))
                        .arg("-c")
                        .arg(&tmp_c)
                        .arg(&tmp_lean)
                        .current_dir(&staging)
                        .envs(&env_vars)
                        .output()
                    {
                        out1_ok = o.status.success();
                    }
                }
                if !out1_ok {
                    tmp_lean.overwrite(src_text.as_bytes())?;
                    let mut c1 = Command::new(&lean_bin);
                    crate::module_builder::scrub_untrusted_env(&mut c1);
                    let out1 = c1
                        .arg(format!("--root={}", staging.display()))
                        .arg("-c")
                        .arg(&tmp_c)
                        .arg(&tmp_lean)
                        .current_dir(&staging)
                        .envs(&env_vars)
                        .output()
                        .context("Failed to compile Lean to C via `lean -c`")?;
                    if !out1.status.success() {
                        drop(tmp_lean);
                        anyhow::bail!(
                            "`lean -c` failed on HTTP fast-check payload:\n{}\n{}",
                            String::from_utf8_lossy(&out1.stdout),
                            String::from_utf8_lossy(&out1.stderr)
                        );
                    }
                }
                drop(tmp_lean);

                let out2 =
                    compile_fastcheck_c_to_bin(&lean_bin, &tmp_c, &tmp_bin, &staging, &env_vars)?;
                drop(tmp_c);
                if !out2.status.success() {
                    anyhow::bail!(
                        "`leanc -O3` failed on HTTP fast-check payload:\n{}\n{}",
                        String::from_utf8_lossy(&out2.stdout),
                        String::from_utf8_lossy(&out2.stderr)
                    );
                }
                if out1_ok {
                    if let Some(ref fast_src) = cgen_fast_src {
                        save_compiled_bin_to_shared(&staging, fast_src, &tmp_bin);
                    }
                } else {
                    save_compiled_bin_to_shared(&staging, &src_text, &tmp_bin);
                }
                crate::pack::install_store_fastcheck_bin(&store.root, &bin_key, &tmp_bin)?;
                drop(tmp_bin);
            }
        }

        let (status_ok, stdout, exec_us) = run_or_read_cached_fastcheck_bin(&store.root, &bin_key)?;

        Ok((
            serde_json::json!({
                "status": if status_ok { "ok" } else { "execution_failed" },
                "ok": status_ok,
                "mode": "http_remote_cpu_perceus",
                "server_arch": std::env::consts::ARCH,
                "compile_cache_hit": compile_cache_hit,
                "binary_cache_key": bin_key,
                "exec_us": exec_us,
                "total_ms": t0.elapsed().as_millis(),
                "lean_native_certified": false,
                "certification": "unavailable",
                "output": stdout.trim()
            }),
            deferred_pop,
        ))
    }
}

fn write_pack_response(stream: &mut impl Write, status: u16, body: &[u8]) -> Result<()> {
    use sha2::{Digest, Sha256};
    let sha_hex = encode_hex_bytes(&Sha256::digest(body));
    let extra = format!("X-Turbo-Pack-Sha256: {}\r\n", sha_hex);
    write_http_response_with_headers(stream, status, "application/octet-stream", &extra, body)
}

/// C2-e: open the daemon's store for one request with the bounded busy retry. On failure,
/// answer `503` with `code: STORE_UNAVAILABLE_CODE` instead of dropping the connection, which
/// clients would take for an expired daemon and SIGTERM, killing it for every agent.
pub(crate) fn open_request_store(
    stream: &mut impl Write,
    store_root: Option<&Path>,
) -> Option<TurboStore> {
    match crate::zygote::open_store_with_retry(store_root) {
        Ok(store) => Some(store),
        Err(error) => {
            let body = serde_json::json!({
                "ok": false,
                "status": "error",
                "code": crate::zygote::STORE_UNAVAILABLE_CODE,
                "error": format!("daemon store unavailable: {error:#}"),
            });
            let _ = write_json_response(stream, 503, &body);
            None
        }
    }
}

fn write_json_response(
    stream: &mut impl Write,
    status: u16,
    value: &impl serde::Serialize,
) -> Result<()> {
    let body = serde_json::to_vec(value)?;
    write_http_response(stream, status, "application/json", &body)
}

/// Logs the error from a cache write made after a successful check.
///
/// The receipt publish and the hit-count update are bookkeeping for later requests, so a failure
/// must not change the response. It is logged because nothing else shows it: a dropped receipt
/// only turns the next request into a cache miss.
fn log_deferred_store_error(what: &str, result: Result<()>) {
    if let Err(error) = result {
        // Format the full line before writing so pipe readers observe a single atomic `write(2)`
        // (up to PIPE_BUF) rather than unbuffered format fragments.
        let line = format!("{what} failed: {error:#}\n");
        let mut stderr = std::io::stderr().lock();
        let _ = stderr.write_all(line.as_bytes());
        let _ = stderr.flush();
    }
}

fn write_http_response(
    stream: &mut impl Write,
    status: u16,
    content_type: &str,
    body: &[u8],
) -> Result<()> {
    write_http_response_with_headers(stream, status, content_type, "", body)
}

fn write_http_response_with_headers(
    stream: &mut impl Write,
    status: u16,
    content_type: &str,
    extra_headers: &str,
    body: &[u8],
) -> Result<()> {
    let payload = LOCAL_REPLY.with(|slot| -> Result<_> {
        if slot.borrow().is_some() && body.len() >= 64 * 1024 {
            let payload = crate::zygote::LocalPayload::create(body)?;
            let tag = payload.tag();
            *slot.borrow_mut() = Some(Some(payload));
            Ok(Some(tag))
        } else { Ok(None) }
    })?;
    let shared_header = payload.as_ref().map(|tag| format!("X-Turbo-Shm: {tag}\r\n{extra_headers}"));
    let extra_headers = shared_header.as_deref().unwrap_or(extra_headers);
    let body = if payload.is_some() { &[][..] } else { body };
    let status_text = match status {
        200 => "OK",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        413 => "Payload Too Large",
        431 => "Request Header Fields Too Large",
        500 => "Internal Server Error",
        503 => "Service Unavailable",
        _ => "Internal Server Error",
    };
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\n{}Connection: close\r\n\r\n",
        status,
        status_text,
        content_type,
        body.len(),
        extra_headers
    );
    if body.len() <= 16384 {
        let mut buf = Vec::with_capacity(header.len() + body.len());
        buf.extend_from_slice(header.as_bytes());
        buf.extend_from_slice(body);
        stream.write_all(&buf)?;
    } else {
        stream.write_all(header.as_bytes())?;
        stream.write_all(body)?;
    }
    stream.flush()?;
    Ok(())
}

#[cfg(test)]
mod bind_auth_tests {
    use super::*;

    #[test]
    fn unopenable_store_answers_structured_503_instead_of_dropping_the_connection() {
        let dir = std::env::temp_dir().join(format!(
            "turbo_store_503_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let blocker = dir.join("not-a-dir");
        fs::write(&blocker, b"x").unwrap();
        let mut out = Vec::new();
        assert!(open_request_store(&mut out, Some(&blocker.join("store"))).is_none());
        let text = String::from_utf8(out).unwrap();
        assert!(text.starts_with("HTTP/1.1 503 "), "{text}");
        let body: serde_json::Value =
            serde_json::from_str(text.split("\r\n\r\n").nth(1).unwrap()).unwrap();
        assert_eq!(body["ok"], false);
        assert_eq!(body["code"], crate::zygote::STORE_UNAVAILABLE_CODE);
        assert!(body["error"].as_str().unwrap().contains("daemon store unavailable"));
        // A good store root still opens (through the busy retry) and writes nothing.
        let mut out = Vec::new();
        assert!(open_request_store(&mut out, Some(&dir.join("store"))).is_some());
        assert!(out.is_empty());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn eval_identity_mismatch_body_includes_both_identities() {
        let body = eval_identity_mismatch_body("pre-resolved-identity", "executed-identity");
        assert_eq!(body["ok"], serde_json::json!(false));
        assert_eq!(body["error"], "eval execution identity changed");
        assert_eq!(body["expected_identity"], "pre-resolved-identity");
        assert_eq!(body["actual_identity"], "executed-identity");
    }

    type BatchPublication = (String, String, Vec<(String, String, Vec<u8>, i64)>);

    fn publish_batch(
        store: &mut TurboStore,
        publication: Option<BatchPublication>,
    ) -> (String, String) {
        let (tc, domain, entries) = publication.expect("verified batch must publish");
        store
            .batch_publish_theorem_shards(&tc, &domain, &entries)
            .expect("publish");
        (tc, domain)
    }

    /// The repo's pinned toolchain (`lean/lean-toolchain`), so fixtures that
    /// invoke `lean` directly compile with the same toolchain the pinned
    /// readers expect regardless of the host's elan default.
    fn repo_pinned_toolchain() -> String {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain");
        std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e))
            .trim()
            .to_string()
    }

    #[test]
    fn http_cache_identity_tracks_effective_options_single_and_batch() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("turbo_http_options_{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let source = "import Init\ntheorem http_options : 1 + 1 = 2 := by decide\n";
        let high = vec!["-DmaxHeartbeats=4000000".to_string()];
        let low = vec!["-DmaxHeartbeats=1".to_string()];
        let mut single = CheckShardHttpRequest {
            decl: "http_options".into(),
            shard_key: "same-single-key".into(),
            shard_source: source.into(),
            lean_args: high.clone(),
            ..Default::default()
        };
        let first = execute_check_shard_payload(&mut store, &single)?;
        assert_eq!(first["status"], "remote_theorem_verified");
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_cache_hit"
        );
        // A caller key that merely echoes the server's receipt namespace must miss.
        let single_key = single.shard_key.clone();
        single.shard_key = server_receipt_key(&single_key);
        single.lean_args.clear();
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_verified"
        );
        single.shard_key = single_key;
        single.lean_args = low.clone();
        if let Ok(result) = execute_check_shard_payload(&mut store, &single) {
            assert_eq!(result["status"], "remote_theorem_verified");
        }
        single.lean_args = vec!["--json".into()];
        assert!(execute_check_shard_payload(&mut store, &single).is_err());

        let mut batch = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "same-batch-key".into(),
                decl_name: "http_options".into(),
                ..Default::default()
            }],
            coalesced_shard_source: source.into(),
            lean_args: high.clone(),
            ..Default::default()
        };
        let (first, publication, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(first.ok && first.verified_count == 1 && hits.is_empty());
        let (tc, domain) = publish_batch(&mut store, publication);
        let (warm, _, _) = execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert_eq!(warm.cache_hits, 1);
        let batch_key = batch.items[0].shard_key.clone();
        batch.items[0].shard_key = server_receipt_key(&batch_key);
        batch.lean_args.clear();
        let (alias, publication, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(alias.ok && alias.cache_hits == 0 && alias.verified_count == 1);
        assert!(publication.is_some() && hits.is_empty());

        // A legacy receipt under a raw caller key must not be served or pruned.
        let legacy_key = "legacy-option-hit".to_string();
        store.batch_publish_theorem_shards(
            &tc,
            &domain,
            &[(
                legacy_key.clone(),
                "http_options_second".into(),
                br#"{"decl":"http_options_second"}"#.to_vec(),
                1,
            )],
        )?;
        batch.items.push(crate::pack::CheckShardBatchItem {
            shard_key: legacy_key,
            decl_name: "http_options_second".into(),
            ..Default::default()
        });
        batch
            .coalesced_shard_source
            .push_str("theorem http_options_second : True := by trivial\n");
        let (partial_alias, publication, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(
            partial_alias.ok && partial_alias.cache_hits == 0 && partial_alias.verified_count == 2
        );
        assert!(hits.is_empty());
        let (_, _, entries) = publication.unwrap();
        assert_eq!(entries.len(), 2);
        batch.items.pop();
        batch.coalesced_shard_source = source.into();
        batch.items[0].shard_key = batch_key;
        batch.lean_args = low;
        let (second, _, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert_eq!(second.cache_hits, 0);
        assert!(hits.is_empty());
        // Partial hit: only the entry verified under the requested options may be pruned.
        batch.lean_args = high;
        batch.items.push(crate::pack::CheckShardBatchItem {
            shard_key: "batch-missing-key".into(),
            decl_name: "http_options_second".into(),
            ..Default::default()
        });
        batch
            .coalesced_shard_source
            .push_str("theorem http_options_second : True := by trivial\n");
        let (partial, publication, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(partial.ok && partial.cache_hits == 1 && partial.verified_count == 1);
        assert_eq!(hits.len(), 1);
        let (_, _, entries) = publication.unwrap();
        assert_eq!(entries.len(), 1);
        batch.lean_args = vec!["--plugin=unsafe.so".into()];
        assert!(execute_check_shards_batch_payload_deferred(&mut store, &batch, None).is_err());
        assert_eq!(server_receipt_key("legacy-key"), "srv-v9:legacy-key");
        let _ = entries;
        let _ = std::fs::remove_dir_all(dir);
        Ok(())
    }

    /// Upgrade path: receipts a pre-replay host published for a `forge_bad` shard (an elaborator
    /// that adds `bad : False` under `debug.skipKernelTC`, invisible to source hygiene) — at the
    /// legacy unbound key and at the `http-shard-options-v1` key — are not cache hits; the shard
    /// is re-verified, the kernel replay rejects it, and nothing is certified.
    #[test]
    fn pre_replay_http_receipts_are_rejected_after_upgrade() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("turbo_http_replay_{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let source = "import Lean\nopen Lean Elab Command\nelab \"forge_bad\" : command => do\n  let k := Name.mkStr (Name.mkStr .anonymous \"debug\") (\"skip\" ++ \"KernelTC\")\n  withScope (fun sc => { sc with opts := sc.opts.setBool k true }) do\n    liftCoreM <| addDecl <| .thmDecl {\n      name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\nforge_bad\ntheorem uses_bad : False := bad\n";
        crate::splitter::reject_checking_weakening(source)?;
        let v1_key = |key: &str| {
            let mut h = blake3::Hasher::new();
            h.update(b"http-shard-options-v1:");
            h.update(&(key.len() as u64).to_le_bytes());
            h.update(key.as_bytes());
            h.update(b"");
            h.finalize().to_hex().to_string()
        };
        // Exactly what main before this PR published: options-bound, no replay provenance.
        let stale = br#"{"decl":"uses_bad","prefix_env_hash":"","stmt_hash":"","proof_hash":"","verified_at":1,"lean_args_digest":""}"#;
        let mut planted = Vec::new();
        for key in ["forge-single", "forge-batch"] {
            planted.push((key.to_string(), "uses_bad".to_string(), stale.to_vec(), 1));
            planted.push((v1_key(key), "uses_bad".to_string(), stale.to_vec(), 1));
        }
        store.batch_publish_theorem_shards("leanprover/lean4:v4.36.0", "trusted", &planted)?;
        let single = CheckShardHttpRequest {
            decl: "uses_bad".into(),
            shard_key: "forge-single".into(),
            shard_source: source.into(),
            toolchain: "leanprover/lean4:v4.36.0".into(),
            ..Default::default()
        };
        match execute_check_shard_payload(&mut store, &single) {
            Ok(reply) => panic!("pre-replay receipt certified forge_bad: {reply}"),
            Err(e) => assert!(format!("{e:#}").contains("bad"), "{e:#}"),
        }
        let batch = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "forge-batch".into(),
                decl_name: "uses_bad".into(),
                ..Default::default()
            }],
            coalesced_shard_source: source.into(),
            toolchain: "leanprover/lean4:v4.36.0".into(),
            ..Default::default()
        };
        let (reply, publication, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(
            !reply.ok && reply.cache_hits == 0 && publication.is_none() && hits.is_empty(),
            "pre-replay batch receipt certified forge_bad: {reply:?}"
        );
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn http_receipts_require_known_context_provenance() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_http_receipts_{}",
            crate::pack::next_tmp_id()
        ));
        let mut store = TurboStore::open(Some(&dir))?;
        let matching = HttpShardReceiptContext {
            lean_args_digest: "digest".into(),
            allowed_axioms: vec!["propext".into()],
            target_context: vec!["_root_.t".into()],
            target_content_digests: vec!["_root_.t||pre|stmt|prf".into()],
            toolchain_policy: "tc#policy".into(),
            import_context: "lp|Init|dig".into(),
        };
        let mut other = matching.clone();
        other.lean_args_digest.clear();
        let mut mutated_content = matching.clone();
        mutated_content.target_content_digests = vec!["_root_.t||pre|stmt_false|prf".into()];
        let v4_receipt = serde_json::json!({
            "receipt_schema": "srv-v4",
            "lean_args_digest": matching.lean_args_digest,
            "allowed_axioms": matching.allowed_axioms,
            "target_context": matching.target_context,
            "toolchain_policy": matching.toolchain_policy,
            "import_context": matching.import_context
        });
        let v5_receipt = serde_json::json!({
            "receipt_schema": "srv-v5",
            "lean_args_digest": matching.lean_args_digest,
            "allowed_axioms": matching.allowed_axioms,
            "target_context": matching.target_context,
            "target_content_digests": matching.target_content_digests,
            "toolchain_policy": matching.toolchain_policy,
            "import_context": matching.import_context
        });
        let v6_receipt = serde_json::json!({
            "receipt_schema": "srv-v6",
            "lean_args_digest": matching.lean_args_digest,
            "allowed_axioms": matching.allowed_axioms,
            "target_context": matching.target_context,
            "target_content_digests": matching.target_content_digests,
            "toolchain_policy": matching.toolchain_policy,
            "import_context": matching.import_context
        });
        let v7_receipt = serde_json::json!({
            "receipt_schema": "srv-v7",
            "lean_args_digest": matching.lean_args_digest,
            "allowed_axioms": matching.allowed_axioms,
            "target_context": matching.target_context,
            "target_content_digests": matching.target_content_digests,
            "toolchain_policy": matching.toolchain_policy,
            "import_context": matching.import_context
        });
        let v8_receipt = serde_json::json!({
            "receipt_schema": "srv-v8",
            "lean_args_digest": matching.lean_args_digest,
            "allowed_axioms": matching.allowed_axioms,
            "target_context": matching.target_context,
            "target_content_digests": matching.target_content_digests,
            "toolchain_policy": matching.toolchain_policy,
            "import_context": matching.import_context
        });
        let mut stale_scanner = serde_json::from_slice::<serde_json::Value>(
            &context_bound_receipt(serde_json::json!({}), &matching)?,
        )?;
        stale_scanner["scanner_version"] = crate::zygote::ZYGOTE_SCANNER_VERSION
            .saturating_sub(1)
            .into();
        let entries = [
            ("legacy", br#"{"decl":"unknown-context"}"#.to_vec()),
            (
                "pre-replay",
                br#"{"decl":"d","lean_args_digest":"","scanner_version":1}"#.to_vec(),
            ),
            (
                "pre-replay-options",
                br#"{"decl":"d","lean_args_digest":"digest"}"#.to_vec(),
            ),
            ("srv_v4", serde_json::to_vec(&v4_receipt)?),
            ("srv_v5", serde_json::to_vec(&v5_receipt)?),
            ("srv_v6", serde_json::to_vec(&v6_receipt)?),
            ("srv_v7", serde_json::to_vec(&v7_receipt)?),
            ("srv_v8", serde_json::to_vec(&v8_receipt)?),
            ("stale_scanner", serde_json::to_vec(&stale_scanner)?),
            (
                "matching",
                context_bound_receipt(serde_json::json!({}), &matching)?,
            ),
            (
                "other",
                context_bound_receipt(serde_json::json!({}), &other)?,
            ),
            (
                "mutated_content",
                context_bound_receipt(serde_json::json!({}), &mutated_content)?,
            ),
            ("malformed", b"not-json".to_vec()),
        ]
        .map(|(key, receipt)| (key.to_string(), key.to_string(), receipt, 1));
        store.batch_publish_theorem_shards("test", "trusted", &entries)?;
        let key_contexts: Vec<_> = entries
            .iter()
            .map(|e| (e.0.clone(), matching.clone()))
            .collect();
        let hits = context_matching_http_hits(&store, &key_contexts, "trusted")?;
        assert_eq!(hits.len(), 1);
        assert!(hits.contains_key("matching"));
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn http_cache_misses_when_axioms_targets_or_import_context_tighten() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("turbo_http_context_{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let proved = "import Init\ntheorem t1 : True := trivial\ntheorem t2 : True := sorry\n";
        let mut single = CheckShardHttpRequest {
            decl: "__batch__".into(),
            shard_key: "axiom-target-key".into(),
            shard_source: proved.into(),
            targets: vec!["t1".into()],
            allowed_axioms: Some(vec!["myAx".into()]),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_verified"
        );
        single.allowed_axioms = Some(vec![]);
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_verified"
        );
        single.allowed_axioms = Some(vec!["myAx".into()]);
        single.targets = vec!["t1".into(), "t2".into()];
        assert!(execute_check_shard_payload(&mut store, &single).is_err());
        single.targets = vec!["t1".into()];
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_cache_hit"
        );
        single.targets = vec!["_root_.t1".into()];
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_cache_hit"
        );
        single.targets.clear();
        single.decl = "t1".into();
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_cache_hit"
        );

        let mut batch = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "batch-context-key".into(),
                decl_name: "t1".into(),
                ..Default::default()
            }],
            coalesced_shard_source: proved.into(),
            allowed_axioms: Some(vec!["myAx".into()]),
            ..Default::default()
        };
        let (first, publication, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(first.ok && first.cache_hits == 0);
        publish_batch(&mut store, publication);
        batch.allowed_axioms = Some(vec![]);
        let (tight, _, hits) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(tight.ok && tight.cache_hits == 0 && hits.is_empty());
        batch.allowed_axioms = Some(vec!["myAx".into()]);
        batch.items[0].decl_name = "t2".into();
        assert!(
            match execute_check_shards_batch_payload_deferred(&mut store, &batch, None) {
                Ok((sorry_target, _, _)) => !sorry_target.ok && sorry_target.cache_hits == 0,
                Err(_) => true,
            }
        );
        batch.items[0].decl_name = "_root_.t1".into();
        let (rooted, _, _) = execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(rooted.ok && rooted.cache_hits == 1);

        let mut path_req = CheckShardHttpRequest {
            decl: "t1".into(),
            shard_key: "path-key".into(),
            shard_source: "import Init\ntheorem t1 : True := trivial\n".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &path_req)?["status"],
            "remote_theorem_verified"
        );
        path_req.lean_path = std::env::temp_dir().display().to_string();
        assert_eq!(
            execute_check_shard_payload(&mut store, &path_req)?["status"],
            "remote_theorem_verified"
        );
        let real_ax_src = "import Init\naxiom myAx : True\ntheorem ax_thm : True := myAx\n";
        let mut single_ax = CheckShardHttpRequest {
            decl: "ax_thm".into(),
            shard_key: "real-axiom-key".into(),
            shard_source: real_ax_src.into(),
            allowed_axioms: Some(vec!["myAx".into()]),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_ax)?["status"],
            "remote_theorem_verified"
        );
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_ax)?["status"],
            "remote_theorem_cache_hit"
        );
        single_ax.allowed_axioms = Some(vec![]);
        assert!(execute_check_shard_payload(&mut store, &single_ax).is_err());

        let mut batch_ax = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "real-batch-axiom-key".into(),
                decl_name: "ax_thm".into(),
                ..Default::default()
            }],
            coalesced_shard_source: real_ax_src.into(),
            allowed_axioms: Some(vec!["myAx".into()]),
            ..Default::default()
        };
        let (ax_ok, pub_ax, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None)?;
        assert!(ax_ok.ok && ax_ok.cache_hits == 0 && ax_ok.verified_count == 1);
        publish_batch(&mut store, pub_ax);
        let (ax_warm, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None)?;
        assert!(ax_warm.ok && ax_warm.cache_hits == 1);
        batch_ax.allowed_axioms = Some(vec![]);
        assert!(
            match execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None) {
                Ok((resp, _, _)) => !resp.ok && resp.cache_hits == 0,
                Err(_) => true,
            }
        );

        let lp_a = dir.join("lp_a");
        let lp_b = dir.join("lp_b");
        std::fs::create_dir_all(&lp_a)?;
        std::fs::create_dir_all(&lp_b)?;
        batch_ax.allowed_axioms = Some(vec!["myAx".into()]);
        batch_ax.lean_path = lp_a.display().to_string();
        let (lp_miss, pub_lp, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None)?;
        assert!(lp_miss.ok && lp_miss.cache_hits == 0);
        publish_batch(&mut store, pub_lp);
        batch_ax.lean_path = lp_b.display().to_string();
        let (lp_miss_b, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None)?;
        assert!(lp_miss_b.ok && lp_miss_b.cache_hits == 0);

        // Mutating an imported `.olean` in place on the SAME lean_path must miss warm cache.
        let dep_lean = lp_a.join("DepMod.lean");
        let dep_olean = lp_a.join("DepMod.olean");
        // Pin the fixture's direct `lean` invocation the same way the request
        // paths pin theirs: under an elan proxy with no ELAN_TOOLCHAIN set, a
        // bare `lean` resolves the host's default toolchain, and an olean
        // emitted by a newer default is refused by the pinned shard compile
        // below ("incompatible header").
        let repo_toolchain = repo_pinned_toolchain();
        let compile_dep = |body: &str| -> Result<()> {
            std::fs::write(&dep_lean, body)?;
            let mut dep_env: std::collections::HashMap<String, String> =
                std::env::vars().collect();
            set_elan_toolchain(&mut dep_env, &repo_toolchain);
            let status = std::process::Command::new("lean")
                .env_clear()
                .envs(&dep_env)
                .current_dir(&lp_a)
                .arg(&dep_lean)
                .arg("-o")
                .arg(&dep_olean)
                .status()?;
            assert!(status.success(), "lean failed to compile DepMod.lean");
            Ok(())
        };
        compile_dep("def depVal : Nat := 1\n")?;
        let dep_src = "import DepMod\ntheorem dep_thm : depVal = 1 := rfl\n";
        let single_dep = CheckShardHttpRequest {
            decl: "dep_thm".into(),
            shard_key: "same-dep-olean-key".into(),
            shard_source: dep_src.into(),
            lean_path: lp_a.display().to_string(),
            toolchain: repo_toolchain.clone(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_dep)?["status"],
            "remote_theorem_verified"
        );
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_dep)?["status"],
            "remote_theorem_cache_hit"
        );
        let batch_dep = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "same-batch-dep-olean-key".into(),
                decl_name: "dep_thm".into(),
                ..Default::default()
            }],
            coalesced_shard_source: dep_src.into(),
            lean_path: lp_a.display().to_string(),
            toolchain: repo_toolchain.clone(),
            ..Default::default()
        };
        let (dep_first, pub_dep, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_dep, None)?;
        assert!(dep_first.ok && dep_first.cache_hits == 0);
        publish_batch(&mut store, pub_dep);
        let (dep_warm, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_dep, None)?;
        assert!(dep_warm.ok && dep_warm.cache_hits == 1);
        compile_dep("def depVal : Nat := 2\n")?;
        assert!(execute_check_shard_payload(&mut store, &single_dep).is_err());
        assert!(
            match execute_check_shards_batch_payload_deferred(&mut store, &batch_dep, None) {
                Ok((resp, _, _)) => !resp.ok && resp.cache_hits == 0,
                Err(_) => true,
            }
        );

        batch_ax.toolchain = "leanprover/lean4:v0.0.0-nonexistent".into();
        assert!(execute_check_shards_batch_payload_deferred(&mut store, &batch_ax, None).is_err());
        single_ax.allowed_axioms = Some(vec!["myAx".into()]);
        single_ax.toolchain = "leanprover/lean4:v0.0.0-nonexistent".into();
        assert!(execute_check_shard_payload(&mut store, &single_ax).is_err());
        let _ = std::fs::remove_dir_all(dir);
        Ok(())
    }

    #[test]
    fn http_target_canonicalization_rejects_namespace_aliasing_and_ambiguity() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_http_target_canon_{}",
            crate::pack::next_tmp_id()
        ));
        let mut store = TurboStore::open(Some(&dir))?;

        let ns_only = "import Init\nnamespace Foo\ntheorem t : True := trivial\nend Foo\n";
        let sorry_root_with_ns =
            "import Init\ntheorem t : True := sorry\nnamespace Foo\ntheorem t : True := trivial\nend Foo\n";

        let batch_ns_bare = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-shared-key".into(),
                decl_name: "t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: ns_only.into(),
            ..Default::default()
        };
        let (ns_res, ns_pub, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ns_bare, None)?;
        assert!(ns_res.ok && ns_res.verified_count == 1 && ns_res.cache_hits == 0);
        publish_batch(&mut store, ns_pub);

        let batch_ns_qual = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-shared-key".into(),
                decl_name: "_root_.Foo.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: ns_only.into(),
            ..Default::default()
        };
        let (ns_warm, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ns_qual, None)?;
        assert!(ns_warm.ok && ns_warm.cache_hits == 1);

        let batch_exact_root_on_ns = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-shared-key".into(),
                decl_name: "_root_.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: ns_only.into(),
            ..Default::default()
        };
        assert!(execute_check_shards_batch_payload_deferred(
            &mut store,
            &batch_exact_root_on_ns,
            None
        )
        .is_err());

        let batch_exact_root_sorry = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-shared-key".into(),
                decl_name: "_root_.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: sorry_root_with_ns.into(),
            ..Default::default()
        };
        assert!(execute_check_shards_batch_payload_deferred(
            &mut store,
            &batch_exact_root_sorry,
            None
        )
        .is_err());

        let single_exact_root_sorry = CheckShardHttpRequest {
            decl: "_root_.t".into(),
            shard_key: "ns-shared-key".into(),
            shard_source: sorry_root_with_ns.into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &single_exact_root_sorry).is_err());

        let single_ns_bare = CheckShardHttpRequest {
            decl: "t".into(),
            shard_key: "ns-single-to-batch-key".into(),
            shard_source: ns_only.into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_ns_bare)?["status"],
            "remote_theorem_verified"
        );
        let batch_attack = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-single-to-batch-key".into(),
                decl_name: "_root_.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: sorry_root_with_ns.into(),
            ..Default::default()
        };
        assert!(
            execute_check_shards_batch_payload_deferred(&mut store, &batch_attack, None).is_err()
        );
        let batch_ns_hit = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ns-single-to-batch-key".into(),
                decl_name: "Foo.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: ns_only.into(),
            ..Default::default()
        };
        let (ns_cross_hit, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_ns_hit, None)?;
        assert!(ns_cross_hit.ok && ns_cross_hit.cache_hits == 1);

        let ambig_single = CheckShardHttpRequest {
            decl: "t".into(),
            shard_key: "ambig-key".into(),
            shard_source: sorry_root_with_ns.into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &ambig_single).is_err());
        let ambig_batch = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "ambig-key".into(),
                decl_name: "t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: sorry_root_with_ns.into(),
            ..Default::default()
        };
        assert!(
            execute_check_shards_batch_payload_deferred(&mut store, &ambig_batch, None).is_err()
        );

        let ambig_ns_src = "import Init\nnamespace A\ntheorem t : True := trivial\nend A\nnamespace B\ntheorem t : True := sorry\nend B\n";
        let ambig_ns_single = CheckShardHttpRequest {
            decl: "t".into(),
            shard_key: "ambig-ns-key".into(),
            shard_source: ambig_ns_src.into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &ambig_ns_single).is_err());

        let root_only = "import Init\ntheorem t : True := trivial\n";
        let single_root = CheckShardHttpRequest {
            decl: "t".into(),
            shard_key: "interop-root-key".into(),
            shard_source: root_only.into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_root)?["status"],
            "remote_theorem_verified"
        );
        let batch_root = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "interop-root-key".into(),
                decl_name: "_root_.t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: root_only.into(),
            ..Default::default()
        };
        let (root_hit, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_root, None)?;
        assert!(root_hit.ok && root_hit.cache_hits == 1);

        let batch_to_single_req = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "interop-root-key-2".into(),
                decl_name: "t".into(),
                ..Default::default()
            }],
            coalesced_shard_source: root_only.into(),
            ..Default::default()
        };
        let (b2s_res, b2s_pub, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch_to_single_req, None)?;
        assert!(b2s_res.ok && b2s_res.verified_count == 1);
        publish_batch(&mut store, b2s_pub);
        let single_root_hit = CheckShardHttpRequest {
            decl: "_root_.t".into(),
            shard_key: "interop-root-key-2".into(),
            shard_source: root_only.into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single_root_hit)?["status"],
            "remote_theorem_cache_hit"
        );

        let _ = std::fs::remove_dir_all(dir);
        Ok(())
    }

    #[test]
    fn http_check_shard_rejects_contradictory_decl_and_targets_and_targetless_payloads(
    ) -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_http_decl_targets_{}",
            crate::pack::next_tmp_id()
        ));
        let mut store = TurboStore::open(Some(&dir))?;
        let mixed_src =
            "import Init\ntheorem bad : False := sorry\ntheorem good : True := trivial\n";

        let contradictory = CheckShardHttpRequest {
            decl: "bad".into(),
            targets: vec!["good".into()],
            shard_key: "target-discrepancy".into(),
            shard_source: mixed_src.into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &contradictory).is_err());

        let mut contradictory_daemon = contradictory.clone();
        contradictory_daemon.skip_cas_lock = true;
        assert!(execute_check_shard_payload(&mut store, &contradictory_daemon).is_err());

        let multi_vs_single = CheckShardHttpRequest {
            decl: "good".into(),
            targets: vec!["good".into(), "bad".into()],
            shard_key: "multi-discrepancy".into(),
            shard_source: mixed_src.into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &multi_vs_single).is_err());

        let targetless_daemon = CheckShardHttpRequest {
            decl: "__batch__".into(),
            shard_key: "targetless-daemon".into(),
            shard_source: "import Init\n#check Nat\n".into(),
            skip_cas_lock: true,
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &targetless_daemon).is_err());

        let ns_src = "import Init\nnamespace Ns\ntheorem good : True := trivial\nend Ns\n";
        let agree_req = CheckShardHttpRequest {
            decl: "good".into(),
            targets: vec!["_root_.Ns.good".into()],
            shard_key: "canonical-agree".into(),
            shard_source: ns_src.into(),
            ..Default::default()
        };
        let verified = execute_check_shard_payload(&mut store, &agree_req)?;
        assert_eq!(verified["status"], "remote_theorem_verified");
        assert_eq!(verified["decl"], "Ns.good");
        assert_eq!(
            verified["verified_targets"],
            serde_json::json!(["_root_.Ns.good"])
        );

        let hit = execute_check_shard_payload(&mut store, &agree_req)?;
        assert_eq!(hit["status"], "remote_theorem_cache_hit");
        assert_eq!(hit["decl"], "Ns.good");
        assert_eq!(
            hit["verified_targets"],
            serde_json::json!(["_root_.Ns.good"])
        );

        let _ = std::fs::remove_dir_all(dir);
        Ok(())
    }

    #[test]
    fn http_receipts_bind_server_computed_statement_proof_and_prefix_content() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_http_content_bind_{}",
            crate::pack::next_tmp_id()
        ));
        let mut store = TurboStore::open(Some(&dir))?;

        let mut single = CheckShardHttpRequest {
            decl: "t".into(),
            shard_key: "reused-caller-key".into(),
            shard_source: "import Init\ntheorem t : True := trivial\n".into(),
            prefix_env_hash: "forged-prefix".into(),
            stmt_hash: "forged-stmt".into(),
            proof_hash: "forged-proof".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_verified"
        );
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_cache_hit"
        );

        // Mutating statement to `False := by trivial` under the same `shard_key` must miss cache and fail.
        single.shard_source = "import Init\ntheorem t : False := by trivial\n".into();
        assert!(execute_check_shard_payload(&mut store, &single).is_err());

        // Mutating proof under the same `shard_key` must miss cache and re-elaborate.
        single.shard_source = "import Init\ntheorem t : True := by exact True.intro\n".into();
        assert_eq!(
            execute_check_shard_payload(&mut store, &single)?["status"],
            "remote_theorem_verified"
        );

        // Mutating prefix definition `def k` under the same `shard_key` must miss cache and fail.
        let mut pfx_req = CheckShardHttpRequest {
            decl: "t_pfx".into(),
            shard_key: "reused-prefix-key".into(),
            shard_source: "import Init\ndef k : Nat := 1\ntheorem t_pfx : k = 1 := rfl\n".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &pfx_req)?["status"],
            "remote_theorem_verified"
        );
        pfx_req.shard_source =
            "import Init\ndef k : Nat := 2\ntheorem t_pfx : k = 1 := rfl\n".into();
        assert!(execute_check_shard_payload(&mut store, &pfx_req).is_err());

        // Batch all-hit and partial-hit pruning must reject mutated statement/proof/sorry under reused keys.
        let batch_src_ok =
            "import Init\ntheorem b1 : True := trivial\ntheorem b2 : 1 + 1 = 2 := rfl\n";
        let batch = CheckShardsBatchRequest {
            items: vec![
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k1".into(),
                    decl_name: "b1".into(),
                    stmt_hash: "caller-fake-1".into(),
                    ..Default::default()
                },
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k2".into(),
                    decl_name: "b2".into(),
                    stmt_hash: "caller-fake-2".into(),
                    ..Default::default()
                },
            ],
            coalesced_shard_source: batch_src_ok.into(),
            ..Default::default()
        };
        let (first, pub1, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(first.ok && first.verified_count == 2 && first.cache_hits == 0);
        publish_batch(&mut store, pub1);
        let (warm, _, _) = execute_check_shards_batch_payload_deferred(&mut store, &batch, None)?;
        assert!(warm.ok && warm.cache_hits == 2);

        // All-hit sorry bypass attempt: mutating `b1` to `False := sorry` must NOT hit cache or bypass sorry gate.
        let mut batch_sorry = batch.clone();
        batch_sorry.coalesced_shard_source =
            "import Init\ntheorem b1 : False := sorry\ntheorem b2 : 1 + 1 = 2 := rfl\n".into();
        assert!(
            execute_check_shards_batch_payload_deferred(&mut store, &batch_sorry, None).is_err()
        );

        // Partial-hit pruning soundness: mutating `b1` to `False := sorry` while adding `b3 : False := b1`
        // must NOT treat `b1` as cached or stub it out to prove `b3 : False`.
        let partial_attack = CheckShardsBatchRequest {
            items: vec![
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k1".into(),
                    decl_name: "b1".into(),
                    ..Default::default()
                },
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k3".into(),
                    decl_name: "b3".into(),
                    ..Default::default()
                },
            ],
            coalesced_shard_source:
                "import Init\ntheorem b1 : False := sorry\ntheorem b3 : False := b1\n".into(),
            ..Default::default()
        };
        assert!(
            execute_check_shards_batch_payload_deferred(&mut store, &partial_attack, None).is_err()
        );

        let partial_false_proof = CheckShardsBatchRequest {
            items: vec![
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k1".into(),
                    decl_name: "b1".into(),
                    ..Default::default()
                },
                crate::pack::CheckShardBatchItem {
                    shard_key: "batch-k3".into(),
                    decl_name: "b3".into(),
                    ..Default::default()
                },
            ],
            coalesced_shard_source:
                "import Init\ntheorem b1 : False := by trivial\ntheorem b3 : False := b1\n".into(),
            ..Default::default()
        };
        if let Ok((resp, _, _)) =
            execute_check_shards_batch_payload_deferred(&mut store, &partial_false_proof, None)
        {
            assert!(!resp.ok && resp.cache_hits == 0);
        }

        // Unmapped `_turbo_verify_0_a_b` via HTTP must be rejected on both single and batch endpoints.
        let unmapped_http = CheckShardHttpRequest {
            decl: "_root_.a.b".into(),
            shard_key: "unmapped-http-key".into(),
            shard_source: "import Init\ntheorem _turbo_verify_0_a_b : True := trivial\n".into(),
            ..Default::default()
        };
        assert!(execute_check_shard_payload(&mut store, &unmapped_http).is_err());

        let unmapped_batch = CheckShardsBatchRequest {
            items: vec![crate::pack::CheckShardBatchItem {
                shard_key: "unmapped-batch-key".into(),
                decl_name: "_root_.a.b".into(),
                ..Default::default()
            }],
            coalesced_shard_source: "import Init\ntheorem _turbo_verify_0_a_b : True := trivial\n"
                .into(),
            ..Default::default()
        };
        assert!(
            execute_check_shards_batch_payload_deferred(&mut store, &unmapped_batch, None).is_err()
        );

        // Literal whitespace, char literal, and layout edits must miss warm cache across
        // single /check-shard, all-hit /check-shard-batch, and partial-hit /check-shard-batch.
        let mut lit_single = CheckShardHttpRequest {
            decl: "t_lit".into(),
            shard_key: "reused-lit-single-key".into(),
            shard_source: "import Init\ntheorem t_lit : \"a b\" = \"a b\" := rfl\n".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &lit_single)?["status"],
            "remote_theorem_verified"
        );
        assert_eq!(
            execute_check_shard_payload(&mut store, &lit_single)?["status"],
            "remote_theorem_cache_hit"
        );
        lit_single.shard_source = "import Init\ntheorem t_lit : \"a  b\" = \"a b\" := rfl\n".into();
        assert!(execute_check_shard_payload(&mut store, &lit_single).is_err());

        let mut char_single = CheckShardHttpRequest {
            decl: "t_char".into(),
            shard_key: "reused-char-single-key".into(),
            shard_source: "import Init\ntheorem t_char : ' ' = ' ' := rfl\n".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &char_single)?["status"],
            "remote_theorem_verified"
        );
        char_single.shard_source = "import Init\ntheorem t_char : '\t' = ' ' := rfl\n".into();
        assert!(execute_check_shard_payload(&mut store, &char_single).is_err());

        let mut layout_single = CheckShardHttpRequest {
            decl: "t_layout".into(),
            shard_key: "reused-layout-single-key".into(),
            shard_source: "import Init\ntheorem t_layout : True := by\n  skip\n  trivial\n".into(),
            ..Default::default()
        };
        assert_eq!(
            execute_check_shard_payload(&mut store, &layout_single)?["status"],
            "remote_theorem_verified"
        );
        layout_single.shard_source =
            "import Init\ntheorem t_layout : True := by skip trivial\n".into();
        assert!(execute_check_shard_payload(&mut store, &layout_single).is_err());

        let lit_batch_ok = CheckShardsBatchRequest {
            items: vec![
                crate::pack::CheckShardBatchItem {
                    shard_key: "lit-bk1".into(),
                    decl_name: "lb1".into(),
                    ..Default::default()
                },
                crate::pack::CheckShardBatchItem {
                    shard_key: "lit-bk2".into(),
                    decl_name: "lb2".into(),
                    ..Default::default()
                },
            ],
            coalesced_shard_source:
                "import Init\ntheorem lb1 : ' ' = ' ' := rfl\ntheorem lb2 : \"a b\" = \"a b\" := rfl\n"
                    .into(),
            ..Default::default()
        };
        let (lb_first, lb_pub, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &lit_batch_ok, None)?;
        assert!(lb_first.ok && lb_first.verified_count == 2 && lb_first.cache_hits == 0);
        publish_batch(&mut store, lb_pub);
        let (lb_warm, _, _) =
            execute_check_shards_batch_payload_deferred(&mut store, &lit_batch_ok, None)?;
        assert!(lb_warm.ok && lb_warm.cache_hits == 2);

        // All-hit batch: mutating string literal whitespace in `lb2` must miss cache and fail (`lb1` hits, `lb2` misses).
        let mut lit_batch_all_attack = lit_batch_ok.clone();
        lit_batch_all_attack.coalesced_shard_source =
            "import Init\ntheorem lb1 : ' ' = ' ' := rfl\ntheorem lb2 : \"a  b\" = \"a b\" := rfl\n"
                .into();
        if let Ok((resp, _, _)) =
            execute_check_shards_batch_payload_deferred(&mut store, &lit_batch_all_attack, None)
        {
            assert!(!resp.ok && resp.cache_hits == 1);
        }

        // Partial-hit batch: mutating `lb1` char literal while adding `lb3` depending on `lb1`
        // must NOT treat `lb1` as a warm hit or stub it out with `sorry` to verify `lb3`.
        let lit_batch_partial_attack = CheckShardsBatchRequest {
            items: vec![
                crate::pack::CheckShardBatchItem {
                    shard_key: "lit-bk1".into(),
                    decl_name: "lb1".into(),
                    ..Default::default()
                },
                crate::pack::CheckShardBatchItem {
                    shard_key: "lit-bk3".into(),
                    decl_name: "lb3".into(),
                    ..Default::default()
                },
            ],
            coalesced_shard_source:
                "import Init\ntheorem lb1 : '\t' = ' ' := rfl\ntheorem lb3 : '\t' = ' ' := lb1\n"
                    .into(),
            ..Default::default()
        };
        if let Ok((resp, _, _)) =
            execute_check_shards_batch_payload_deferred(&mut store, &lit_batch_partial_attack, None)
        {
            assert!(!resp.ok && resp.cache_hits == 0);
        }

        let _ = std::fs::remove_dir_all(dir);
        Ok(())
    }

    #[test]
    fn loopback_listen_addr_detection_is_exact() {
        assert!(is_loopback_listen_addr("127.0.0.1:9400"));
        assert!(is_loopback_listen_addr("127.1.2.3:9400"));
        assert!(is_loopback_listen_addr("[::1]:9400"));
        assert!(is_loopback_listen_addr("localhost:9400"));
        assert!(!is_loopback_listen_addr("0.0.0.0:9400"));
        assert!(!is_loopback_listen_addr("[::]:9400"));
        assert!(!is_loopback_listen_addr("127.0.0.1.evil.example:9400"));
        assert!(!is_loopback_listen_addr("localhost.evil.example:9400"));
        assert!(!is_loopback_listen_addr("10.0.0.5:9400"));
    }

    #[test]
    fn constant_time_eq_matches_only_identical_tokens() {
        assert!(constant_time_eq(b"secret", b"secret"));
        assert!(!constant_time_eq(b"secret", b"secreT"));
        assert!(!constant_time_eq(b"secret", b"secret2"));
        assert!(!constant_time_eq(b"secret", b""));
        assert!(!constant_time_eq(b"", b"x"));
    }

    #[test]
    fn http_check_shard_and_batch_enforce_expected_kernel_type_hash() -> Result<()> {
        let dir =
            std::env::temp_dir().join(format!("turbo_http_kth_{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let ctx = HttpShardReceiptContext {
            lean_args_digest: String::new(),
            allowed_axioms: Vec::new(),
            target_context: vec!["_root_.Foo.thm".into()],
            target_content_digests: vec!["_root_.Foo.thm||ph|sh|prh".into()],
            toolchain_policy: "tc#policy".into(),
            import_context: "lp|Init|dig".into(),
        };
        let unattested = context_bound_receipt(serde_json::json!({"decl": "Foo.thm"}), &ctx)?;
        store.batch_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &[("shard-k1".to_string(), "Foo.thm".to_string(), unattested, 1)],
        )?;
        let hits = context_matching_http_hits(
            &store,
            &[("shard-k1".to_string(), ctx.clone())],
            "trusted",
        )?;
        let rec = hits.get("shard-k1").expect("stored unattested receipt");
        assert!(
            !receipt_matches_expected_type(rec, "Foo.thm", Some("deadbeef")),
            "unattested cached receipt must not satisfy expected_kernel_type_hash"
        );

        let attested = context_bound_receipt(
            serde_json::json!({"decl": "Foo.thm", "kernel_type_hash": "cafebabe"}),
            &ctx,
        )?;
        store.batch_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &[("shard-k2".to_string(), "Foo.thm".to_string(), attested, 1)],
        )?;
        let hits2 =
            context_matching_http_hits(&store, &[("shard-k2".to_string(), ctx)], "trusted")?;
        let rec2 = hits2.get("shard-k2").expect("stored attested receipt");
        assert!(receipt_matches_expected_type(
            rec2,
            "Foo.thm",
            Some("cafebabe")
        ));
        assert!(!receipt_matches_expected_type(
            rec2,
            "Foo.thm",
            Some("different_hash")
        ));
        assert!(!receipt_matches_expected_type(
            rec2,
            "Other.thm",
            Some("cafebabe")
        ));

        // Live `/check-shard` execution with a mismatched `expected_kernel_type_hash` fails closed.
        let req = crate::pack::CheckShardHttpRequest {
            shard_key: "shard-live-mismatch".to_string(),
            decl: "live_thm".to_string(),
            shard_source: "theorem live_thm : (1 : Nat) = 1 := rfl\n".to_string(),
            interface_hash: "ih".to_string(),
            prefix_env_hash: "ph".to_string(),
            stmt_hash: "sh".to_string(),
            proof_hash: "prh".to_string(),
            toolchain: include_str!("../../../lean/lean-toolchain")
                .trim()
                .to_string(),
            lean_path: String::new(),
            skip_cas_lock: false,
            allowed_axioms: None,
            lean_args: Vec::new(),
            targets: Vec::new(),
            expected_kernel_type_hash: Some(
                "0000000000000000000000000000000000000000000000000000000000000000".to_string(),
            ),
        };
        let err =
            execute_check_shard_payload_deferred_with_domain(&mut store, &req, "trusted", None)
                .unwrap_err();
        assert!(
            format!("{err:#}").contains("kernel statement type mismatch"),
            "unexpected error: {err:#}"
        );

        // `/fast-check` rejects mismatched `precomputed_bin_key` fail-closed.
        let bad_fc = crate::pack::FastCheckHttpRequest {
            filename: "probe.c".to_string(),
            source: "int main(void) { return 0; }\n".to_string(),
            gpu: false,
            precomputed_bin_key: "forged_bin_key_deadbeef".to_string(),
            has_main: Some(true),
            local_path: String::new(),
        };
        let fc_err = match execute_fastcheck_payload_deferred(&store, &bad_fc) {
            Ok(_) => panic!("mismatched precomputed_bin_key must fail closed"),
            Err(e) => e,
        };
        assert!(
            format!("{fc_err:#}").contains("precomputed_bin_key mismatch"),
            "unexpected fastcheck error: {fc_err:#}"
        );

        let _ = fs::remove_dir_all(dir);
        Ok(())
    }
}
