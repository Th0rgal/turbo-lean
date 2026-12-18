//! Stateless Remote Elaboration Client (`--remote` / `TURBO_LEAN_RBE_URL`, `POST /v1/rbe/actions`
//! over `http://`, `https://`, and Linux `AF_VSOCK` `vsock://<cid>:<port>`) and Zero-Trust
//! Proof-Carrying Subgoal CAS (`/v1/cas/proofs/{goal_key}` + `TURBO_LEAN_RO_CAS_DIR/../proofs/{goal_key}`).
//!
//! Soundness & Scheduling Invariants (`WIRE_CONTRACT.md` & `FRONTIER.md`):
//! - **`R-15` Weighted Critical-Path Priority**: Ready module actions carry their
//!   byte/duration-weighted bottom-level priority (`priority_weight_ms`) from
//!   `CriticalPathWeightScheduler`.
//! - **`R-14` Single-Threaded Worker Discipline**: RBE workers and local fallback compilations
//!   execute with `LEAN_NUM_THREADS=1`.
//! - **Instant Local Fallback**: `503` saturation, timeouts, transport failures, or `ok: false`
//!   responses immediately fall back to local compilation without failing the build.
//! - **Zero TCB Expansion**: Remote RBE outputs enter the normal staged artifact validation and
//!   `--audit` / `ci-verify` / `pr-verify` local `Kernel.Environment.replay` + `KernelGate`
//!   pipeline; Proof Subgoal CAS witnesses are treated as 100% untrusted syntax and MUST pass
//!   hygiene, statement-pinning, and real Lean kernel verification (`0 sorryAx`, `0` disallowed
//!   axioms) before acceptance.

use crate::db;
use crate::splitter;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const RBE_URL_ENV: &str = "TURBO_LEAN_RBE_URL";
pub const PROOF_SUBGOAL_CAS_SCHEMA: u32 = 1;
const MAX_RBE_HTTP_BYTES: usize = 128 * 1024 * 1024;
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];

#[derive(Debug)]
pub struct RbeBlobTamperError(pub String);

impl std::fmt::Display for RbeBlobTamperError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for RbeBlobTamperError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RbeTransport {
    Http {
        base_url: String,
    },
    Vsock {
        cid: u32,
        port: u32,
        path_prefix: String,
    },
}

pub fn parse_rbe_endpoint(raw: &str) -> Result<RbeTransport> {
    let t = raw.trim().trim_end_matches('/');
    anyhow::ensure!(
        !t.is_empty() && !t.contains(['?', '#', '@', ' ', '\\']),
        "Invalid RBE endpoint `{raw}`"
    );
    if let Some(rest) = t.strip_prefix("vsock://") {
        let (authority, tail) = match rest.split_once('/') {
            Some((a, p)) => (a, format!("/{}", p.trim_matches('/'))),
            None => (rest, String::new()),
        };
        let Some((cid_s, port_s)) = authority.split_once(':') else {
            anyhow::bail!("Invalid `vsock://` RBE URL `{raw}` (expected `vsock://<cid>:<port>`)");
        };
        let cid: u32 = cid_s
            .parse()
            .with_context(|| format!("Invalid vsock CID `{cid_s}` in `{raw}`"))?;
        let port: u32 = port_s
            .parse()
            .with_context(|| format!("Invalid vsock port `{port_s}` in `{raw}`"))?;
        anyhow::ensure!(port > 0, "vsock port must be > 0 in `{raw}`");
        let path_prefix = if tail == "/" { String::new() } else { tail };
        return Ok(RbeTransport::Vsock {
            cid,
            port,
            path_prefix,
        });
    }
    if t.starts_with("http://") || t.starts_with("https://") {
        let url = crate::cache_sync::validate_cas_url(t)?;
        return Ok(RbeTransport::Http { base_url: url });
    }
    anyhow::bail!(
        "Unsupported RBE endpoint `{raw}` (expected `http://`, `https://`, or `vsock://<cid>:<port>`)"
    )
}

pub fn resolve_rbe_endpoint_from_env() -> Option<String> {
    std::env::var(RBE_URL_ENV)
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

pub fn resolve_rbe_auth_token(explicit: Option<&str>) -> Option<String> {
    let non_empty = |s: String| {
        let t = s.trim().to_string();
        if t.is_empty() { None } else { Some(t) }
    };
    if let Some(tok) = explicit.map(str::to_string).and_then(non_empty) {
        return Some(tok);
    }
    for var in [
        "LEANCI_CACHE_PROXY_TOKEN",
        "TURBO_LEAN_REMOTE_TOKEN",
        "TURBO_LEAN_API_TOKEN",
    ] {
        if let Some(tok) = std::env::var(var).ok().and_then(non_empty) {
            return Some(tok);
        }
    }
    None
}

#[cfg(target_os = "linux")]
pub fn connect_vsock_stream(cid: u32, port: u32, timeout_ms: u64) -> Result<fs::File> {
    use std::os::unix::io::FromRawFd;
    let fd = unsafe { libc::socket(libc::AF_VSOCK, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error()).context("socket(AF_VSOCK) failed");
    }
    let file = unsafe { fs::File::from_raw_fd(fd) };
    let eff_ms = timeout_ms.max(100);
    let tv = libc::timeval {
        tv_sec: (eff_ms / 1000) as libc::time_t,
        tv_usec: ((eff_ms % 1000) * 1000) as libc::suseconds_t,
    };
    unsafe {
        let _ = libc::setsockopt(
            fd,
            libc::SOL_SOCKET,
            libc::SO_SNDTIMEO,
            &tv as *const libc::timeval as *const libc::c_void,
            std::mem::size_of::<libc::timeval>() as libc::socklen_t,
        );
        let _ = libc::setsockopt(
            fd,
            libc::SOL_SOCKET,
            libc::SO_RCVTIMEO,
            &tv as *const libc::timeval as *const libc::c_void,
            std::mem::size_of::<libc::timeval>() as libc::socklen_t,
        );
    }
    let mut addr: libc::sockaddr_vm = unsafe { std::mem::zeroed() };
    addr.svm_family = libc::AF_VSOCK as libc::sa_family_t;
    addr.svm_cid = cid;
    addr.svm_port = port;
    let rc = unsafe {
        libc::connect(
            fd,
            &addr as *const libc::sockaddr_vm as *const libc::sockaddr,
            std::mem::size_of::<libc::sockaddr_vm>() as libc::socklen_t,
        )
    };
    if rc < 0 {
        return Err(std::io::Error::last_os_error())
            .with_context(|| format!("connect(AF_VSOCK cid={cid}, port={port}) failed"));
    }
    Ok(file)
}

#[cfg(not(target_os = "linux"))]
pub fn connect_vsock_stream(cid: u32, port: u32, _timeout_ms: u64) -> Result<fs::File> {
    anyhow::bail!("AF_VSOCK (`vsock://{cid}:{port}`) requires Linux")
}

fn send_http11_over_stream<S: Read + Write>(
    mut stream: S,
    host_hdr: &str,
    method: &str,
    path: &str,
    content_type: Option<&str>,
    auth_token: Option<&str>,
    body: &[u8],
) -> Result<(u16, Vec<u8>)> {
    let ct_hdr = match content_type {
        Some(ct) => format!("Content-Type: {ct}\r\n"),
        None => String::new(),
    };
    let auth_hdr = match auth_token.filter(|t| !t.trim().is_empty()) {
        Some(tok) => format!("Authorization: Bearer {}\r\n", tok.trim()),
        None => String::new(),
    };
    let req_hdr = format!(
        "{method} {path} HTTP/1.1\r\nHost: {host_hdr}\r\nUser-Agent: turbo-lean-rbe\r\n{ct_hdr}Content-Length: {}\r\n{auth_hdr}Connection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(req_hdr.as_bytes())?;
    if !body.is_empty() {
        stream.write_all(body)?;
    }
    stream.flush()?;

    let mut reader = BufReader::new(stream);
    let mut status_line = String::with_capacity(64);
    if reader.read_line(&mut status_line)? == 0 {
        anyhow::bail!("EOF before HTTP response status line");
    }
    let code: u16 = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| anyhow::anyhow!("Malformed HTTP status line `{}`", status_line.trim()))?;

    let mut content_len: Option<usize> = None;
    let mut hline = String::with_capacity(128);
    loop {
        hline.clear();
        if reader.read_line(&mut hline)? == 0 || hline.trim().is_empty() {
            break;
        }
        if let Some((k, v)) = hline.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse::<usize>().ok();
            }
        }
    }
    let mut resp_body = Vec::new();
    if let Some(len) = content_len {
        anyhow::ensure!(
            len <= MAX_RBE_HTTP_BYTES,
            "HTTP response length {len} exceeds {MAX_RBE_HTTP_BYTES} limit"
        );
        resp_body.resize(len, 0u8);
        reader.read_exact(&mut resp_body)?;
    } else {
        reader
            .take(MAX_RBE_HTTP_BYTES as u64 + 1)
            .read_to_end(&mut resp_body)?;
        anyhow::ensure!(
            resp_body.len() <= MAX_RBE_HTTP_BYTES,
            "HTTP response body exceeds {MAX_RBE_HTTP_BYTES} limit"
        );
    }
    Ok((code, resp_body))
}

pub fn rbe_raw_request(
    transport: &RbeTransport,
    method: &str,
    path_tail: &str,
    content_type: Option<&str>,
    auth_token: Option<&str>,
    body: &[u8],
    timeout_ms: u64,
) -> Result<(u16, Vec<u8>)> {
    let eff_timeout_ms = timeout_ms.max(250);
    match transport {
        RbeTransport::Vsock {
            cid,
            port,
            path_prefix,
        } => {
            let stream = connect_vsock_stream(*cid, *port, eff_timeout_ms)?;
            let full_path = format!("{path_prefix}{path_tail}");
            let host_hdr = format!("vsock-{cid}-{port}");
            send_http11_over_stream(
                stream,
                &host_hdr,
                method,
                &full_path,
                content_type,
                auth_token,
                body,
            )
        }
        RbeTransport::Http { base_url } if base_url.starts_with("http://") => {
            let stripped = base_url.strip_prefix("http://").unwrap_or(base_url);
            let (host_port, base_prefix) = match stripped.split_once('/') {
                Some((hp, p)) => (hp, format!("/{}", p.trim_end_matches('/'))),
                None => (stripped, String::new()),
            };
            let addr = if host_port.contains(':') {
                host_port.to_string()
            } else {
                format!("{host_port}:80")
            };
            let connect_dur = Duration::from_millis(eff_timeout_ms.min(10_000));
            let sa = addr
                .to_socket_addrs()?
                .next()
                .ok_or_else(|| anyhow::anyhow!("Could not resolve `{addr}`"))?;
            let stream = TcpStream::connect_timeout(&sa, connect_dur)?;
            let _ = stream.set_nodelay(true);
            let rw_dur = Some(Duration::from_millis(eff_timeout_ms));
            let _ = stream.set_read_timeout(rw_dur);
            let _ = stream.set_write_timeout(rw_dur);
            let full_path = format!("{base_prefix}{path_tail}");
            send_http11_over_stream(
                stream,
                &addr,
                method,
                &full_path,
                content_type,
                auth_token,
                body,
            )
        }
        RbeTransport::Http { base_url } => {
            let full_url = format!("{base_url}{path_tail}");
            let agent = ureq::AgentBuilder::new()
                .timeout_connect(Duration::from_millis(eff_timeout_ms.min(10_000)))
                .timeout(Duration::from_millis(eff_timeout_ms))
                .redirects(0)
                .build();
            let mut req = agent
                .request(method, &full_url)
                .set("User-Agent", "turbo-lean-rbe");
            if let Some(ct) = content_type {
                req = req.set("Content-Type", ct);
            }
            if let Some(tok) = auth_token.filter(|t| !t.trim().is_empty()) {
                req = req.set("Authorization", &format!("Bearer {}", tok.trim()));
            }
            let res = if matches!(method, "POST" | "PUT") {
                req.send_bytes(body)
            } else {
                req.call()
            };
            match res {
                Ok(resp) => {
                    let code = resp.status();
                    let mut buf = Vec::new();
                    resp.into_reader()
                        .take(MAX_RBE_HTTP_BYTES as u64 + 1)
                        .read_to_end(&mut buf)?;
                    anyhow::ensure!(buf.len() <= MAX_RBE_HTTP_BYTES, "HTTPS response too large");
                    Ok((code, buf))
                }
                Err(ureq::Error::Status(code, resp)) => {
                    let mut buf = Vec::new();
                    let _ = resp.into_reader().take(64 * 1024).read_to_end(&mut buf);
                    Ok((code, buf))
                }
                Err(ureq::Error::Transport(e)) => Err(anyhow::anyhow!("{e}")),
            }
        }
    }
}

// --------------------------------------------------------------------------- `/v1/rbe/actions` Wire Schema (`WIRE_CONTRACT.md` Section 3)

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RbeDepOlean {
    pub module_name: String,
    pub rel_path: String,
    pub blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RbeActionRequest {
    pub action_key: String,
    pub repo: String,
    pub toolchain: String,
    pub module_name: String,
    pub source_blake3: String,
    pub dep_oleans: Vec<RbeDepOlean>,
    pub lean_args: Vec<String>,
    pub priority_weight_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RbeActionResponse {
    pub action_key: String,
    #[serde(default)]
    pub hit_or_coalesced: bool,
    pub ok: bool,
    pub olean_blake3: String,
    #[serde(default)]
    pub ilean_blake3: Option<String>,
    #[serde(default)]
    pub ir_blake3: Option<String>,
    #[serde(default)]
    pub c_blake3: Option<String>,
    #[serde(default)]
    pub hermetic_bpf_verified: bool,
    #[serde(default)]
    pub elapsed_ms: u64,
    #[serde(default)]
    pub diagnostics: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RbeDispatchOutcome {
    Completed(RbeActionResponse),
    FallbackLocal(String),
}

pub fn dispatch_rbe_action(
    endpoint_raw: &str,
    req: &RbeActionRequest,
    auth_token: Option<&str>,
    timeout_ms: u64,
) -> RbeDispatchOutcome {
    let transport = match parse_rbe_endpoint(endpoint_raw) {
        Ok(t) => t,
        Err(e) => return RbeDispatchOutcome::FallbackLocal(format!("invalid RBE endpoint: {e}")),
    };
    let Ok(body) = serde_json::to_vec(req) else {
        return RbeDispatchOutcome::FallbackLocal("failed to serialize RbeActionRequest".into());
    };
    let tok = resolve_rbe_auth_token(auth_token);
    match rbe_raw_request(
        &transport,
        "POST",
        "/v1/rbe/actions",
        Some("application/json"),
        tok.as_deref(),
        &body,
        timeout_ms,
    ) {
        Ok((503, _)) => RbeDispatchOutcome::FallbackLocal("RBE pool saturated (HTTP 503)".into()),
        Ok((200, resp_bytes)) => match serde_json::from_slice::<RbeActionResponse>(&resp_bytes) {
            Ok(resp) if resp.ok && resp.action_key.eq_ignore_ascii_case(&req.action_key) => {
                if db::canonical_digest(&resp.olean_blake3.to_ascii_lowercase()) {
                    RbeDispatchOutcome::Completed(resp)
                } else {
                    RbeDispatchOutcome::FallbackLocal(format!(
                        "RBE returned invalid `olean_blake3` `{}`",
                        resp.olean_blake3
                    ))
                }
            }
            Ok(resp) => RbeDispatchOutcome::FallbackLocal(format!(
                "RBE action returned ok={} (action_key={})",
                resp.ok, resp.action_key
            )),
            Err(e) => RbeDispatchOutcome::FallbackLocal(format!("malformed RBE response: {e}")),
        },
        Ok((code, text)) => RbeDispatchOutcome::FallbackLocal(format!(
            "RBE returned HTTP {code}: {}",
            String::from_utf8_lossy(&text).trim()
        )),
        Err(e) => RbeDispatchOutcome::FallbackLocal(format!("RBE transport error: {e}")),
    }
}

fn fetch_verified_rbe_blob_bytes(
    hash_raw: &str,
    store_root: &Path,
    rbe_transport: &RbeTransport,
    cas_transport_opt: Option<&RbeTransport>,
    auth_token: Option<&str>,
    timeout_ms: u64,
) -> Result<Option<Vec<u8>>> {
    let hash = hash_raw.trim().to_ascii_lowercase();
    if !db::canonical_digest(&hash) {
        return Err(RbeBlobTamperError(format!("Non-canonical RBE blob digest `{hash_raw}`")).into());
    }
    // 1. External zero-copy read-only CAS (`TURBO_LEAN_RO_CAS_DIR`).
    match db::try_open_verified_ro_cas_blob(&hash, None) {
        Ok(Some((_, bytes))) => return Ok(Some(bytes)),
        Ok(None) => {}
        Err(e) => return Err(RbeBlobTamperError(format!("{e:#}")).into()),
    }
    // 2. Local `TurboStore` CAS (`store_root/blobs/<h[0..2]>/<h>`).
    let local_cand = store_root.join("blobs").join(&hash[..2]).join(&hash);
    if let Some(bytes) = db::read_cas_blob_verified_anchored(Some(store_root), &local_cand, &hash, None) {
        return Ok(Some(bytes));
    }
    // 3. Remote `/v1/cas/blobs/{hash}` (from configured CAS proxy or RBE host).
    let mut endpoints: Vec<&RbeTransport> = Vec::new();
    if let Some(ct) = cas_transport_opt {
        endpoints.push(ct);
    }
    endpoints.push(rbe_transport);
    for ep in endpoints {
        let path = format!("/v1/cas/blobs/{hash}");
        let (code, body) = match rbe_raw_request(ep, "GET", &path, None, auth_token, &[], timeout_ms) {
            Ok((401 | 403 | 404, _)) if auth_token.is_some() => {
                // Already carried auth or blob absent on this endpoint.
                continue;
            }
            Ok(pair) => pair,
            Err(_) => continue,
        };
        if code == 404 {
            continue;
        }
        if code != 200 {
            continue;
        }
        let decoded = if body.starts_with(&ZSTD_MAGIC) {
            zstd::stream::decode_all(&body[..]).map_err(|e| {
                RbeBlobTamperError(format!("Corrupt zstd frame for RBE CAS blob `{hash}`: {e}"))
            })?
        } else {
            body
        };
        let actual = blake3::hash(&decoded).to_hex().to_string();
        if actual != hash {
            return Err(RbeBlobTamperError(format!(
                "BLAKE3 tamper detected on RBE CAS blob `{hash}`: got `{actual}`"
            ))
            .into());
        }
        return Ok(Some(decoded));
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn try_compile_module_via_rbe(
    rbe_endpoint: &str,
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    node: &crate::module_builder::ModuleNode,
    mod_action_key: &str,
    priority_weight_ms: u64,
    repo_hint: &str,
) -> Result<Option<(i64, String, PathBuf)>> {
    if node.is_module {
        return Ok(None);
    }
    let rbe_transport = match parse_rbe_endpoint(rbe_endpoint) {
        Ok(t) => t,
        Err(_) => return Ok(None),
    };
    let cas_transport_opt = std::env::var("LEANCI_CACHE_PROXY_URL")
        .ok()
        .or_else(|| std::env::var("LEANCI_CAS_URL").ok())
        .or_else(|| std::env::var("TURBO_LEAN_REMOTE_CACHE").ok())
        .and_then(|u| parse_rbe_endpoint(&u).ok());

    // Collect direct `.olean` dependencies with their BLAKE3 digests.
    let mut dep_oleans: Vec<RbeDepOlean> = Vec::new();
    for dep_mod in &node.direct_dag_deps {
        let Some(dn) = dag.nodes.get(dep_mod) else {
            return Ok(None);
        };
        let Ok(h) = crate::module_builder::hash_single_artifact_file_cached(&dn.olean_path, false, true) else {
            return Ok(None);
        };
        dep_oleans.push(RbeDepOlean {
            module_name: dep_mod.clone(),
            rel_path: format!("{}.olean", crate::module_builder::module_name_to_rel_slash(dep_mod)),
            blake3: blake3::Hash::from(h.blake3).to_hex().to_string(),
        });
    }
    for (ext_mod, ext_path) in &node.external_olean_deps {
        if let Ok(h) = crate::module_builder::hash_single_artifact_file_cached(ext_path, false, true) {
            dep_oleans.push(RbeDepOlean {
                module_name: ext_mod.clone(),
                rel_path: format!("{}.olean", crate::module_builder::module_name_to_rel_slash(ext_mod)),
                blake3: blake3::Hash::from(h.blake3).to_hex().to_string(),
            });
        }
    }
    dep_oleans.sort_by(|a, b| a.module_name.cmp(&b.module_name));
    dep_oleans.dedup_by(|a, b| a.module_name == b.module_name);

    let mut raw_args = node.weak_args.clone();
    raw_args.extend(node.strong_args.iter().cloned());
    let lean_args = crate::module_builder::validate_effective_lean_args(&raw_args).unwrap_or_default();

    let source_blake3 = if db::canonical_digest(&node.src_blake3) {
        node.src_blake3.clone()
    } else {
        let bytes = fs::read(&node.src_path)?;
        blake3::hash(&bytes).to_hex().to_string()
    };

    let req = RbeActionRequest {
        action_key: mod_action_key.to_string(),
        repo: repo_hint.to_string(),
        toolchain: cfg.toolchain.clone(),
        module_name: node.module_name.clone(),
        source_blake3,
        dep_oleans,
        lean_args,
        priority_weight_ms: priority_weight_ms.max(1),
    };
    let timeout_ms = crate::module_builder::module_compile_timeout_secs(false)
        .saturating_mul(1000)
        .clamp(2_000, 600_000);
    let auth_tok = resolve_rbe_auth_token(None);
    let resp = match dispatch_rbe_action(rbe_endpoint, &req, auth_tok.as_deref(), timeout_ms) {
        RbeDispatchOutcome::Completed(r) => r,
        RbeDispatchOutcome::FallbackLocal(_) => return Ok(None),
    };

    let Some(olean_bytes) = fetch_verified_rbe_blob_bytes(
        &resp.olean_blake3,
        store_root,
        &rbe_transport,
        cas_transport_opt.as_ref(),
        auth_tok.as_deref(),
        timeout_ms,
    )?
    else {
        return Ok(None);
    };
    let ilean_bytes = match resp.ilean_blake3.as_deref().filter(|s| !s.trim().is_empty()) {
        Some(ih) => {
            let Some(b) = fetch_verified_rbe_blob_bytes(
                ih,
                store_root,
                &rbe_transport,
                cas_transport_opt.as_ref(),
                auth_tok.as_deref(),
                timeout_ms,
            )?
            else {
                return Ok(None);
            };
            b
        }
        None => serde_json::to_vec(&serde_json::json!({
            "version": 4,
            "module": node.module_name,
            "directImports": node.direct_dag_deps,
            "references": {}
        }))?,
    };
    let c_bytes_opt = if node.needs_c {
        let Some(ch) = resp.c_blake3.as_deref().filter(|s| !s.trim().is_empty()) else {
            return Ok(None);
        };
        let Some(cb) = fetch_verified_rbe_blob_bytes(
            ch,
            store_root,
            &rbe_transport,
            cas_transport_opt.as_ref(),
            auth_tok.as_deref(),
            timeout_ms,
        )?
        else {
            return Ok(None);
        };
        Some(cb)
    } else {
        None
    };

    let build_root = node.pkg_root.join(".lake/build");
    fs::create_dir_all(&build_root)?;
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&node.module_name);
    let tmp_dir = build_root.join(format!(
        ".turbo_mod_tmp_{}_{}_{}",
        std::process::id(),
        crate::pack::next_tmp_id(),
        rel_slash.replace('/', "_")
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)?;
    let tmp_olean = tmp_dir.join(format!("{rel_slash}.olean"));
    let tmp_ilean = tmp_dir.join(format!("{rel_slash}.ilean"));
    let tmp_c = tmp_dir.join(format!("{rel_slash}.c"));
    if let Some(parent) = tmp_olean.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&tmp_olean, &olean_bytes)?;
    fs::write(&tmp_ilean, &ilean_bytes)?;
    if let Some(cb) = c_bytes_opt {
        fs::write(&tmp_c, &cb)?;
    }
    Ok(Some((resp.elapsed_ms.max(1) as i64, resp.diagnostics, tmp_dir)))
}

// --------------------------------------------------------------------------- Zero-Trust Proof-Carrying Subgoal CAS (`WIRE_CONTRACT.md` Section 2E)

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofSubgoalCasRecord {
    pub schema: u32,
    pub kind: String,
    pub lean_toolchain: String,
    pub witness: String,
    #[serde(default)]
    pub metadata: serde_json::Value,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifiedProofWitnessOutcome {
    Accepted {
        witness: String,
        elapsed_ms: u64,
    },
    Rejected {
        reason: String,
    },
}

fn is_ident_start_char(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_ident_cont_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!')
}

fn is_reserved_or_global_head(tok: &str) -> bool {
    matches!(
        tok,
        "forall"
            | "fun"
            | "let"
            | "in"
            | "by"
            | "where"
            | "match"
            | "with"
            | "if"
            | "then"
            | "else"
            | "have"
            | "show"
            | "from"
            | "theorem"
            | "lemma"
            | "def"
            | "Prop"
            | "Type"
            | "Sort"
            | "True"
            | "False"
            | "Nat"
            | "Int"
            | "Bool"
            | "String"
            | "List"
            | "Array"
            | "Option"
            | "Eq"
            | "And"
            | "Or"
            | "Not"
            | "Iff"
    )
}

/// Canonical alpha-normalization and pruning of a Lean goal / theorem signature string:
/// strips comments, prunes goal-state display headers (`case ...`), collapses whitespace, and
/// deterministically alpha-renames bound binder variables (`(a b : T)`, `{x : T}`, `∀ x y, ...`,
/// `fun x => ...`, `let x := ...`) to `_b0`, `_b1`, ... so alpha-equivalent subgoals share one key.
pub fn alpha_normalize_pruned_goal(raw_goal: &str) -> String {
    let stripped = splitter::strip_lean_comments(raw_goal);
    let mut pruned_lines = Vec::new();
    for line in stripped.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("case ") {
            continue;
        }
        pruned_lines.push(t);
    }
    let joined = pruned_lines.join(" ");

    // Tokenize into `(is_ident, token_str)` preserving punctuation and literals.
    let mut tokens: Vec<(bool, String)> = Vec::new();
    let chars: Vec<char> = joined.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            if tokens.last().is_some_and(|(_, s)| s != " ") {
                tokens.push((false, " ".to_string()));
            }
            i += 1;
            continue;
        }
        if c == '"' {
            let start = i;
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    i += 2;
                    continue;
                }
                if chars[i] == '"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            tokens.push((false, chars[start..i].iter().collect()));
            continue;
        }
        if is_ident_start_char(c) {
            let start = i;
            i += 1;
            while i < chars.len() && (is_ident_cont_char(chars[i]) || chars[i] == '.') {
                if chars[i] == '.'
                    && (i + 1 >= chars.len() || !is_ident_start_char(chars[i + 1]))
                {
                    break;
                }
                i += 1;
            }
            tokens.push((true, chars[start..i].iter().collect()));
            continue;
        }
        tokens.push((false, c.to_string()));
        i += 1;
    }

    // First pass: detect bound variable names in `(x y : ...)`, `{x y : ...}`, `[x : ...]`,
    // `∀ x y,`, `forall x y,`, `fun x y =>`, `λ x y =>`, `let x :=` / `let x :`.
    let non_ws: Vec<usize> = tokens
        .iter()
        .enumerate()
        .filter(|(_, (_, s))| s != " ")
        .map(|(idx, _)| idx)
        .collect();
    let mut binder_map: HashMap<String, String> = HashMap::new();
    let bind_var = |name: &str, map: &mut HashMap<String, String>| {
        if !name.is_empty()
            && name != "_"
            && !name.contains('.')
            && !is_reserved_or_global_head(name)
            && !name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            && !map.contains_key(name)
        {
            let next_id = map.len();
            map.insert(name.to_string(), format!("_b{next_id}"));
        }
    };

    let mut p = 0usize;
    while p < non_ws.len() {
        let tok_idx = non_ws[p];
        let (is_id, ref txt) = tokens[tok_idx];
        if !is_id && matches!(txt.as_str(), "(" | "{" | "[") {
            let close = match txt.as_str() {
                "(" => ")",
                "{" => "}",
                _ => "]",
            };
            // Scan ahead: if a sequence of identifiers is immediately followed by `:`, they are binders!
            let mut q = p + 1;
            let mut cand_names = Vec::new();
            while q < non_ws.len() && tokens[non_ws[q]].0 {
                cand_names.push(tokens[non_ws[q]].1.clone());
                q += 1;
            }
            if !cand_names.is_empty()
                && q < non_ws.len()
                && !tokens[non_ws[q]].0
                && tokens[non_ws[q]].1 == ":"
            {
                // Ensure we didn't cross a closing bracket before `:`.
                let crossed_close = (p + 1..q).any(|k| tokens[non_ws[k]].1 == close);
                if !crossed_close {
                    for n in &cand_names {
                        bind_var(n, &mut binder_map);
                    }
                }
            }
        } else if (is_id && matches!(txt.as_str(), "forall" | "fun" | "let"))
            || (!is_id && matches!(txt.as_str(), "∀" | "λ"))
        {
            let mut q = p + 1;
            while q < non_ws.len() {
                let (sub_id, ref sub_txt) = tokens[non_ws[q]];
                if sub_id {
                    bind_var(sub_txt, &mut binder_map);
                    q += 1;
                } else if matches!(sub_txt.as_str(), "(" | "{" | "[") {
                    // Bracketed binders handled by bracket branch as `p` advances.
                    break;
                } else {
                    break;
                }
            }
        }
        p += 1;
    }

    let mut out = String::with_capacity(joined.len());
    for (is_id, txt) in tokens {
        if is_id {
            if let Some(mapped) = binder_map.get(&txt) {
                out.push_str(mapped);
                continue;
            }
        }
        out.push_str(&txt);
    }
    out.trim().to_string()
}

/// Compute `{goal_key}` (`WIRE_CONTRACT.md` Section 2E): 64-hex BLAKE3 of
/// `(lean_githash, axioms_mask_u32, canonical_alpha_normalized_pruned_goal_string)`.
pub fn compute_proof_subgoal_cas_key(
    lean_githash: &str,
    axioms_mask_u32: u32,
    raw_goal: &str,
) -> String {
    let norm = alpha_normalize_pruned_goal(raw_goal);
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-proof-subgoal-key-v1\n");
    let gh = lean_githash.trim();
    h.update(&(gh.len() as u64).to_le_bytes());
    h.update(gh.as_bytes());
    h.update(&axioms_mask_u32.to_le_bytes());
    h.update(&(norm.len() as u64).to_le_bytes());
    h.update(norm.as_bytes());
    h.finalize().to_hex().to_string()
}

fn decode_proof_subgoal_bytes(raw: &[u8]) -> Result<ProofSubgoalCasRecord> {
    let json_bytes = if raw.starts_with(&ZSTD_MAGIC) {
        let mut dec = zstd::stream::read::Decoder::new(raw)?;
        let mut buf = Vec::new();
        (&mut dec).take(16 * 1024 * 1024 + 1).read_to_end(&mut buf)?;
        anyhow::ensure!(buf.len() <= 16 * 1024 * 1024, "Proof CAS entry exceeds 16 MiB");
        buf
    } else {
        anyhow::ensure!(raw.len() <= 16 * 1024 * 1024, "Proof CAS entry exceeds 16 MiB");
        raw.to_vec()
    };
    let rec: ProofSubgoalCasRecord =
        serde_json::from_slice(&json_bytes).context("Malformed ProofSubgoalCasRecord JSON")?;
    anyhow::ensure!(
        rec.schema == PROOF_SUBGOAL_CAS_SCHEMA,
        "Unsupported ProofSubgoalCasRecord schema {}",
        rec.schema
    );
    Ok(rec)
}

/// Lookup an untrusted proof witness from `<ro_cas_dir>/../proofs/<goal_key>` (`O_RDONLY | O_NOFOLLOW`)
/// or `GET /v1/cas/proofs/{goal_key}`.
pub fn lookup_proof_subgoal_cas(
    goal_key: &str,
    ro_cas_roots: &[PathBuf],
    cas_url: Option<&str>,
    auth_token: Option<&str>,
) -> Result<Option<ProofSubgoalCasRecord>> {
    let key = goal_key.trim().to_ascii_lowercase();
    anyhow::ensure!(db::canonical_digest(&key), "Invalid proof subgoal key `{goal_key}`");
    let leaf = db::c_store_leaf(&key)?;
    let shard = std::ffi::OsStr::new(&key[..2]);

    for blob_root in ro_cas_roots {
        // Confirm `blob_root` itself is not a symlink (`O_NOFOLLOW`) before inspecting `../proofs`.
        match db::open_dir_fd(blob_root, true) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlinked TURBO_LEAN_RO_CAS_DIR root `{}` (O_NOFOLLOW): {e}",
                    blob_root.display()
                );
            }
        }
        let Some(parent) = blob_root.parent() else {
            continue;
        };
        let proofs_dir = parent.join("proofs");
        let proofs_fd = match db::open_dir_fd(&proofs_dir, true) {
            Ok(fd) => fd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlinked or non-directory proofs root `{}` (O_NOFOLLOW): {e}",
                    proofs_dir.display()
                );
            }
        };
        use std::os::unix::io::AsRawFd;
        match db::child_directory(&proofs_fd, shard, false) {
            Ok(shard_fd) => match db::open_regular_at_nofollow(shard_fd.as_raw_fd(), &leaf) {
                Ok((mut f, _)) => {
                    let mut bytes = Vec::new();
                    (&mut f).take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes)?;
                    return decode_proof_subgoal_bytes(&bytes).map(Some);
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    anyhow::bail!(
                        "Refusing symlink or non-regular proof witness `{}` (O_NOFOLLOW): {e}",
                        proofs_dir.join(&key[..2]).join(&key).display()
                    );
                }
            },
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlinked proof shard directory `{}` (O_NOFOLLOW): {e}",
                    proofs_dir.join(&key[..2]).display()
                );
            }
        }
        match db::open_regular_at_nofollow(proofs_fd.as_raw_fd(), &leaf) {
            Ok((mut f, _)) => {
                let mut bytes = Vec::new();
                (&mut f).take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes)?;
                return decode_proof_subgoal_bytes(&bytes).map(Some);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlink or non-regular proof witness `{}` (O_NOFOLLOW): {e}",
                    proofs_dir.join(&key).display()
                );
            }
        }
    }

    if let Some(url) = cas_url.filter(|u| !u.trim().is_empty()) {
        let transport = parse_rbe_endpoint(url)?;
        let tok = resolve_rbe_auth_token(auth_token);
        let path = format!("/v1/cas/proofs/{key}");
        let (code, body) = rbe_raw_request(&transport, "GET", &path, None, tok.as_deref(), &[], 15_000)?;
        match code {
            404 => return Ok(None),
            200 => return decode_proof_subgoal_bytes(&body).map(Some),
            other => {
                anyhow::bail!(
                    "Proof subgoal CAS GET `{path}` failed (HTTP {other}): {}",
                    String::from_utf8_lossy(&body).trim()
                );
            }
        }
    }
    Ok(None)
}

/// Store a `zstd`-compressed `ProofSubgoalCasRecord` at `PUT /v1/cas/proofs/{goal_key}`.
pub fn store_proof_subgoal_cas(
    cas_url: &str,
    goal_key: &str,
    record: &ProofSubgoalCasRecord,
    auth_token: Option<&str>,
) -> Result<()> {
    let key = goal_key.trim().to_ascii_lowercase();
    anyhow::ensure!(db::canonical_digest(&key), "Invalid proof subgoal key `{goal_key}`");
    anyhow::ensure!(
        record.schema == PROOF_SUBGOAL_CAS_SCHEMA,
        "Invalid ProofSubgoalCasRecord schema {}",
        record.schema
    );
    let transport = parse_rbe_endpoint(cas_url)?;
    let tok = resolve_rbe_auth_token(auth_token);
    let json_bytes = serde_json::to_vec(record)?;
    let zst_bytes = zstd::stream::encode_all(&json_bytes[..], 3)?;
    let path = format!("/v1/cas/proofs/{key}");
    let (code, resp) = rbe_raw_request(
        &transport,
        "PUT",
        &path,
        Some("application/zstd"),
        tok.as_deref(),
        &zst_bytes,
        15_000,
    )?;
    anyhow::ensure!(
        matches!(code, 200 | 201 | 204),
        "Proof subgoal CAS PUT `{path}` failed (HTTP {code}): {}",
        String::from_utf8_lossy(&resp).trim()
    );
    Ok(())
}

/// Zero-trust in-kernel Lean 4 verification of an untrusted [`ProofSubgoalCasRecord`].
///
/// Enforces:
/// 1. `schema == 1` and `kind == "lean_proof_term"`.
/// 2. Witness hygiene (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 trustCompiler`,
///    `0 unsafe`, `0 extern/implemented_by`, `0 impure metaprograms`, `0 checking weakening`).
/// 3. Statement-pinning AST invariance: splicing `<decl_signature> := <witness>` must produce the
///    exact same declaration inventory, `interface_hash`, and `stmt_hash` as `<decl_signature> := sorry`
///    (blocking syntax-breakout or theorem-shadowing injections).
/// 4. Real Lean 4 kernel typechecking + in-kernel transitive `collectAxioms` audit via the Zygote
///    auditor (`eval_with_zygote_pool_for_target_axiom_audit`) gated by `c_abi::verify_gate_admit`.
///
/// Never trusts a cached witness without kernel verification (`0` TCB expansion); bogus witnesses
/// return `Ok(VerifiedProofWitnessOutcome::Rejected { .. })`.
pub fn verify_proof_subgoal_witness_with_kernel(
    store: &db::TurboStore,
    project_dir: &Path,
    prefix_source: &str,
    decl_name: &str,
    decl_signature: &str,
    record: &ProofSubgoalCasRecord,
) -> Result<VerifiedProofWitnessOutcome> {
    let t0 = std::time::Instant::now();
    if record.schema != PROOF_SUBGOAL_CAS_SCHEMA {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: format!("unsupported proof record schema {}", record.schema),
        });
    }
    if record.kind != "lean_proof_term" {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: format!("unsupported proof witness kind `{}`", record.kind),
        });
    }
    let witness = record.witness.trim();
    if witness.is_empty() {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: "empty proof witness".into(),
        });
    }
    if let Err(e) = splitter::reject_checking_weakening(witness) {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: format!("witness failed checking-weakening gate: {e}"),
        });
    }
    let clean_witness = splitter::strip_lean_comments(witness);
    let witness_hygiene = splitter::audit_hygiene(&clean_witness);
    if witness_hygiene.has_sorry
        || !witness_hygiene.is_clean_for_certification()
        || witness_hygiene.has_impure_metaprograms
        || witness_hygiene.has_checking_weakening
    {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: format!(
                "witness failed hygiene gate: {:?}",
                witness_hygiene.flagged_items
            ),
        });
    }

    let sig_trimmed = decl_signature.trim();
    let baseline_src = if prefix_source.trim().is_empty() {
        format!("{sig_trimmed} := sorry\n")
    } else {
        format!("{}\n{sig_trimmed} := sorry\n", prefix_source.trim_end())
    };
    let candidate_src = if prefix_source.trim().is_empty() {
        format!("{sig_trimmed} := {witness}\n")
    } else {
        format!("{}\n{sig_trimmed} := {witness}\n", prefix_source.trim_end())
    };

    let base_split = splitter::split_lean_source(&baseline_src, &[]);
    let cand_split = splitter::split_lean_source(&candidate_src, &[]);
    let statement_pinned = !base_split.has_ambiguous_scope
        && !cand_split.has_ambiguous_scope
        && !base_split.shards.is_empty()
        && base_split.shards.len() == cand_split.shards.len()
        && base_split.interface_hash == cand_split.interface_hash
        && base_split
            .shards
            .iter()
            .zip(cand_split.shards.iter())
            .all(|(a, b)| a.effective_name() == b.effective_name() && a.stmt_hash == b.stmt_hash);
    let no_sorry_ax = !cand_split.hygiene.has_sorry
        && cand_split.hygiene.is_clean_for_certification()
        && !cand_split.hygiene.has_impure_metaprograms;
    if !statement_pinned || !no_sorry_ax {
        return Ok(VerifiedProofWitnessOutcome::Rejected {
            reason: "witness altered statement boundary or failed spliced hygiene".into(),
        });
    }

    let target_name = if decl_name.trim().is_empty() {
        base_split
            .shards
            .last()
            .map(|s| s.effective_name().to_string())
            .unwrap_or_default()
    } else {
        decl_name.trim().to_string()
    };
    let probe_path = project_dir.join("__ProofSubgoalCasProbe.lean");
    let env = crate::check::UntrustedCutEnv::resolve(project_dir, &probe_path)?;
    let rep = crate::zygote::eval_with_zygote_pool_for_target_axiom_audit(
        store,
        &env.toolchain,
        &env.lean_path,
        &env.env_vars,
        &env.lean_bin,
        &candidate_src,
        std::slice::from_ref(&target_name),
        Some(30_000),
        &[],
        None,
    )?;
    let kernel_ok = rep.ok
        && rep.import_ok
        && !rep.timed_out
        && !rep.used_sorry
        && rep.sorry_decls.is_empty()
        && rep.errors.is_empty()
        && rep
            .decl_types
            .iter()
            .any(|(d, h)| !h.is_empty() && (d == &target_name || d.ends_with(&format!(".{target_name}"))));
    let admitted = crate::c_abi::verify_gate_admit(no_sorry_ax, statement_pinned, kernel_ok);
    if !admitted {
        let reason = if !rep.errors.is_empty() {
            rep.errors.join("; ")
        } else if rep.timed_out {
            "kernel replay timed out".into()
        } else {
            "kernel rejected proof witness or missing attested declaration type".into()
        };
        return Ok(VerifiedProofWitnessOutcome::Rejected { reason });
    }
    Ok(VerifiedProofWitnessOutcome::Accepted {
        witness: witness.to_string(),
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_normalized_pruned_goal_collapses_renamed_binders_only() {
        let g1 = "case h.left\n-- comment\n∀ (a b : Nat), a + b = b + a";
        let g2 = "∀ (x y : Nat), x + y = y + x";
        let g3 = "∀ (a b : Nat), a + b = a + b";
        assert_eq!(
            alpha_normalize_pruned_goal(g1),
            alpha_normalize_pruned_goal(g2)
        );
        assert_eq!(
            compute_proof_subgoal_cas_key("611c117b", 0x7, g1),
            compute_proof_subgoal_cas_key("611c117b", 0x7, g2)
        );
        assert_ne!(
            compute_proof_subgoal_cas_key("611c117b", 0x7, g1),
            compute_proof_subgoal_cas_key("611c117b", 0x7, g3)
        );
        assert_ne!(
            compute_proof_subgoal_cas_key("611c117b", 0x7, g1),
            compute_proof_subgoal_cas_key("611c117b", 0x3, g1)
        );
    }

    #[test]
    fn parse_rbe_endpoint_supports_http_https_and_vsock() {
        assert_eq!(
            parse_rbe_endpoint("vsock://2:4201").unwrap(),
            RbeTransport::Vsock {
                cid: 2,
                port: 4201,
                path_prefix: String::new(),
            }
        );
        assert_eq!(
            parse_rbe_endpoint("http://127.0.0.1:4201/").unwrap(),
            RbeTransport::Http {
                base_url: "http://127.0.0.1:4201".into(),
            }
        );
        assert_eq!(
            parse_rbe_endpoint("https://api.lean.ci").unwrap(),
            RbeTransport::Http {
                base_url: "https://api.lean.ci".into(),
            }
        );
        assert!(parse_rbe_endpoint("vsock://2:0").is_err());
        assert!(parse_rbe_endpoint("ftp://example.com").is_err());
    }
}
