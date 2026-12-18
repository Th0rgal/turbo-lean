//! End-to-end `turbo-lean cache push` / `cache pull` against a local mock of the `cas.lean.ci`
//! `/v1/cas` protocol: delta upload of only changed modules, `--cone` partial download, BLAKE3
//! tamper rejection, fork-PR `--base` pinning of `[cache] url`, and fallback to GitHub Releases.

use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

const TOKEN: &str = "cas-test-token";
const REPO: &str = "Th0rgal/demo-cas";

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_cas_sync_{prefix}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn run_turbo(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_turbo-lean"));
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .args(args)
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .env("LEAN_NUM_THREADS", "2")
        .env_remove("LEANCI_CACHE_PROXY_URL")
        .env_remove("LEANCI_CACHE_PROXY_TOKEN")
        .env_remove("TURBO_LEAN_REMOTE_CACHE")
        .env_remove("TURBO_LEAN_REMOTE_TOKEN")
        .env_remove("TURBO_LEAN_GH_BIN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_REPOSITORY")
        .env_remove("GITHUB_REF")
        .env_remove("ACTIONS_ID_TOKEN_REQUEST_URL")
        .env_remove("ACTIONS_ID_TOKEN_REQUEST_TOKEN")
        .env_remove("TURBO_LEAN_RO_CAS_DIR")
        .env_remove("TURBO_LEAN_RBE_URL")
        .env_remove("TURBO_LEAN_PACK_SIGNING_KEY")
        .env_remove("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
        .env_remove("LEAN_NATIVE_TRUSTED_PUBKEY");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn turbo-lean")
}

fn run_ok(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Value {
    let out = run_turbo(cache_dir, args, extra_env);
    assert!(
        out.status.success(),
        "turbo-lean {args:?} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON from {args:?}: {e}\n{}",
            String::from_utf8_lossy(&out.stdout)
        )
    })
}

fn git(dir: &Path, args: &[&str]) -> String {
    let git_bin = std::env::var("TURBO_LEAN_GIT").unwrap_or_else(|_| "git".to_string());
    let out = Command::new(git_bin)
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn commit_all(dir: &Path, msg: &str) -> String {
    if !dir.join(".git").exists() {
        git(dir, &["init", "-q", "-b", "main"]);
    }
    git(dir, &["add", "-A"]);
    git(
        dir,
        &[
            "-c",
            "user.name=CAS Test",
            "-c",
            "user.email=cas@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            msg,
        ],
    );
    git(dir, &["rev-parse", "HEAD"])
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn create_demo_project(dir: &Path) {
    let tc =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"))
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|_| "leanprover/lean4:v4.36.0".to_string());
    write_file(&dir.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &dir.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"demo_cas\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &dir.join("lakefile.toml"),
        "name = \"demo_cas\"\ndefaultTargets = [\"DemoCas\"]\n\n[[lean_lib]]\nname = \"DemoCas\"\nglobs = [\"DemoCas\", \"DemoCas.+\"]\n",
    );
    write_file(&dir.join(".gitignore"), ".lake/\n");
    write_file(
        &dir.join("DemoCas.lean"),
        "import DemoCas.Base\nimport DemoCas.Mid\nimport DemoCas.Top\nimport DemoCas.Side\n",
    );
    write_file(
        &dir.join("DemoCas/Base.lean"),
        "namespace DemoCas.Base\ndef baseVal (n : Nat) : Nat := n + 1\nend DemoCas.Base\n",
    );
    write_file(
        &dir.join("DemoCas/Mid.lean"),
        "import DemoCas.Base\nnamespace DemoCas.Mid\ndef midVal (n : Nat) : Nat := DemoCas.Base.baseVal n + 2\nend DemoCas.Mid\n",
    );
    write_top(dir, "rfl");
    write_side(dir, 1);
}

fn write_top(dir: &Path, proof: &str) {
    write_file(
        &dir.join("DemoCas/Top.lean"),
        &format!(
            "import DemoCas.Mid\nnamespace DemoCas.Top\ntheorem top_thm : DemoCas.Mid.midVal 0 = 3 := by {proof}\nend DemoCas.Top\n"
        ),
    );
}

fn write_side(dir: &Path, k: u32) {
    write_file(
        &dir.join("DemoCas/Side.lean"),
        &format!("import DemoCas.Base\nnamespace DemoCas.Side\ndef sideVal : Nat := DemoCas.Base.baseVal {k}\nend DemoCas.Side\n"),
    );
}

// --------------------------------------------------------------------------- mock `/v1/cas`

#[derive(Default)]
struct CasState {
    blobs: HashMap<String, Vec<u8>>,
    manifests: HashMap<(String, String), Vec<u8>>,
    latest: HashMap<String, Value>,
    log: Vec<String>,
    /// Serve a different (valid zstd) payload for this blob.
    tamper_blob: Option<String>,
    /// Corrupt `manifest_blake3` pins in served `latest.json`.
    tamper_latest: bool,
    /// Answer 404 to everything (a server without `/v1/cas`).
    unsupported: bool,
    /// Private repository: anonymous reads get 401.
    require_read_auth: bool,
    /// Requests that carried `Authorization`.
    authed_requests: usize,
    /// Cut this blob's response off halfway (a dropped connection).
    truncate_blob: Option<String>,
    /// Transient HTTP 500 responses to inject on `PUT /v1/cas/blobs/*` before succeeding.
    transient_put_500s: usize,
    /// Audiences requested from the mock Actions OIDC endpoint.
    oidc_audiences: Vec<String>,
    /// Enable `POST /v1/cas/blobs/batch-stream` (`LCASB01\n` zstd stream).
    batch_stream_enabled: bool,
    /// Omit this blob hash from `batch-stream` so client falls back to `GET /v1/cas/blobs/{h}`.
    batch_stream_omit_blob: Option<String>,
    /// Flip a byte inside `batch-stream` payload for this blob hash to test fail-closed BLAKE3.
    batch_stream_tamper_blob: Option<String>,
    /// Stored `#893` Ed25519 authority bundles keyed by `(branch, file)`.
    authority_bundles: HashMap<(String, String), Vec<u8>>,
    /// Corrupt served authority bundle bytes.
    tamper_authority: bool,
    /// Stored Stage-4 signed verification receipts keyed by `receipt_key`.
    receipts: HashMap<String, Vec<u8>>,
    /// Corrupt served Stage-4 receipt JSON summary.
    tamper_receipt: bool,
    /// Stored Proof Subgoal CAS zstd records keyed by `goal_key`.
    proofs: HashMap<String, Vec<u8>>,
    /// HTTP status for `POST /v1/rbe/actions` (`0` = 404 disabled, `200` = serve from `rbe_artifacts`, `503` = saturated).
    rbe_status: u16,
    /// Pre-populated module RBE outputs: `module_name -> (olean_blake3, ilean_blake3)`.
    rbe_artifacts: HashMap<String, (String, Option<String>)>,
    /// Recorded `POST /v1/rbe/actions` JSON payloads.
    rbe_requests: Vec<Value>,
}

struct MockCas {
    url: String,
    state: Arc<Mutex<CasState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

fn split_query(target: &str) -> (String, HashMap<String, String>) {
    let (path, q) = target.split_once('?').unwrap_or((target, ""));
    let params = q
        .split('&')
        .filter_map(|kv| kv.split_once('='))
        .map(|(k, v)| (k.to_string(), v.replace("%2F", "/")))
        .collect();
    (path.to_string(), params)
}

fn respond(stream: &mut TcpStream, code: u16, body: &[u8]) {
    let hdr = format!(
        "HTTP/1.1 {code} X\r\nContent-Length: {}\r\nContent-Type: application/json\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(hdr.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

fn handle(
    state: &Mutex<CasState>,
    method: &str,
    target: &str,
    auth: Option<String>,
    body: Vec<u8>,
) -> (u16, Vec<u8>) {
    let mut st = state.lock().unwrap();
    st.log.push(format!("{method} {target}"));
    if st.unsupported {
        return (404, b"{}".to_vec());
    }
    let (path, q) = split_query(target);
    if path == "/oidc" {
        let aud = q
            .get("audience")
            .cloned()
            .unwrap_or_default()
            .replace("%3A", ":");
        st.oidc_audiences.push(aud);
        return (200, br#"{"value":"oidc-token"}"#.to_vec());
    }
    if auth.is_some() {
        st.authed_requests += 1;
    }
    let authed = auth.as_deref() == Some(&format!("Bearer {TOKEN}"));
    if method == "GET" && st.require_read_auth && !authed {
        return (401, b"{}".to_vec());
    }
    let parts: Vec<&str> = path.trim_start_matches('/').split('/').collect();
    match (method, parts.as_slice()) {
        ("GET", ["v1", "cas", "blobs", h]) if st.truncate_blob.as_deref() == Some(*h) => {
            (599, st.blobs[*h].clone())
        }
        ("GET", ["v1", "cas", "blobs", h]) => match st.blobs.get(*h) {
            Some(data) if st.tamper_blob.as_deref() == Some(*h) => {
                let _ = data;
                (
                    200,
                    zstd::stream::encode_all(&b"evil olean"[..], 3).unwrap(),
                )
            }
            Some(data) => (200, data.clone()),
            None => (404, b"{}".to_vec()),
        },
        ("PUT", ["v1", "cas", "blobs", h]) => {
            if !authed {
                return (401, b"{}".to_vec());
            }
            if st.transient_put_500s > 0 {
                st.transient_put_500s -= 1;
                return (
                    500,
                    br#"{"code":"internal","error":"Storage error: error sending request"}"#.to_vec(),
                );
            }
            let raw = zstd::stream::decode_all(&body[..]).expect("client sends zstd");
            if blake3::hash(&raw).to_hex().as_str() != *h {
                return (409, b"{\"code\":\"aborted\"}".to_vec());
            }
            st.blobs.insert(h.to_string(), body);
            (201, b"{}".to_vec())
        }
        ("POST", ["v1", "cas", "repos", _, _, "missing-blobs"]) => {
            if !authed {
                return (401, b"{}".to_vec());
            }
            let req: Value = serde_json::from_slice(&body).unwrap();
            let missing: Vec<&str> = req["blobs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .filter(|h| !st.blobs.contains_key(*h))
                .collect();
            (
                200,
                serde_json::to_vec(&json!({ "missing": missing })).unwrap(),
            )
        }
        ("PUT", ["v1", "cas", "repos", o, r, "manifests", file]) => {
            if !authed {
                return (401, b"{}".to_vec());
            }
            let branch = q.get("branch").cloned().unwrap_or_else(|| "main".into());
            let doc: Value = serde_json::from_slice(&body).unwrap();
            for m in doc["modules"].as_array().unwrap() {
                let key = m["action_key"].as_str().unwrap_or_default();
                if key.len() != 64 || !key.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return (400, b"invalid action_key".to_vec());
                }
                for o in m["outputs"].as_array().unwrap() {
                    if !st.blobs.contains_key(o["blob_hash"].as_str().unwrap()) {
                        return (409, b"{\"code\":\"missing_blobs\"}".to_vec());
                    }
                }
            }
            let tree12 = file.trim_end_matches(".json").to_string();
            let key = (branch.clone(), tree12.clone());
            if let Some(existing) = st.manifests.get(&key) {
                if *existing != body {
                    return (409, b"{\"code\":\"manifest_exists\"}".to_vec());
                }
            }
            st.manifests.insert(key, body.clone());
            let entry = json!({
                "tree12": tree12, "tree": doc["tree"], "commit": doc["commit"],
                "lean_toolchain": doc["lean_toolchain"],
                "manifest_blake3": blake3::hash(&body).to_hex().to_string(),
                "modules": doc["modules"].as_array().unwrap().len(), "blobs": 0,
                "size_bytes": 0, "pushed_at_unix": 0,
            });
            let latest = st.latest.entry(branch.clone()).or_insert_with(|| {
                json!({"schema": 1, "repo": format!("{o}/{r}"), "branch": branch, "keep": 20, "entries": []})
            });
            let mut entries = vec![entry.clone()];
            entries.extend(
                latest["entries"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|e| e["tree"] != entry["tree"])
                    .cloned(),
            );
            latest["entries"] = json!(entries);
            (201, b"{\"status\":\"stored\"}".to_vec())
        }
        ("GET", ["v1", "cas", "repos", _, _, "manifests", file]) => {
            let branch = q.get("branch").cloned().unwrap_or_else(|| "main".into());
            let key = (branch, file.trim_end_matches(".json").to_string());
            match st.manifests.get(&key) {
                Some(data) => (200, data.clone()),
                None => (404, b"{}".to_vec()),
            }
        }
        ("GET", ["v1", "cas", "repos", _, _, "refs", branch, "latest.json"]) => {
            match st.latest.get(&branch.replace("%2F", "/")) {
                Some(v) => {
                    let mut v = v.clone();
                    if st.tamper_latest {
                        for e in v["entries"].as_array_mut().unwrap() {
                            e["manifest_blake3"] = json!("0".repeat(64));
                        }
                    }
                    (200, serde_json::to_vec(&v).unwrap())
                }
                None => (404, b"{}".to_vec()),
            }
        }
        ("POST", ["v1", "cas", "blobs", "batch-stream"]) => {
            if st.require_read_auth && !authed {
                return (401, b"{}".to_vec());
            }
            if !st.batch_stream_enabled {
                return (404, b"{}".to_vec());
            }
            let req: Value = serde_json::from_slice(&body).unwrap();
            let mut raw_stream = Vec::from(&b"LCASB01\n"[..]);
            for h_val in req["hashes"].as_array().unwrap() {
                let h = h_val.as_str().unwrap();
                if st.batch_stream_omit_blob.as_deref() == Some(h) {
                    continue;
                }
                let Some(zstd_blob) = st.blobs.get(h) else {
                    continue;
                };
                let mut decoded = zstd::stream::decode_all(&zstd_blob[..]).unwrap();
                if st.batch_stream_tamper_blob.as_deref() == Some(h) {
                    if decoded.is_empty() {
                        decoded.push(0xff);
                    } else {
                        decoded[0] ^= 0xff;
                    }
                }
                let mut hash_raw = [0u8; 32];
                for (idx, chunk) in h.as_bytes().chunks(2).enumerate() {
                    let hex_pair = std::str::from_utf8(chunk).unwrap();
                    hash_raw[idx] = u8::from_str_radix(hex_pair, 16).unwrap();
                }
                raw_stream.extend_from_slice(&hash_raw);
                raw_stream.extend_from_slice(&(decoded.len() as u32).to_le_bytes());
                raw_stream.extend_from_slice(&decoded);
            }
            raw_stream.extend_from_slice(&[0u8; 36]);
            (200, zstd::stream::encode_all(&raw_stream[..], 3).unwrap())
        }
        ("PUT", ["v1", "cas", "repos", _, _, "authority", file]) => {
            if !authed {
                return (401, b"{}".to_vec());
            }
            let branch = q.get("branch").cloned().unwrap_or_else(|| "main".into());
            st.authority_bundles.insert((branch, (*file).to_string()), body);
            (201, b"{\"status\":\"stored\"}".to_vec())
        }
        ("GET", ["v1", "cas", "repos", _, _, "authority", file]) => {
            let branch = q.get("branch").cloned().unwrap_or_else(|| "main".into());
            match st.authority_bundles.get(&(branch, (*file).to_string())) {
                Some(bytes) => {
                    let mut out = bytes.clone();
                    if st.tamper_authority && !out.is_empty() {
                        let last = out.len() - 1;
                        out[last] ^= 0xff;
                    }
                    (200, out)
                }
                None => (404, b"{}".to_vec()),
            }
        }
        ("PUT", ["v1", "cas", "receipts", key]) => {
            st.receipts.insert((*key).to_string(), body);
            (201, b"{\"status\":\"stored\"}".to_vec())
        }
        ("GET", ["v1", "cas", "receipts", key]) => match st.receipts.get(*key) {
            Some(bytes) => {
                if st.tamper_receipt {
                    let mut doc: Value = serde_json::from_slice(bytes).unwrap();
                    doc["summary"] = json!("forged-summary-by-untrusted-proxy");
                    (200, serde_json::to_vec(&doc).unwrap())
                } else {
                    (200, bytes.clone())
                }
            }
            None => (404, b"{}".to_vec()),
        },
        ("PUT", ["v1", "cas", "proofs", goal_key]) => {
            st.proofs.insert((*goal_key).to_string(), body);
            (201, b"{\"status\":\"stored\"}".to_vec())
        }
        ("GET", ["v1", "cas", "proofs", goal_key]) => match st.proofs.get(*goal_key) {
            Some(bytes) => (200, bytes.clone()),
            None => (404, b"{}".to_vec()),
        },
        ("POST", ["v1", "rbe", "actions"]) => {
            let req: Value = serde_json::from_slice(&body).unwrap();
            st.rbe_requests.push(req.clone());
            match st.rbe_status {
                200 => {
                    let mod_name = req["module_name"].as_str().unwrap_or_default();
                    let act_key = req["action_key"].as_str().unwrap_or_default();
                    if let Some((ol, il)) = st.rbe_artifacts.get(mod_name).cloned() {
                        (
                            200,
                            serde_json::to_vec(&json!({
                                "action_key": act_key,
                                "hit_or_coalesced": true,
                                "ok": true,
                                "olean_blake3": ol,
                                "ilean_blake3": il,
                                "ir_blake3": Value::Null,
                                "c_blake3": Value::Null,
                                "hermetic_bpf_verified": true,
                                "elapsed_ms": 17,
                                "diagnostics": ""
                            }))
                            .unwrap(),
                        )
                    } else {
                        (503, b"{\"error\":\"missing_mock_rbe_module\"}".to_vec())
                    }
                }
                503 => (503, b"{\"error\":\"pool_saturated\"}".to_vec()),
                0 => (404, b"{}".to_vec()),
                code => (code, b"{}".to_vec()),
            }
        }
        _ => (404, b"{}".to_vec()),
    }
}

fn serve_one(mut stream: TcpStream, state: &Mutex<CasState>) {
    let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(10)));
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return;
    }
    let mut it = line.split_whitespace();
    let method = it.next().unwrap_or("").to_string();
    let target = it.next().unwrap_or("").to_string();
    let (mut len, mut auth) = (0usize, None);
    loop {
        let mut h = String::new();
        if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
            break;
        }
        if let Some((k, v)) = h.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                len = v.trim().parse().unwrap_or(0);
            } else if k.trim().eq_ignore_ascii_case("authorization") {
                auth = Some(v.trim().to_string());
            }
        }
    }
    let mut body = vec![0u8; len];
    if len > 0 {
        let _ = reader.read_exact(&mut body);
    }
    let (code, resp) = handle(state, &method, &target, auth, body);
    if code == 599 {
        // Promise the full body, send half, hang up.
        let hdr = format!(
            "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            resp.len()
        );
        let _ = stream.write_all(hdr.as_bytes());
        let _ = stream.write_all(&resp[..resp.len() / 2]);
        let _ = stream.flush();
        return;
    }
    respond(&mut stream, code, &resp);
}

impl MockCas {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        listener.set_nonblocking(true).unwrap();
        let state = Arc::new(Mutex::new(CasState::default()));
        let stop = Arc::new(AtomicBool::new(false));
        let (state_bg, stop_bg) = (Arc::clone(&state), Arc::clone(&stop));
        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let st = Arc::clone(&state_bg);
                        thread::spawn(move || serve_one(stream, &st));
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            url,
            state,
            stop,
            handle: Some(handle),
        }
    }

    fn log(&self) -> Vec<String> {
        self.state.lock().unwrap().log.clone()
    }

    fn clear_log(&self) {
        self.state.lock().unwrap().log.clear();
    }

    fn uploaded_blobs(&self) -> BTreeSet<String> {
        self.log()
            .iter()
            .filter_map(|l| l.strip_prefix("PUT /v1/cas/blobs/"))
            .map(|rest| rest.split('?').next().unwrap().to_string())
            .collect()
    }

    fn fetched_blobs(&self) -> BTreeSet<String> {
        self.log()
            .iter()
            .filter_map(|l| l.strip_prefix("GET /v1/cas/blobs/"))
            .map(str::to_string)
            .collect()
    }

    /// `blob_hash -> modules` from the newest manifest on `main` (`""` = non-module action).
    fn blob_modules(&self) -> BTreeMap<String, BTreeSet<String>> {
        let st = self.state.lock().unwrap();
        let latest = &st.latest["main"]["entries"][0];
        let key = (
            "main".to_string(),
            latest["tree12"].as_str().unwrap().to_string(),
        );
        let doc: Value = serde_json::from_slice(&st.manifests[&key]).unwrap();
        let mut out = BTreeMap::new();
        for m in doc["modules"].as_array().unwrap() {
            for o in m["outputs"].as_array().unwrap() {
                out.entry(o["blob_hash"].as_str().unwrap().to_string())
                    .or_insert_with(BTreeSet::new)
                    .insert(m["module"].as_str().unwrap().to_string());
            }
        }
        out
    }
}

impl Drop for MockCas {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn build(cache: &Path, dir: &Path) {
    run_ok(
        cache,
        &["--json", "build", "--audit", "--project-dir", dir.to_str().unwrap()],
        &[],
    );
}

fn push(cache: &Path, dir: &Path, cas: &MockCas) -> Value {
    run_ok(
        cache,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--branch",
            "main",
            "--project-dir",
            dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)],
    )
}

fn clone_cold(src: &Path, dst: &Path) {
    git(
        src.parent().unwrap(),
        &["clone", "-q", src.to_str().unwrap(), dst.to_str().unwrap()],
    );
    assert!(!dst.join(".lake/build").exists());
}

fn olean(dir: &Path, module_rel: &str) -> PathBuf {
    dir.join(format!(".lake/build/lib/lean/{module_rel}.olean"))
}

#[test]
#[cfg(unix)]
fn cas_push_uploads_only_changed_modules_and_cone_pull_fetches_only_the_cone() {
    let tmp = TempDir::new("delta");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);

    // First push uploads every portable blob.
    let p1 = push(&warm, &repo, &cas);
    assert_eq!(p1["transport"], "cas", "{p1}");
    let total = p1["cas"]["blobs"].as_u64().unwrap();
    assert!(total >= 8, "{p1}");
    assert_eq!(p1["cas"]["uploaded_blobs"].as_u64().unwrap(), total);
    assert_eq!(cas.uploaded_blobs().len() as u64, total);

    // Change two leaf modules: only their blobs (plus the aggregating root) are uploaded.
    write_top(&repo, "decide");
    write_side(&repo, 2);
    commit_all(&repo, "c2");
    build(&warm, &repo);
    cas.clear_log();
    let p2 = push(&warm, &repo, &cas);
    let uploaded = cas.uploaded_blobs();
    assert_eq!(
        p2["cas"]["uploaded_blobs"].as_u64().unwrap(),
        uploaded.len() as u64
    );
    assert!(!uploaded.is_empty(), "changed modules must upload: {p2}");
    assert!(
        p2["cas"]["reused_blobs"].as_u64().unwrap() > 0,
        "unchanged modules must be reused: {p2}"
    );
    let owners = cas.blob_modules();
    let touched: BTreeSet<&str> = uploaded
        .iter()
        .flat_map(|h| owners[h].iter().map(String::as_str))
        .collect();
    assert!(
        touched.contains("DemoCas.Top") && touched.contains("DemoCas.Side"),
        "{touched:?}"
    );
    assert!(
        !touched.contains("DemoCas.Base") && !touched.contains("DemoCas.Mid"),
        "unchanged modules re-uploaded: {touched:?}"
    );
    // Re-pushing the same tree is idempotent and uploads nothing.
    cas.clear_log();
    let p3 = push(&warm, &repo, &cas);
    assert_eq!(p3["cas"]["uploaded_blobs"], 0, "{p3}");

    // `--cone DemoCas/Mid.lean` downloads only Base + Mid.
    let cone_dir = tmp.path.join("cone_clone");
    clone_cold(&repo, &cone_dir);
    cas.clear_log();
    let cone_pull = run_ok(
        &tmp.path.join("cone_cache"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cone_dir.to_str().unwrap(),
            "--cone",
            cone_dir.join("DemoCas/Mid.lean").to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(cone_pull["source"], "cas", "{cone_pull}");
    assert_eq!(cone_pull["cas"]["selected_modules"], 2, "{cone_pull}");
    let cone = BTreeSet::from(["DemoCas.Base".to_string(), "DemoCas.Mid".to_string()]);
    let fetched = cas.fetched_blobs();
    assert!(!fetched.is_empty());
    for h in &fetched {
        assert!(
            !owners[h].is_disjoint(&cone),
            "blob {h} of {:?} is outside the cone",
            owners[h]
        );
    }
    let cone_blobs = owners
        .iter()
        .filter(|(_, ms)| !ms.is_disjoint(&cone))
        .count();
    assert_eq!(
        fetched.len(),
        cone_blobs,
        "every cone blob is fetched exactly once"
    );
    assert!(olean(&cone_dir, "DemoCas/Mid").is_file());
    assert!(olean(&cone_dir, "DemoCas/Base").is_file());
    assert!(!olean(&cone_dir, "DemoCas/Top").exists());

    // A full pull hydrates every module; a second pull into the same CAS downloads nothing.
    let full_dir = tmp.path.join("full_clone");
    let full_cache = tmp.path.join("full_cache");
    clone_cold(&repo, &full_dir);
    let full = run_ok(
        &full_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            full_dir.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(full["selection"], "ancestor", "{full}");
    assert_eq!(full["ancestor_distance"], 0, "{full}");
    assert!(
        full["modules_materialized"].as_u64().unwrap() >= 4,
        "{full}"
    );
    for m in ["DemoCas/Base", "DemoCas/Mid", "DemoCas/Top", "DemoCas/Side"] {
        assert!(olean(&full_dir, m).is_file(), "missing {m}");
    }
    let again_dir = tmp.path.join("again_clone");
    clone_cold(&repo, &again_dir);
    cas.clear_log();
    let again = run_ok(
        &full_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            again_dir.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(again["cas"]["downloaded_blobs"], 0, "{again}");
    assert!(cas.fetched_blobs().is_empty());
    assert!(olean(&again_dir, "DemoCas/Top").is_file());
}

#[test]
#[cfg(unix)]
fn scoped_publish_excludes_foreign_modules_and_refuses_a_mismatched_checkout() {
    let tmp = TempDir::new("scope");
    let repo = tmp.path.join("repo");
    let foreign = tmp.path.join("foreign");
    let warm = tmp.path.join("shared_cache");
    let cas = MockCas::start();
    create_demo_project(&foreign);
    write_side(&foreign, 738);
    commit_all(&foreign, "private worktree");
    build(&warm, &foreign);
    let private_hash = blake3::hash(&fs::read(olean(&foreign, "DemoCas/Side")).unwrap())
        .to_hex().to_string();

    create_demo_project(&repo);
    commit_all(&repo, "project to publish");
    build(&warm, &repo);
    let scope = tmp.path.join("scope.json");
    run_ok(&warm, &["cache", "scope", "--repo", REPO, "--project-dir", repo.to_str().unwrap(),
        "--out", scope.to_str().unwrap(), "--json"], &[]);
    let cold = tmp.path.join("checkout");
    clone_cold(&repo, &cold);
    let upload = |dir: &Path| run_turbo(&warm, &["--json", "cache", "push", "--repo", REPO,
        "--project-dir", dir.to_str().unwrap(), "--branch", "main", "--url", &cas.url,
        "--scope", scope.to_str().unwrap()], &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)]);
    assert!(!upload(&foreign).status.success());
    assert!(cas.uploaded_blobs().is_empty());
    let out = upload(&cold);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["transport"], "cas", "{report}");
    assert!(!cas.uploaded_blobs().contains(&private_hash));
    let modules = cas.blob_modules();
    assert!(modules.values().flatten().all(|name| !name.is_empty()));
}

#[test]
#[cfg(unix)]
fn cas_pull_fails_closed_on_tampered_blob_or_manifest() {
    let tmp = TempDir::new("tamper");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);
    let victim = cas
        .blob_modules()
        .into_iter()
        .find(|(_, m)| m.contains("DemoCas.Mid"))
        .map(|(h, _)| h)
        .unwrap();

    cas.state.lock().unwrap().tamper_blob = Some(victim);
    let cold = tmp.path.join("cold");
    clone_cold(&repo, &cold);
    let args = [
        "--json",
        "cache",
        "pull",
        "--repo",
        REPO,
        "--url",
        &cas.url,
        "--project-dir",
        cold.to_str().unwrap(),
    ];
    let out = run_turbo(&tmp.path.join("cold_cache"), &args, &[]);
    assert!(!out.status.success(), "tampered blob must fail the pull");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("BLAKE3 integrity mismatch"), "{stderr}");
    assert!(
        !cold.join(".lake/build").exists(),
        "nothing may be hydrated"
    );

    let mut st = cas.state.lock().unwrap();
    st.tamper_blob = None;
    st.tamper_latest = true;
    drop(st);
    let out = run_turbo(&tmp.path.join("cold_cache2"), &args, &[]);
    assert!(
        !out.status.success(),
        "manifest not matching latest.json must fail"
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("CAS manifest"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
#[cfg(unix)]
fn cas_unavailable_falls_back_to_github_releases() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = TempDir::new("fallback");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    cas.state.lock().unwrap().unsupported = true;
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);

    // A tiny `gh` that stores release assets in a directory.
    let state = tmp.path.join("gh_state");
    let gh = tmp.path.join("bin/gh");
    write_file(
        &gh,
        &format!(
            r#"#!/usr/bin/env python3
import json, shutil, sys
from pathlib import Path
a = sys.argv[1:]
d = Path({state:?}) / a[2]
def flag(n):
    return a[a.index(n) + 1] if n in a else None
if a[1] == "view":
    if not (d / ".created").exists():
        sys.stderr.write("release not found\n"); sys.exit(1)
    print(json.dumps({{"assets": [{{"name": p.name}} for p in d.iterdir() if not p.name.startswith(".")]}}))
elif a[1] == "create":
    d.mkdir(parents=True, exist_ok=True); (d / ".created").write_text("x")
elif a[1] == "upload":
    for f in a[3:]:
        if Path(f).is_file(): shutil.copy2(f, d / Path(f).name)
elif a[1] == "download":
    src = d / flag("--pattern")
    if not src.is_file():
        sys.stderr.write("no assets match\n"); sys.exit(1)
    shutil.copy2(src, flag("--output"))
"#,
            state = state.to_string_lossy()
        ),
    );
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    let gh_s = gh.to_string_lossy().to_string();

    let pushed = run_ok(
        &warm,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            repo.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_GH_BIN", &gh_s),
            ("LEANCI_CACHE_PROXY_TOKEN", TOKEN),
        ],
    );
    assert_eq!(pushed["transport"], "github_release", "{pushed}");
    assert!(state.join("turbo-lean-cache/latest.json").is_file());

    let cold = tmp.path.join("cold");
    clone_cold(&repo, &cold);
    let pulled = run_ok(
        &tmp.path.join("cold_cache"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GH_BIN", &gh_s)],
    );
    assert_ne!(pulled["source"], "cas", "{pulled}");
    assert!(
        pulled["modules_materialized"].as_u64().unwrap() >= 4,
        "{pulled}"
    );
    assert!(cas
        .log()
        .iter()
        .any(|l| l.contains("/refs/main/latest.json")));
}

#[test]
#[cfg(unix)]
fn fork_pr_cannot_redirect_auto_pull_cas_url_under_pinned_base() {
    let tmp = TempDir::new("fork");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let good = MockCas::start();
    let evil = MockCas::start();
    create_demo_project(&repo);
    write_file(
        &repo.join("turbo-lean.toml"),
        &format!(
            "[cache]\nauto_pull = true\nrepo = \"{REPO}\"\nurl = \"{}\"\n",
            good.url
        ),
    );
    let base = commit_all(&repo, "base");
    build(&warm, &repo);
    push(&warm, &repo, &good);

    // The PR rewrites `[cache] url` to an attacker endpoint on a cold checkout.
    let pr = tmp.path.join("pr");
    clone_cold(&repo, &pr);
    write_file(
        &pr.join("turbo-lean.toml"),
        &format!(
            "[cache]\nauto_pull = true\nrepo = \"evil/fork\"\nurl = \"{}\"\n",
            evil.url
        ),
    );
    good.clear_log();
    let out = run_turbo(
        &tmp.path.join("pr_cache"),
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            pr.to_str().unwrap(),
            "--base",
            &base,
        ],
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        evil.log().is_empty(),
        "PR-controlled CAS url was contacted: {:?}\n{stderr}",
        evil.log()
    );
    assert!(
        good.log()
            .iter()
            .any(|l| l.contains("/repos/Th0rgal/demo-cas/refs/main/latest.json")),
        "base-pinned CAS url must be used: {:?}\n{stderr}",
        good.log()
    );
}

#[test]
#[cfg(unix)]
fn tokens_are_never_sent_to_a_working_tree_cas_url_but_are_to_explicit_ones() {
    let tmp = TempDir::new("creds");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);
    cas.state.lock().unwrap().require_read_auth = true;

    // A checked-out `[cache] url` (which a PR could have written) never receives the token.
    let cold = tmp.path.join("cold");
    clone_cold(&repo, &cold);
    write_file(
        &cold.join("turbo-lean.toml"),
        &format!("[cache]\nrepo = \"{REPO}\"\nurl = \"{}\"\n", cas.url),
    );
    cas.state.lock().unwrap().authed_requests = 0;
    let out = run_turbo(
        &tmp.path.join("c1"),
        &[
            "--json",
            "cache",
            "pull",
            "--project-dir",
            cold.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)],
    );
    assert_eq!(
        cas.state.lock().unwrap().authed_requests,
        0,
        "token leaked to working-tree url"
    );
    assert!(cas
        .log()
        .iter()
        .any(|l| l.contains("/refs/main/latest.json")));
    let _ = out;

    // The same endpoint chosen explicitly (`--url`) gets the token after the anonymous 401.
    let pulled = run_ok(
        &tmp.path.join("c2"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)],
    );
    assert_eq!(pulled["source"], "cas", "{pulled}");
    assert!(cas.state.lock().unwrap().authed_requests > 0);
}

#[test]
#[cfg(unix)]
fn env_only_cas_push_still_publishes_releases_and_refused_push_falls_back() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = TempDir::new("envpush");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    let state = tmp.path.join("gh_state");
    let gh = tmp.path.join("bin/gh");
    write_file(
        &gh,
        &format!(
            r#"#!/usr/bin/env python3
import json, shutil, sys
from pathlib import Path
a = sys.argv[1:]
d = Path({state:?}) / a[2]
if a[1] == "view":
    if not (d / ".created").exists():
        sys.stderr.write("release not found\n"); sys.exit(1)
    print(json.dumps({{"assets": [{{"name": p.name}} for p in d.iterdir() if not p.name.startswith(".")]}}))
elif a[1] == "create":
    d.mkdir(parents=True, exist_ok=True); (d / ".created").write_text("x")
elif a[1] == "upload":
    for f in a[3:]:
        if Path(f).is_file(): shutil.copy2(f, d / Path(f).name)
"#,
            state = state.to_string_lossy()
        ),
    );
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    let gh_s = gh.to_string_lossy().to_string();

    // `LEANCI_CACHE_PROXY_URL` alone: chunked CAS push *and* the usual GitHub Release.
    let pushed = run_ok(
        &warm,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            REPO,
            "--project-dir",
            repo.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_GH_BIN", &gh_s),
            ("LEANCI_CACHE_PROXY_URL", &cas.url),
            ("LEANCI_CACHE_PROXY_TOKEN", TOKEN),
        ],
    );
    assert_eq!(pushed["transport"], "github_release", "{pushed}");
    assert!(pushed["cas"]["blobs"].as_u64().unwrap() > 0, "{pushed}");
    assert!(state.join("turbo-lean-cache/latest.json").is_file());
    assert!(!cas.state.lock().unwrap().manifests.is_empty());

    // A CAS that refuses our credentials (no token -> 401) falls back to Releases.
    let fallback = run_ok(
        &warm,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            repo.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GH_BIN", &gh_s)],
    );
    assert_eq!(fallback["transport"], "github_release", "{fallback}");
    assert!(
        fallback["proxy_warning"]
            .as_str()
            .unwrap_or("")
            .contains("401"),
        "{fallback}"
    );
}

#[test]
#[cfg(unix)]
fn audience_override_never_applies_to_working_tree_urls_and_drops_fall_back() {
    let tmp = TempDir::new("aud");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);

    // Working-tree `[cache] url` + Actions OIDC + an audience override for cas.lean.ci:
    // the token minted for this endpoint is scoped to *its* origin, never cas.lean.ci.
    cas.state.lock().unwrap().require_read_auth = true;
    let cold = tmp.path.join("cold");
    clone_cold(&repo, &cold);
    write_file(
        &cold.join("turbo-lean.toml"),
        &format!("[cache]\nrepo = \"{REPO}\"\nurl = \"{}\"\n", cas.url),
    );
    let oidc_url = format!("{}/oidc", cas.url);
    let _ = run_turbo(
        &tmp.path.join("c1"),
        &[
            "--json",
            "cache",
            "pull",
            "--project-dir",
            cold.to_str().unwrap(),
        ],
        &[
            ("ACTIONS_ID_TOKEN_REQUEST_URL", &oidc_url),
            ("ACTIONS_ID_TOKEN_REQUEST_TOKEN", "req"),
            ("LEANCI_CAS_OIDC_AUDIENCE", "https://cas.lean.ci"),
        ],
    );
    let auds = cas.state.lock().unwrap().oidc_audiences.clone();
    assert!(
        !auds.is_empty(),
        "OIDC token should be requested after the 401"
    );
    assert!(
        auds.iter().all(|a| a == &cas.url),
        "audience must be the endpoint origin, got {auds:?}"
    );

    // A connection dropped mid-blob is a transport failure: fall back, don't cry tamper.
    {
        let mut st = cas.state.lock().unwrap();
        st.require_read_auth = false;
        st.truncate_blob = st.blobs.keys().next().cloned();
    }
    let cold2 = tmp.path.join("cold2");
    clone_cold(&repo, &cold2);
    let out = run_turbo(
        &tmp.path.join("c2"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold2.to_str().unwrap(),
        ],
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("download interrupted"), "{stderr}");
    assert!(!stderr.contains("BLAKE3 integrity mismatch"), "{stderr}");
}

// --------------------------------------------------------------------------- dependency cones

/// A project requiring the git-pinned package `dep_cas` (checked out at its pinned revision in
/// `.lake/packages/dep_cas`), with `[cache] dep_cones = true` committed.
fn create_dep_cone_project(root: &Path) -> PathBuf {
    let tc =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"))
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|_| "leanprover/lean4:v4.36.0".to_string());
    let origin = root.join("dep_origin");
    write_file(&origin.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &origin.join("lakefile.toml"),
        "name = \"dep_cas\"\ndefaultTargets = [\"DepCas\"]\n\n[[lean_lib]]\nname = \"DepCas\"\n",
    );
    write_file(&origin.join("DepCas.lean"), "import DepCas.Base\n");
    write_file(
        &origin.join("DepCas/Base.lean"),
        "def depConeSeed : Nat := 7731\n",
    );
    let rev = commit_all(&origin, "dep");
    let repo = root.join("repo");
    write_file(&repo.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &repo.join("lakefile.toml"),
        &format!(
            "name = \"demo_dep\"\ndefaultTargets = [\"DemoDep\"]\n\n[[require]]\nname = \"dep_cas\"\ngit = {:?}\nrev = {rev:?}\n\n[[lean_lib]]\nname = \"DemoDep\"\n",
            origin.to_string_lossy()
        ),
    );
    write_file(
        &repo.join("lake-manifest.json"),
        &json!({
            "version": "1.1.0",
            "packagesDir": ".lake/packages",
            "name": "demo_dep",
            "lakeDir": ".lake",
            "packages": [{
                "type": "git", "scope": "", "name": "dep_cas", "manifestFile": "lake-manifest.json",
                "rev": rev, "inherited": false, "configFile": "lakefile.toml", "inputRev": rev,
                "url": origin.to_string_lossy()
            }]
        })
        .to_string(),
    );
    write_file(
        &repo.join("turbo-lean.toml"),
        &format!("[cache]\nrepo = {REPO:?}\ndep_cones = true\n"),
    );
    write_file(&repo.join(".gitignore"), ".lake/\n");
    write_file(&repo.join("DemoDep.lean"), "import DemoDep.Use\n");
    write_file(
        &repo.join("DemoDep/Use.lean"),
        "import DepCas.Base\ntheorem use_seed : depConeSeed = 7731 := rfl\n",
    );
    commit_all(&repo, "c1");
    checkout_dep(&origin, &repo, &rev);
    repo
}

fn checkout_dep(origin: &Path, project: &Path, rev: &str) {
    let dst = project.join(".lake/packages/dep_cas");
    fs::create_dir_all(dst.parent().unwrap()).unwrap();
    git(
        origin.parent().unwrap(),
        &["clone", "-q", origin.to_str().unwrap(), dst.to_str().unwrap()],
    );
    git(&dst, &["checkout", "-q", rev]);
}

#[test]
#[cfg(unix)]
fn cas_dep_cones_publish_on_trusted_push_and_install_on_pinned_untrusted_pull() {
    let tmp = TempDir::new("dep_cones");
    let repo = create_dep_cone_project(&tmp.path);
    let origin = tmp.path.join("dep_origin");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    build(&warm, &repo);

    // The trusted producer publishes the dependency module it compiled and audited.
    let pushed = push(&warm, &repo, &cas);
    assert_eq!(pushed["cas"]["dep_cone_modules"].as_u64(), Some(1), "{pushed}");
    let doc: Value = {
        let st = cas.state.lock().unwrap();
        let tree12 = st.latest["main"]["entries"][0]["tree12"]
            .as_str()
            .unwrap()
            .to_string();
        serde_json::from_slice(&st.manifests[&("main".to_string(), tree12)]).unwrap()
    };
    let entry = doc["modules"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["module"] == "DepConePack.s0")
        .expect("dependency cone pack shard entry")
        .clone();
    assert_eq!(entry["action"]["output_manifest_hash"].as_str().unwrap().len(), 64);
    assert!(entry["outputs"]
        .as_array()
        .unwrap()
        .iter()
        .any(|o| o["rel_path"] == "thm:dep_cone_pack_v1/0" && o["kind"] == "receipt"));

    // A fresh consumer: a cold clone with only the dependency's sources.
    let cold = tmp.path.join("cold");
    clone_cold(&repo, &cold);
    let rev = git(&origin, &["rev-parse", "HEAD"]);
    checkout_dep(&origin, &cold, &rev);
    let pull = |cache: &Path, extra: &[&str]| -> Value {
        let mut args = vec![
            "--json",
            "cache",
            "pull",
            "--trust-domain",
            "untrusted",
            "--url",
            &cas.url,
            "--project-dir",
            cold.to_str().unwrap(),
        ];
        args.extend_from_slice(extra);
        run_ok(cache, &args, &[])
    };

    // Untrusted, with only the working tree's `[cache]` (which a pull request controls): no cone.
    let unpinned = pull(&tmp.path.join("unpinned_cache"), &["--repo", REPO]);
    assert!(unpinned.get("dep_cones").is_none(), "{unpinned}");

    // Untrusted, with `[cache]` pinned at a trusted revision: the cone is installed and the
    // replay authority recorded.
    let consumer = tmp.path.join("consumer_cache");
    let pinned = pull(&consumer, &["--base", "HEAD"]);
    assert_eq!(pinned["dep_cones"]["modules"].as_u64(), Some(1), "{pinned}");
    assert_eq!(pinned["dep_cones"]["replay_authority_rows"].as_u64(), Some(1), "{pinned}");

    // The untrusted build takes the dependency from the cone instead of building it.
    let out = run_turbo(
        &consumer,
        &[
            "--json",
            "build",
            "--trust-domain",
            "untrusted",
            "--project-dir",
            cold.to_str().unwrap(),
        ],
        &[],
    );
    let text = String::from_utf8_lossy(&out.stdout).to_string()
        + &String::from_utf8_lossy(&out.stderr);
    if !out.status.success() && text.contains("working bubblewrap") {
        return;
    }
    assert!(out.status.success(), "{text}");
    let rep: Value = serde_json::from_slice(&out.stdout).expect("build JSON");
    // Only the two root modules are DAG nodes: the dependency is an external from its cone.
    assert_eq!(rep["modules_total"].as_u64(), Some(2), "{rep}");
    assert!(cold
        .join(".lake/packages/dep_cas/.lake/build/lib/lean/DepCas/Base.olean")
        .is_file());
}

#[test]
#[cfg(unix)]
fn cas_push_retries_transient_blob_upload_500() {
    let tmp = TempDir::new("retry_500");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);

    cas.state.lock().unwrap().transient_put_500s = 2;
    let pushed = push(&warm, &repo, &cas);
    assert_eq!(pushed["transport"], "cas", "{pushed}");
    assert_eq!(cas.state.lock().unwrap().transient_put_500s, 0);
    let put_calls = cas
        .log()
        .iter()
        .filter(|l| l.starts_with("PUT /v1/cas/blobs/"))
        .count();
    let unique_blobs = cas.uploaded_blobs().len();
    assert_eq!(put_calls, unique_blobs + 2, "expected 2 retried PUTs");
}

fn hex_encode_32(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn ed25519_test_keypair(seed_byte: u8) -> (String, String) {
    let seed = [seed_byte; 32];
    let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    (hex_encode_32(&seed), hex_encode_32(&pk))
}

fn assert_zero_symlinks_under(root: &Path) {
    for ent in walkdir::WalkDir::new(root) {
        let ent = ent.unwrap();
        let meta = fs::symlink_metadata(ent.path()).unwrap();
        assert!(
            !meta.file_type().is_symlink(),
            "internal store violated #882 O_NOFOLLOW no-symlink invariant at {}",
            ent.path().display()
        );
    }
}

#[test]
#[cfg(unix)]
fn cas_batch_stream_roundtrip_omitted_blob_fallback_and_tamper_rejection() {
    let tmp = TempDir::new("batch_stream");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    cas.state.lock().unwrap().batch_stream_enabled = true;
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);

    // 1. Full `POST /v1/cas/blobs/batch-stream` (`LCASB01\n`) hit: 0 per-blob GETs.
    let cold1 = tmp.path.join("cold1");
    clone_cold(&repo, &cold1);
    cas.clear_log();
    let pulled1 = run_ok(
        &tmp.path.join("cache1"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold1.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(pulled1["source"], "cas", "{pulled1}");
    assert!(pulled1["cas"]["downloaded_blobs"].as_u64().unwrap() >= 8, "{pulled1}");
    assert!(
        cas.log().iter().any(|l| l == "POST /v1/cas/blobs/batch-stream"),
        "expected batch-stream POST in {:?}",
        cas.log()
    );
    assert!(
        cas.fetched_blobs().is_empty(),
        "batch-stream hit must perform 0 single-blob GETs, got {:?}",
        cas.fetched_blobs()
    );
    assert!(olean(&cold1, "DemoCas/Top").is_file());

    // 2. Omitted blob in `batch-stream` seamlessly falls back to `GET /v1/cas/blobs/{hash}` for ONLY that blob.
    let omitted = cas
        .blob_modules()
        .into_iter()
        .find(|(_, ms)| ms.contains("DemoCas.Mid"))
        .map(|(h, _)| h)
        .unwrap();
    cas.state.lock().unwrap().batch_stream_omit_blob = Some(omitted.clone());
    let cold2 = tmp.path.join("cold2");
    clone_cold(&repo, &cold2);
    cas.clear_log();
    let pulled2 = run_ok(
        &tmp.path.join("cache2"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold2.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(pulled2["source"], "cas", "{pulled2}");
    assert_eq!(
        cas.fetched_blobs(),
        BTreeSet::from([omitted.clone()]),
        "only the omitted blob should fall back to single GET"
    );
    assert!(olean(&cold2, "DemoCas/Mid").is_file());

    // 3. Corrupt frame payload inside `LCASB01\n` fails closed on BLAKE3 verification and hydrates nothing.
    {
        let mut st = cas.state.lock().unwrap();
        st.batch_stream_omit_blob = None;
        st.batch_stream_tamper_blob = Some(omitted);
    }
    let cold3 = tmp.path.join("cold3");
    clone_cold(&repo, &cold3);
    let out3 = run_turbo(
        &tmp.path.join("cache3"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold3.to_str().unwrap(),
        ],
        &[],
    );
    assert!(!out3.status.success(), "tampered batch-stream frame must fail closed");
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(stderr3.contains("BLAKE3 integrity mismatch"), "{stderr3}");
    assert!(!cold3.join(".lake/build").exists(), "corrupt stream must not hydrate .lake/build");
}

#[test]
#[cfg(unix)]
fn ro_cas_dir_zero_http_hit_no_internal_symlinks_and_o_nofollow_symlink_rejection() {
    let tmp = TempDir::new("ro_cas_dir");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    cas.state.lock().unwrap().batch_stream_enabled = true;
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);

    // Populate colon-separated external RO CAS roots: first half sharded `<dir>/<h[0..2]>/<h>`,
    // second half flat `<dir>/<h>`, all raw uncompressed bytes.
    let ro_sharded = tmp.path.join("ro_sharded");
    let ro_flat = tmp.path.join("ro_flat");
    fs::create_dir_all(&ro_sharded).unwrap();
    fs::create_dir_all(&ro_flat).unwrap();
    let all_blobs: Vec<(String, Vec<u8>)> = {
        let st = cas.state.lock().unwrap();
        st.blobs
            .iter()
            .map(|(h, z)| (h.clone(), zstd::stream::decode_all(&z[..]).unwrap()))
            .collect()
    };
    assert!(all_blobs.len() >= 8);
    let first_hash = all_blobs[0].0.clone();
    for (idx, (h, raw)) in all_blobs.iter().enumerate() {
        if idx % 2 == 0 {
            let shard = ro_sharded.join(&h[..2]);
            fs::create_dir_all(&shard).unwrap();
            fs::write(shard.join(h), raw).unwrap();
        } else {
            fs::write(ro_flat.join(h), raw).unwrap();
        }
    }
    let ro_env = format!("{}:{}", ro_sharded.display(), ro_flat.display());

    let cold1 = tmp.path.join("cold1");
    let cache1 = tmp.path.join("cache1");
    clone_cold(&repo, &cold1);
    cas.clear_log();
    let pulled = run_ok(
        &cache1,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold1.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_RO_CAS_DIR", &ro_env)],
    );
    assert_eq!(pulled["source"], "cas", "{pulled}");
    assert_eq!(pulled["cas"]["downloaded_blobs"], 0, "RO CAS hit must do 0 HTTP blob downloads: {pulled}");
    assert!(
        !cas.log().iter().any(|l| l.contains("/v1/cas/blobs/")),
        "RO CAS hit must not issue batch-stream or single-blob HTTP requests: {:?}",
        cas.log()
    );
    assert_zero_symlinks_under(&cache1);
    assert!(olean(&cold1, "DemoCas/Top").is_file());

    // Replace one blob in `ro_sharded` with a symlink -> `O_NOFOLLOW` (#882) must reject fail-closed!
    let victim_path = ro_sharded.join(&first_hash[..2]).join(&first_hash);
    let outside_target = tmp.path.join("outside_blob_target");
    fs::write(&outside_target, &all_blobs[0].1).unwrap();
    fs::remove_file(&victim_path).unwrap();
    std::os::unix::fs::symlink(&outside_target, &victim_path).unwrap();

    let cold2 = tmp.path.join("cold2");
    clone_cold(&repo, &cold2);
    let out_sym = run_turbo(
        &tmp.path.join("cache2"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold2.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_RO_CAS_DIR", &ro_env)],
    );
    assert!(!out_sym.status.success(), "symlink inside TURBO_LEAN_RO_CAS_DIR must fail closed");
    assert!(!cold2.join(".lake/build").exists(), "symlink rejection must not hydrate .lake/build");
}

#[test]
#[cfg(unix)]
fn remote_ed25519_authority_push_pull_roundtrip_404_ignore_and_untrusted_key_rejection() {
    let tmp = TempDir::new("remote_auth");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    let (sk_a, pk_a) = ed25519_test_keypair(0x41);
    let (_sk_b, pk_b) = ed25519_test_keypair(0x79);

    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);

    // 1. `cache push` with `TURBO_LEAN_PACK_SIGNING_KEY` exports & PUTs `/authority/{tree12}.auth`.
    let pushed = run_ok(
        &warm,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--branch",
            "main",
            "--project-dir",
            repo.to_str().unwrap(),
        ],
        &[
            ("LEANCI_CACHE_PROXY_TOKEN", TOKEN),
            ("TURBO_LEAN_PACK_SIGNING_KEY", &sk_a),
        ],
    );
    assert_eq!(pushed["transport"], "cas", "{pushed}");
    assert!(
        pushed["cas"]["authority_entries_published"]
            .as_u64()
            .unwrap_or(0)
            >= 5,
        "{pushed}"
    );
    assert!(
        cas.log()
            .iter()
            .any(|l| l.starts_with("PUT /v1/cas/repos/Th0rgal/demo-cas/authority/") && l.contains(".auth")),
        "expected authority PUT in {:?}",
        cas.log()
    );

    // 2. `cache pull` on cold clone with matching `TURBO_LEAN_PACK_TRUSTED_PUBKEY=pk_a` imports authority rows.
    let cold_ok = tmp.path.join("cold_ok");
    clone_cold(&repo, &cold_ok);
    let pulled_ok = run_ok(
        &tmp.path.join("cache_ok"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold_ok.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert_eq!(pulled_ok["source"], "cas", "{pulled_ok}");
    assert!(
        pulled_ok["cas"]["authority_entries_imported"]
            .as_u64()
            .unwrap_or(0)
            >= 4,
        "expected imported authority rows: {pulled_ok}"
    );

    // 3. `cache pull` with untrusted key `pk_b` fails closed!
    let cold_bad_key = tmp.path.join("cold_bad_key");
    clone_cold(&repo, &cold_bad_key);
    let out_bad_key = run_turbo(
        &tmp.path.join("cache_bad_key"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold_bad_key.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_b)],
    );
    assert!(
        !out_bad_key.status.success(),
        "untrusted pubkey must reject authority bundle fail-closed"
    );
    assert!(!cold_bad_key.join(".lake/build").exists());

    // 4. Tampered authority bundle bytes fail closed even under `pk_a`!
    cas.state.lock().unwrap().tamper_authority = true;
    let cold_tamper = tmp.path.join("cold_tamper");
    clone_cold(&repo, &cold_tamper);
    let out_tamper = run_turbo(
        &tmp.path.join("cache_tamper"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas.url,
            "--project-dir",
            cold_tamper.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert!(!out_tamper.status.success(), "tampered .auth bundle must fail closed");

    // 5. Missing `/authority/{tree12}.auth` (HTTP 404) on an unsigned push is ignored gracefully.
    let cas_unsigned = MockCas::start();
    push(&warm, &repo, &cas_unsigned);
    let cold_404 = tmp.path.join("cold_404");
    clone_cold(&repo, &cold_404);
    let pulled_404 = run_ok(
        &tmp.path.join("cache_404"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            REPO,
            "--url",
            &cas_unsigned.url,
            "--project-dir",
            cold_404.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert_eq!(pulled_404["source"], "cas", "{pulled_404}");
    assert!(pulled_404["cas"]["authority_entries_imported"].is_null(), "{pulled_404}");
}

#[test]
#[cfg(unix)]
fn decl_cone_impact_cli_prop_irrelevance_vs_def_body_propagation() {
    let tmp = TempDir::new("decl_cone");
    let repo = tmp.path.join("repo");
    let cache = tmp.path.join("cache");
    create_demo_project(&repo);
    write_file(
        &repo.join("DemoCas/Base.lean"),
        concat!(
            "namespace DemoCas.Base\n",
            "def baseVal (n : Nat) : Nat := n + 1\n",
            "def untouchedVal : Nat := 99\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := by rfl\n",
            "end DemoCas.Base\n",
        ),
    );
    write_file(
        &repo.join("DemoCas/Mid.lean"),
        concat!(
            "import DemoCas.Base\n",
            "namespace DemoCas.Mid\n",
            "def midVal (n : Nat) : Nat := DemoCas.Base.baseVal n + 2\n",
            "theorem midThm (n : Nat) : DemoCas.Base.baseVal n = n + 1 := DemoCas.Base.baseThm n\n",
            "end DemoCas.Mid\n",
        ),
    );
    write_file(
        &repo.join("DemoCas/Side.lean"),
        concat!(
            "import DemoCas.Base\n",
            "namespace DemoCas.Side\n",
            "def sideUntouched : Nat := DemoCas.Base.untouchedVal + 7\n",
            "end DemoCas.Side\n",
        ),
    );
    commit_all(&repo, "baseline");

    // 1. Tactic-only proof edit on `Prop` theorem `baseThm`: 0 downstream module invalidation!
    write_file(
        &repo.join("DemoCas/Base.lean"),
        concat!(
            "namespace DemoCas.Base\n",
            "def baseVal (n : Nat) : Nat := n + 1\n",
            "def untouchedVal : Nat := 99\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := Eq.refl (baseVal n)\n",
            "end DemoCas.Base\n",
        ),
    );
    let rep_prop = run_ok(
        &cache,
        &[
            "--json",
            "impact",
            repo.join("DemoCas/Base.lean").to_str().unwrap(),
            "--project-dir",
            repo.to_str().unwrap(),
            "--decl-cone",
        ],
        &[],
    );
    assert_eq!(
        rep_prop["decl_cone"]["exported_changed_decls"],
        json!([]),
        "{rep_prop}"
    );
    assert_eq!(
        rep_prop["affected_modules"],
        json!(["DemoCas.Base"]),
        "Prop proof edit must not invalidate downstream modules: {rep_prop}"
    );

    // 2. Computational `def baseVal` body edit (keeping `def baseVal (n : Nat) : Nat` signature identical!):
    // invalidates `DemoCas.Mid` (`DemoCas.Top`, `DemoCas`), while pruning `DemoCas.Side` (which only uses `untouchedVal`)!
    write_file(
        &repo.join("DemoCas/Base.lean"),
        concat!(
            "namespace DemoCas.Base\n",
            "def baseVal (n : Nat) : Nat := (n + 1) + 0\n",
            "def untouchedVal : Nat := 99\n",
            "theorem baseThm (n : Nat) : baseVal n = n + 1 := by rfl\n",
            "end DemoCas.Base\n",
        ),
    );
    let rep_def = run_ok(
        &cache,
        &[
            "--json",
            "impact",
            repo.join("DemoCas/Base.lean").to_str().unwrap(),
            "--project-dir",
            repo.to_str().unwrap(),
            "--decl-cone",
        ],
        &[],
    );
    assert_eq!(
        rep_def["decl_cone"]["exported_changed_decls"],
        json!(["DemoCas.Base.baseVal"]),
        "{rep_def}"
    );
    let affected: BTreeSet<&str> = rep_def["affected_modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        affected.contains("DemoCas.Base") && affected.contains("DemoCas.Mid"),
        "Mid uses baseVal so it must be invalidated: {rep_def}"
    );
    assert!(
        !affected.contains("DemoCas.Side"),
        "Side only uses untouchedVal so DeclConeIndex must prune it: {rep_def}"
    );
}

#[test]
#[cfg(unix)]
fn stage4_signed_receipt_cas_hit_404_miss_and_tamper_or_untrusted_key_rejection() {
    let tmp = TempDir::new("stage4_receipt");
    let cache = tmp.path.join("cache");
    let cas = MockCas::start();
    let (sk_a, pk_a) = ed25519_test_keypair(0x22);
    let (_sk_b, pk_b) = ed25519_test_keypair(0x33);
    let target_b3 = "a1".repeat(32);
    let policy_b3 = "b2".repeat(32);

    // 1. Lookup before publish -> 404 clean miss (`hit: false`).
    let miss = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "receipt-pull",
            "--url",
            &cas.url,
            "--target-blake3",
            &target_b3,
            "--policy-blake3",
            &policy_b3,
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert_eq!(miss["hit"], false, "{miss}");
    let key = miss["receipt_key"].as_str().unwrap().to_string();
    assert_eq!(key.len(), 64);

    // 2. Publish signed Stage-4 receipt -> verified hit under `pk_a`.
    let pushed = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "receipt-push",
            "--url",
            &cas.url,
            "--target-blake3",
            &target_b3,
            "--policy-blake3",
            &policy_b3,
            "--summary",
            "stage4-verified-ok",
        ],
        &[
            ("LEANCI_CACHE_PROXY_TOKEN", TOKEN),
            ("TURBO_LEAN_PACK_SIGNING_KEY", &sk_a),
        ],
    );
    assert_eq!(pushed["published"], true, "{pushed}");
    assert_eq!(pushed["receipt_key"], key);

    let hit = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "receipt-pull",
            "--url",
            &cas.url,
            "--target-blake3",
            &target_b3,
            "--policy-blake3",
            &policy_b3,
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert_eq!(hit["hit"], true, "{hit}");
    assert_eq!(hit["status"], "pass", "{hit}");
    assert_eq!(hit["summary"], "stage4-verified-ok", "{hit}");

    // 3. Untrusted pubkey `pk_b` fails closed!
    let bad_pk = run_turbo(
        &cache,
        &[
            "--json",
            "cache",
            "receipt-pull",
            "--url",
            &cas.url,
            "--target-blake3",
            &target_b3,
            "--policy-blake3",
            &policy_b3,
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_b)],
    );
    assert!(!bad_pk.status.success(), "untrusted pubkey must reject Stage-4 receipt");

    // 4. Tampered receipt payload fails closed even under `pk_a`!
    cas.state.lock().unwrap().tamper_receipt = true;
    let tampered = run_turbo(
        &cache,
        &[
            "--json",
            "cache",
            "receipt-pull",
            "--url",
            &cas.url,
            "--target-blake3",
            &target_b3,
            "--policy-blake3",
            &policy_b3,
        ],
        &[("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_a)],
    );
    assert!(!tampered.status.success(), "tampered Stage-4 receipt must fail closed");
}

#[test]
#[cfg(unix)]
fn rbe_remote_elaboration_weighted_priority_and_503_or_vsock_local_fallback() {
    let tmp = TempDir::new("rbe_remote");
    let repo = tmp.path.join("repo");
    let warm = tmp.path.join("warm_cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");
    build(&warm, &repo);
    push(&warm, &repo, &cas);

    // Populate mock `/v1/rbe/actions` from the pushed CAS manifest's verified `.olean` / `.ilean` blobs.
    {
        let mut st = cas.state.lock().unwrap();
        let tree12 = st.latest["main"]["entries"][0]["tree12"]
            .as_str()
            .unwrap()
            .to_string();
        let doc: Value = serde_json::from_slice(&st.manifests[&("main".to_string(), tree12)]).unwrap();
        for m in doc["modules"].as_array().unwrap() {
            let mod_name = m["module"].as_str().unwrap().to_string();
            let mut ol = None;
            let mut il = None;
            for o in m["outputs"].as_array().unwrap() {
                let rel = o["rel_path"].as_str().unwrap();
                let h = o["blob_hash"].as_str().unwrap().to_string();
                if rel.ends_with(".olean") {
                    ol = Some(h);
                } else if rel.ends_with(".ilean") {
                    il = Some(h);
                }
            }
            if let Some(ol_h) = ol {
                st.rbe_artifacts.insert(mod_name, (ol_h, il));
            }
        }
        st.rbe_status = 200;
    }

    // 1. `--remote <mock_url>`: dispatches actions with `priority_weight_ms > 0` (`R-15`) and verifies
    // returned `.olean` artifacts via `--audit` local kernel replay!
    let cold_hit = tmp.path.join("cold_hit");
    clone_cold(&repo, &cold_hit);
    let rep_hit = run_ok(
        &tmp.path.join("rbe_hit_cache"),
        &[
            "--json",
            "build",
            "--audit",
            "--remote",
            &cas.url,
            "--project-dir",
            cold_hit.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &cas.url)],
    );
    assert_eq!(rep_hit["status"], "built", "{rep_hit}");
    assert_eq!(rep_hit["audited"], true, "{rep_hit}");
    assert!(
        rep_hit["rbe_remote_hits"].as_u64().unwrap_or(0) >= 4,
        "expected >= 4 remote RBE module hits: {rep_hit}"
    );
    {
        let st = cas.state.lock().unwrap();
        assert!(!st.rbe_requests.is_empty());
        for req in &st.rbe_requests {
            assert!(
                req["priority_weight_ms"].as_u64().unwrap_or(0) > 0,
                "R-15 priority_weight_ms must be > 0: {req}"
            );
        }
    }

    // 2. HTTP `503` on `/v1/rbe/actions` falls back immediately to local compilation (`R-14`) and succeeds!
    cas.state.lock().unwrap().rbe_status = 503;
    let cold_503 = tmp.path.join("cold_503");
    clone_cold(&repo, &cold_503);
    let rep_503 = run_ok(
        &tmp.path.join("rbe_503_cache"),
        &[
            "--json",
            "build",
            "--audit",
            "--remote",
            &cas.url,
            "--project-dir",
            cold_503.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(rep_503["status"], "built", "{rep_503}");
    assert!(
        rep_503["rbe_local_fallbacks"].as_u64().unwrap_or(0) >= 4,
        "expected local fallbacks on RBE 503: {rep_503}"
    );
    assert!(olean(&cold_503, "DemoCas/Top").is_file());

    // 3. Unreachable `vsock://2:65530` endpoint also falls back cleanly to local compilation.
    let cold_vsock = tmp.path.join("cold_vsock");
    clone_cold(&repo, &cold_vsock);
    let rep_vsock = run_ok(
        &tmp.path.join("rbe_vsock_cache"),
        &[
            "--json",
            "build",
            "--remote",
            "vsock://2:65530",
            "--project-dir",
            cold_vsock.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(rep_vsock["status"], "built", "{rep_vsock}");
    assert!(rep_vsock["rbe_local_fallbacks"].as_u64().unwrap_or(0) >= 4, "{rep_vsock}");
}

#[test]
#[cfg(unix)]
fn zero_trust_proof_subgoal_cas_kernel_accepts_valid_and_rejects_bogus_witnesses() {
    let tmp = TempDir::new("proof_cas");
    let repo = tmp.path.join("repo");
    let cache = tmp.path.join("cache");
    let cas = MockCas::start();
    create_demo_project(&repo);
    commit_all(&repo, "c1");

    let goal_stored = "∀ (x y : Nat), x + y = y + x";
    let goal_alpha_equiv = "∀ (a b : Nat), a + b = b + a";
    let decl_sig = "theorem comm_demo (a b : Nat) : a + b = b + a";

    // 1. Store a valid proof witness (`Nat.add_comm a b`) and verify under alpha-equivalent goal key!
    let stored_ok = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "proof-store",
            "--url",
            &cas.url,
            "--project-dir",
            repo.to_str().unwrap(),
            "--goal",
            goal_stored,
            "--witness",
            "Nat.add_comm a b",
        ],
        &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)],
    );
    assert_eq!(stored_ok["stored"], true, "{stored_ok}");
    let goal_key = stored_ok["goal_key"].as_str().unwrap().to_string();

    let verified_ok = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "proof-verify",
            "--url",
            &cas.url,
            "--project-dir",
            repo.to_str().unwrap(),
            "--goal",
            goal_alpha_equiv,
            "--decl-name",
            "comm_demo",
            "--decl-signature",
            decl_sig,
        ],
        &[],
    );
    assert_eq!(verified_ok["goal_key"], goal_key, "alpha-normalized goal key must match");
    assert_eq!(verified_ok["hit"], true, "{verified_ok}");
    assert_eq!(verified_ok["accepted"], true, "valid witness must be accepted by Lean kernel: {verified_ok}");

    // 2. Bogus proof witnesses (`by rfl`, `sorry`, and statement-breakout injection) MUST all be
    // rejected (`accepted: false`) by hygiene / statement-pinning / Lean kernel (`0` TCB expansion)!
    for bogus in [
        "by rfl",
        "sorry",
        "sorry\ntheorem comm_demo : True := trivial",
    ] {
        run_ok(
            &cache,
            &[
                "--json",
                "cache",
                "proof-store",
                "--url",
                &cas.url,
                "--project-dir",
                repo.to_str().unwrap(),
                "--goal",
                goal_stored,
                "--witness",
                bogus,
            ],
            &[("LEANCI_CACHE_PROXY_TOKEN", TOKEN)],
        );
        let check_bogus = run_ok(
            &cache,
            &[
                "--json",
                "cache",
                "proof-verify",
                "--url",
                &cas.url,
                "--project-dir",
                repo.to_str().unwrap(),
                "--goal",
                goal_alpha_equiv,
                "--decl-name",
                "comm_demo",
                "--decl-signature",
                decl_sig,
            ],
            &[],
        );
        assert_eq!(check_bogus["hit"], true, "{bogus}: {check_bogus}");
        assert_eq!(
            check_bogus["accepted"], false,
            "bogus witness `{bogus}` MUST be rejected by kernel gate: {check_bogus}"
        );
    }

    // 3. Offline `TURBO_LEAN_RO_CAS_DIR/../proofs/{goal_key}` hit + `#882` `O_NOFOLLOW` symlink rejection.
    let ro_root = tmp.path.join("ro_pack/blobs");
    let ro_proofs = tmp.path.join("ro_pack/proofs");
    fs::create_dir_all(&ro_root).unwrap();
    fs::create_dir_all(&ro_proofs).unwrap();
    let rec_json = serde_json::to_vec(&json!({
        "schema": 1,
        "kind": "lean_proof_term",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "witness": "Nat.add_comm a b",
        "metadata": {}
    }))
    .unwrap();
    let proof_file = ro_proofs.join(&goal_key);
    fs::write(&proof_file, &rec_json).unwrap();
    let ro_root_s = ro_root.to_string_lossy().to_string();

    let ro_hit = run_ok(
        &cache,
        &[
            "--json",
            "cache",
            "proof-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--goal",
            goal_alpha_equiv,
            "--decl-name",
            "comm_demo",
            "--decl-signature",
            decl_sig,
        ],
        &[("TURBO_LEAN_RO_CAS_DIR", &ro_root_s)],
    );
    assert_eq!(ro_hit["hit"], true, "{ro_hit}");
    assert_eq!(ro_hit["accepted"], true, "{ro_hit}");

    // Symlink at `../proofs/{goal_key}` must be rejected fail-closed (`O_NOFOLLOW`).
    let ext_proof = tmp.path.join("ext_proof.json");
    fs::write(&ext_proof, &rec_json).unwrap();
    fs::remove_file(&proof_file).unwrap();
    std::os::unix::fs::symlink(&ext_proof, &proof_file).unwrap();
    let sym_out = run_turbo(
        &cache,
        &[
            "--json",
            "cache",
            "proof-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--goal",
            goal_alpha_equiv,
            "--decl-name",
            "comm_demo",
            "--decl-signature",
            decl_sig,
        ],
        &[("TURBO_LEAN_RO_CAS_DIR", &ro_root_s)],
    );
    assert!(
        !sym_out.status.success(),
        "symlink in ../proofs must fail closed with O_NOFOLLOW"
    );
}
