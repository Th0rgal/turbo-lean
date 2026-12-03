//! `POST /check-shard` and `POST /check-shards-batch` store the receipt of a shard they verified
//! and bump the hit counter of one they served from the cache. A failed write does not change the
//! reply, so the server has to report it on stderr: nothing else explains why the next identical
//! request is verified again.
use std::{
    fs,
    io::Read,
    net::TcpListener,
    path::PathBuf,
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

const TOKEN: &str = "receipt-diagnostics";

/// Refuses the row a verified theorem shard is published under.
const FAIL_PUBLISH: &str = "CREATE TRIGGER fail_receipt_publish BEFORE INSERT ON actions \
     WHEN NEW.kind = 'theorem_shard' \
     BEGIN SELECT RAISE(ABORT, 'receipt publish refused by test trigger'); END;";

/// Rolls back the transaction that bumps a receipt's hit counter. The store ignores the failed
/// per-row statement, so the error only surfaces when that transaction commits.
const FAIL_HIT_COUNT: &str = "CREATE TRIGGER fail_hit_count BEFORE UPDATE OF hit_count ON actions \
     BEGIN SELECT RAISE(ROLLBACK, 'hit-count update refused by test trigger'); END;";

struct Server {
    child: Child,
    dir: PathBuf,
    addr: String,
    stderr: Arc<Mutex<Vec<u8>>>,
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Copy a child pipe into a buffer the test can read while the server is still running.
fn drain(mut pipe: impl Read + Send + 'static) -> Arc<Mutex<Vec<u8>>> {
    let shared = Arc::new(Mutex::new(Vec::new()));
    let sink = shared.clone();
    std::thread::spawn(move || {
        let mut chunk = [0u8; 4096];
        while let Ok(n) = pipe.read(&mut chunk) {
            if n == 0 {
                break;
            }
            sink.lock().unwrap().extend_from_slice(&chunk[..n]);
        }
    });
    shared
}

impl Server {
    fn start() -> Self {
        let dir = std::env::temp_dir().join(format!("turbo_receipt_diag_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);
        let mut child = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
            .arg("--cache-dir")
            .arg(&dir)
            .args(["serve", "--listen", &addr, "--api-token", TOKEN])
            .env("TURBO_LEAN_NO_DAEMON", "1")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let stderr = drain(child.stderr.take().unwrap());
        let server = Server {
            child,
            dir,
            addr,
            stderr,
        };
        // The socket binds before the store opens, so wait for an answer, not for a connect.
        let started = Instant::now();
        while ureq::get(&format!("http://{}/health", server.addr))
            .call()
            .is_err()
        {
            assert!(
                started.elapsed() < Duration::from_secs(60),
                "server did not answer /health:\n{}",
                server.stderr_text()
            );
            std::thread::sleep(Duration::from_millis(50));
        }
        server
    }

    fn stderr_text(&self) -> String {
        String::from_utf8_lossy(&self.stderr.lock().unwrap()).into_owned()
    }

    /// The rest of the first complete (`\n`-terminated) stderr line that starts with `prefix`,
    /// waiting up to 15 seconds for the server to write and flush it (the hit counter is bumped
    /// after the reply has gone out, and unbuffered stderr writes must not be matched mid-line).
    fn logged(&self, prefix: &str) -> Option<String> {
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            let found = {
                let buf = self.stderr.lock().unwrap();
                buf.iter().rposition(|&b| b == b'\n').and_then(|last_nl| {
                    String::from_utf8_lossy(&buf[..=last_nl])
                        .lines()
                        .find_map(|line| line.strip_prefix(prefix).map(str::to_string))
                })
            };
            if found.is_some() || Instant::now() >= deadline {
                return found;
            }
            std::thread::sleep(Duration::from_millis(25));
        }
    }

    /// Change the server's own store, the way a failing disk or a locked database would.
    fn sql(&self, statements: &str) {
        let conn = rusqlite::Connection::open(self.dir.join("state.db")).unwrap();
        conn.busy_timeout(Duration::from_secs(30)).unwrap();
        conn.execute_batch(statements).unwrap();
    }

    /// POST to a route and return the reply, which must be a 200.
    fn post(&self, route: &str, body: &serde_json::Value) -> serde_json::Value {
        let reply = ureq::AgentBuilder::new()
            .timeout(Duration::from_secs(180))
            .build()
            .post(&format!("http://{}/{route}", self.addr))
            .set("X-Turbo-Token", TOKEN)
            .set("Content-Type", "application/json")
            .send_string(&body.to_string())
            .unwrap_or_else(|e| panic!("POST /{route}: {e}\n{}", self.stderr_text()));
        assert_eq!(reply.status(), 200, "POST /{route}");
        serde_json::from_str(&reply.into_string().unwrap()).unwrap()
    }
}

#[test]
fn dropped_receipt_writes_are_reported_and_answers_stay_unchanged() {
    let server = Server::start();
    let single = serde_json::json!({
        "decl": "receipt_diag_single",
        "shard_key": "receipt-diag-single",
        "shard_source": "theorem receipt_diag_single : True := True.intro\n",
    });
    let batch = serde_json::json!({
        "items": [{"shard_key": "receipt-diag-batch", "decl_name": "receipt_diag_batch"}],
        "coalesced_shard_source": "theorem receipt_diag_batch : True := True.intro\n",
    });
    // Each stderr line the test expects, and the part of the store's own error it must carry.
    let mut missing = Vec::new();
    let mut expect_logged = |prefix: &str, error: &str| match server.logged(prefix) {
        Some(rest) if rest.contains(error) => {}
        found => missing.push(format!("{prefix}...{error} (found {found:?})")),
    };

    // Publishing is refused: both answers still say "verified", and no receipt is left behind,
    // so the same request is verified again instead of being a cache hit.
    server.sql(FAIL_PUBLISH);
    let reply = server.post("check-shard", &single);
    assert_eq!(reply["status"], "remote_theorem_verified", "{reply}");
    expect_logged(
        "Receipt publish for /check-shard failed: ",
        "receipt publish refused by test trigger",
    );
    let reply = server.post("check-shard", &single);
    assert_eq!(reply["status"], "remote_theorem_verified", "{reply}");
    let reply = server.post("check-shards-batch", &batch);
    assert_eq!(reply["ok"], true, "{reply}");
    assert_eq!(reply["verified_count"], 1, "{reply}");
    assert_eq!(reply["cache_hits"], 0, "{reply}");
    expect_logged(
        "Receipt publish for /check-shards-batch failed: ",
        "receipt publish refused by test trigger",
    );

    // Publishing works again, so the same requests become cache hits whose counter then fails.
    server.sql("DROP TRIGGER fail_receipt_publish;");
    let reply = server.post("check-shard", &single);
    assert_eq!(reply["status"], "remote_theorem_verified", "{reply}");
    let reply = server.post("check-shards-batch", &batch);
    assert_eq!(reply["verified_count"], 1, "{reply}");
    server.sql(FAIL_HIT_COUNT);
    let reply = server.post("check-shard", &single);
    assert_eq!(reply["status"], "remote_theorem_cache_hit", "{reply}");
    expect_logged("Hit-count update for /check-shard failed: ", "transaction");
    let reply = server.post("check-shards-batch", &batch);
    assert_eq!(reply["ok"], true, "{reply}");
    assert_eq!(reply["cache_hits"], 1, "{reply}");
    expect_logged(
        "Hit-count update for /check-shards-batch failed: ",
        "transaction",
    );

    assert!(
        missing.is_empty(),
        "server stderr lacks:\n  - {}\nserver stderr was:\n{}",
        missing.join("\n  - "),
        server.stderr_text()
    );
}
