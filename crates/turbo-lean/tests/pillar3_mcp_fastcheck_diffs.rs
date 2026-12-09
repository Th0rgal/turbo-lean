//! Wave 2A Pillar 3 end-to-end two-sided MCP integration tests:
//! 1. Multi-core CPU `turbo_fast_check` typed generator synthesis (`List`, `Option`, `Int`, `Fin`,
//!    `BitVec`, `Prod`, `Sum`, plus user-defined `structure` & `inductive` ADTs and local `def`s) +
//!    `<50ms` minimal counterexample trace shrinking + Lean-kernel re-certification (`0` false
//!    positives on true theorems, exact shrunk witnesses + `eval_trace` on false theorems).
//! 2. Compact tactic proof-state diffs (`+`/`-`/`~`) across `turbo_agent_step`, `turbo_check_decl`,
//!    and `turbo_try_candidates` over a live persistent JSON-RPC 2.0 `turbo-lean mcp` stdio session.

use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(1);
const TOOLCHAIN: &str = "leanprover/lean4:v4.36.0\n";

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_pillar3_{}_{}_{}",
            tag,
            std::process::id(),
            n
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct McpSession {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl McpSession {
    fn spawn(project_dir: &Path, cache_dir: &Path) -> Self {
        let bin = env!("CARGO_BIN_EXE_turbo-lean");
        let mut cmd = Command::new(bin);
        cmd.arg("--cache-dir")
            .arg(cache_dir)
            .arg("--no-daemon")
            .arg("mcp")
            .arg("--project-dir")
            .arg(project_dir)
            .current_dir(project_dir)
            .env("TURBO_LEAN_NO_DAEMON", "1")
            .env("TURBO_LEAN_NO_TELEMETRY", "1")
            .env("LEAN_NUM_THREADS", "2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn turbo-lean mcp");
        let stdin = child.stdin.take().expect("mcp stdin");
        let stdout = BufReader::new(child.stdout.take().expect("mcp stdout"));
        let mut sess = Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        };
        let init = sess.rpc("initialize", json!({}));
        assert_eq!(init["result"]["serverInfo"]["name"], "turbo-lean-mcp");
        sess
    }

    fn rpc(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let mut line = serde_json::to_vec(&req).expect("serialize req");
        line.push(b'\n');
        self.stdin.write_all(&line).expect("write mcp line");
        self.stdin.flush().expect("flush mcp stdin");

        let mut resp_line = String::new();
        let read = self
            .stdout
            .read_line(&mut resp_line)
            .expect("read mcp response");
        assert!(read > 0, "unexpected EOF from turbo-lean mcp");
        serde_json::from_str(resp_line.trim()).expect("parse JSON-RPC response")
    }

    fn call_tool(&mut self, name: &str, arguments: Value) -> Value {
        let resp = self.rpc(
            "tools/call",
            json!({
                "name": name,
                "arguments": arguments,
            }),
        );
        let text = resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or_else(|| panic!("missing tool text in MCP response: {resp}"));
        serde_json::from_str(text)
            .unwrap_or_else(|e| panic!("invalid tool JSON `{text}`: {e}"))
    }
}

impl Drop for McpSession {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[test]
fn mcp_fast_check_typed_generators_and_sub_50ms_trace_shrinking_two_sided() {
    let tmp = TempDir::new("fastcheck_synth");
    let proj = tmp.path.join("proj");
    let cache = tmp.path.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"p3_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Ledger\"]\n\n[[lean_lib]]\nname = \"Ledger\"\n",
    )
    .unwrap();

    // Real Lean file with custom `structure Account`, `inductive Tx`, local `def applyTx`,
    // a buggy theorem (minimal witness requires `bal = 2`, `frozen = false`, `Tx.withdraw 1`),
    // and sound theorems across `Account`/`Tx`, `List Nat`, `Fin 8`, and `BitVec 5`!
    let ledger_file = proj.join("Ledger.lean");
    fs::write(
        &ledger_file,
        concat!(
            "structure Account where\n",
            "  bal : Nat\n",
            "  frozen : Bool\n",
            "deriving DecidableEq, Repr\n\n",
            "inductive Tx where\n",
            "  | noop\n",
            "  | deposit (amt : Nat)\n",
            "  | withdraw (amt : Nat)\n",
            "deriving DecidableEq, Repr\n\n",
            "def applyTx (acc : Account) (tx : Tx) : Account :=\n",
            "  match tx with\n",
            "  | Tx.noop => acc\n",
            "  | Tx.deposit amt => { bal := acc.bal + amt, frozen := acc.frozen }\n",
            "  | Tx.withdraw amt =>\n",
            "      if !acc.frozen && amt > 0 && acc.bal >= amt then\n",
            "        { bal := 0, frozen := acc.frozen }\n",
            "      else acc\n\n",
            "theorem buggy_withdraw_balance (acc : Account) (tx : Tx) :\n",
            "    (applyTx acc tx).bal = (match tx with\n",
            "      | Tx.noop => acc.bal\n",
            "      | Tx.deposit amt => acc.bal + amt\n",
            "      | Tx.withdraw amt => if !acc.frozen && amt > 0 && acc.bal >= amt then acc.bal - amt else acc.bal) := by\n",
            "  sorry\n\n",
            "theorem sound_deposit_monotone (acc : Account) (amt : Nat) :\n",
            "    ((applyTx acc (Tx.deposit amt)).bal >= acc.bal) = true := by\n",
            "  sorry\n",
        ),
    )
    .unwrap();

    let mut mcp = McpSession::spawn(&proj, &cache);

    // 1. Custom `structure` + `inductive` ADT in file mode (`compact: false` + `compact: true`)
    let adt_full = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": ledger_file.to_str().unwrap(),
            "decl": "buggy_withdraw_balance",
            "compact": false,
            "n_states": 512,
        }),
    );
    assert_eq!(adt_full["ok"], false, "expected ADT counterexample: {adt_full}");
    assert_eq!(adt_full["locally_recertified"], true, "{adt_full}");
    assert_eq!(adt_full["false_positives"], 0, "{adt_full}");
    let adt_res = &adt_full["results"][0];
    let shrink_ms = adt_res["shrink_ms"].as_f64().unwrap_or(999.0);
    assert!(
        shrink_ms < 50.0,
        "shrinking must complete in < 50ms (got {shrink_ms}ms): {adt_res}"
    );
    let ws = adt_res["witness_summary"].as_str().unwrap_or("");
    // At `bal = 1, amt = 1`, `1 - 1 = 0 == 0` holds! Minimal true counterexample is `bal := 2, frozen := false, Tx.withdraw 1`!
    assert!(
        ws.contains("bal := 2") && ws.contains("frozen := false") && ws.contains("Tx.withdraw 1"),
        "expected minimal shrunk ADT witness `bal := 2, frozen := false, Tx.withdraw 1`, got: {ws}"
    );
    let trace = adt_res["eval_trace"].as_array().expect("eval_trace array");
    assert!(
        trace.iter().any(|s| s["kind"] == "call")
            && trace.iter().any(|s| s["kind"] == "lhs")
            && trace.iter().any(|s| s["kind"] == "rhs"),
        "expected call + lhs + rhs steps in eval_trace: {adt_res}"
    );
    let gens = adt_res["synthesized_generators"]
        .as_array()
        .expect("synthesized_generators");
    assert_eq!(gens.len(), 2);
    assert!(
        gens[0]["strategy"]
            .as_str()
            .unwrap_or("")
            .starts_with("struct(Account/"),
        "{gens:?}"
    );
    assert!(
        gens[1]["strategy"]
            .as_str()
            .unwrap_or("")
            .starts_with("inductive(Tx/"),
        "{gens:?}"
    );

    // Compact mode also exposes `shrunk`, `shrink_ms`, and `trace`!
    let adt_compact = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": ledger_file.to_str().unwrap(),
            "decl": "buggy_withdraw_balance",
            "compact": true,
            "n_states": 512,
        }),
    );
    assert_eq!(adt_compact["ok"], false);
    assert_eq!(adt_compact["kind"], "cex");
    assert!(
        adt_compact["trace"]
            .as_array()
            .is_some_and(|t| !t.is_empty()),
        "compact cex must carry trace: {adt_compact}"
    );

    // 2. Positive control on custom ADT: `sound_deposit_monotone` must NOT produce any false positive!
    let adt_sound = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": ledger_file.to_str().unwrap(),
            "decl": "sound_deposit_monotone",
            "compact": false,
            "n_states": 512,
        }),
    );
    assert_eq!(
        adt_sound["ok"], true,
        "true theorem must have 0 false refutations: {adt_sound}"
    );
    assert_eq!(adt_sound["violations"], 0);

    // 3. `List Nat` + `Option Int` inline `stmt_src` shrinking & kernel certification!
    let list_cex = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "decl": "buggy_list_threshold",
            "stmt_src": "(xs : List Nat) : (if xs.length >= 2 && xs.sum > 10 then 0 else xs.sum) = xs.sum",
            "compact": false,
            "n_states": 512,
        }),
    );
    assert_eq!(list_cex["ok"], false, "{list_cex}");
    assert_eq!(list_cex["shrunk"], true, "{list_cex}");
    assert!(
        list_cex["shrink_ms"].as_f64().unwrap_or(999.0) < 50.0,
        "{list_cex}"
    );
    let xs_bind = list_cex["results"][0]["bindings"][0][1]
        .as_str()
        .unwrap_or("");
    let elem_count = xs_bind
        .trim_matches(['[', ']'])
        .split(',')
        .filter(|s| !s.trim().is_empty())
        .count();
    assert_eq!(
        elem_count, 2,
        "shrunk List Nat counterexample for `xs.length >= 2 && xs.sum > 10` must have minimal length 2, got: {xs_bind}"
    );

    let opt_int_cex = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "decl": "buggy_opt_int",
            "stmt_src": "(mx : Option Int) : (match mx with | none => 1 | some x => if x < -3 then 0 else 1) = 1",
            "compact": false,
            "n_states": 512,
        }),
    );
    assert_eq!(opt_int_cex["ok"], false, "{opt_int_cex}");
    let mx_bind = opt_int_cex["results"][0]["bindings"][0][1]
        .as_str()
        .unwrap_or("");
    assert_eq!(
        mx_bind, "(some -4)",
        "Option Int counterexample for `x < -3` must shrink to `(some -4)`, got: {mx_bind}"
    );

    // 4. Positive batch over `List Nat`, `Fin 8`, `BitVec 5`, and `Nat × Bool` (`0` false positives)
    let sound_batch = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "items": [
                { "decl": "list_rev_len", "stmt_src": "(xs : List Nat) : xs.reverse.length = xs.length" },
                { "decl": "fin8_bound", "stmt_src": "(i : Fin 8) : (i.val < 8) = true" },
                { "decl": "bv5_xor_self", "stmt_src": "(v : BitVec 5) : (v ^^^ v) = 0" },
                { "decl": "prod_eta_fst", "stmt_src": "(p : Nat × Bool) : (p.1, p.2).1 = p.1" }
            ],
            "compact": false,
            "n_states": 256,
        }),
    );
    assert_eq!(sound_batch["ok"], true, "{sound_batch}");
    assert_eq!(sound_batch["violations"], 0, "{sound_batch}");
}

#[test]
fn mcp_tactic_proof_state_diffs_sequential_and_candidate_race_e2e() {
    let tmp = TempDir::new("proof_diffs");
    let proj = tmp.path.join("proj");
    let cache = tmp.path.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"p3_diffs\"\nversion = \"0.1.0\"\n\n[[lean_lib]]\nname = \"ProofLoop\"\n",
    )
    .unwrap();
    let proof_file = proj.join("ProofLoop.lean");

    // Step 1: Incomplete proof leaving open goal `a b : Nat ⊢ a + 0 + b = b + a`
    fs::write(
        &proof_file,
        "theorem add_swap_zero (a b : Nat) : a + 0 + b = b + a := by\n  skip\n",
    )
    .unwrap();

    let mut mcp = McpSession::spawn(&proj, &cache);
    let step1 = mcp.call_tool(
        "turbo_agent_step",
        json!({
            "file": proof_file.to_str().unwrap(),
            "decl": "add_swap_zero",
            "compact": true,
            "tpu": false,
        }),
    );
    assert_eq!(step1["ok"], false, "{step1}");
    let step1_goals = step1["goals"]
        .as_str()
        .expect("step1 must return unsolved goals")
        .to_string();
    assert!(step1_goals.contains("⊢ a + 0 + b = b + a"), "{step1_goals}");

    // Step 2: Introduce helper hypothesis `h_z` and rewrite target WITHOUT supplying `prior_goals`
    // -> session goal tracker automatically emits `+ h_z` and `~ ⊢ ... ⇒ ...`!
    fs::write(
        &proof_file,
        concat!(
            "theorem add_swap_zero (a b : Nat) : a + 0 + b = b + a := by\n",
            "  have h_z : a + 0 = a := Nat.add_zero a\n",
            "  rw [h_z]\n",
        ),
    )
    .unwrap();
    let step2 = mcp.call_tool(
        "turbo_agent_step",
        json!({
            "file": proof_file.to_str().unwrap(),
            "decl": "add_swap_zero",
            "compact": true,
            "tpu": false,
        }),
    );
    assert_eq!(step2["ok"], false, "{step2}");
    let diff2 = step2["proof_state_diff"]
        .as_str()
        .unwrap_or_else(|| panic!("expected automatic proof_state_diff on step2: {step2}"));
    assert!(
        diff2.contains("+ h_z : a + 0 = a"),
        "expected `+ h_z : a + 0 = a` in diff2:\n{diff2}"
    );
    assert!(
        diff2.contains("~ ⊢ a + 0 + b = b + a ⇒ a + b = b + a"),
        "expected `~ ⊢ ... ⇒ ...` target mutation in diff2:\n{diff2}"
    );

    // Step 2b: `turbo_try_candidates` with `prior_goals` attaches `goal_diff` to failing candidates!
    let race_fail = mcp.call_tool(
        "turbo_try_candidates",
        json!({
            "file": proof_file.to_str().unwrap(),
            "decl": "add_swap_zero",
            "prior_goals": step1_goals,
            "candidates": [
                "by have h_comm : a + b = b + a := Nat.add_comm a b"
            ],
            "apply_winner": false,
        }),
    );
    assert_eq!(race_fail["ok"], false, "{race_fail}");
    let cand0_diff = race_fail["candidate_failures"][0]["goal_diff"]
        .as_str()
        .unwrap_or_else(|| panic!("expected goal_diff on candidate failure: {race_fail}"));
    assert!(
        cand0_diff.contains("+ h_comm : a + b = b + a"),
        "expected `+ h_comm` in candidate goal_diff:\n{cand0_diff}"
    );

    // Step 3: Close the proof -> automatic session tracker emits `- ⊢ a + b = b + a`!
    fs::write(
        &proof_file,
        "theorem add_swap_zero (a b : Nat) : a + 0 + b = b + a := by\n  omega\n",
    )
    .unwrap();
    let step3 = mcp.call_tool(
        "turbo_agent_step",
        json!({
            "file": proof_file.to_str().unwrap(),
            "decl": "add_swap_zero",
            "compact": true,
            "tpu": false,
        }),
    );
    assert_eq!(step3["ok"], true, "{step3}");
    let diff3 = step3["proof_state_diff"]
        .as_str()
        .unwrap_or_else(|| panic!("expected closing proof_state_diff on step3: {step3}"));
    assert!(
        diff3.contains("- ⊢ a + b = b + a"),
        "expected `- ⊢ a + b = b + a` on proof closure:\n{diff3}"
    );
}

#[test]
fn mcp_fast_check_handles_recursive_adts_and_large_fin_without_panicking() {
    let tmp = TempDir::new("rec_adts_and_fin_overflow");
    let proj = tmp.path.join("proj");
    let cache = tmp.path.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"p3_rec_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"RecModels\"]\n\n[[lean_lib]]\nname = \"RecModels\"\n",
    )
    .unwrap();

    let rec_file = proj.join("RecModels.lean");
    fs::write(
        &rec_file,
        concat!(
            "inductive NatList where\n",
            "  | nil\n",
            "  | cons (head : Nat) (tail : NatList)\n",
            "deriving DecidableEq, Repr\n\n",
            "def natListLen : NatList → Nat\n",
            "  | .nil => 0\n",
            "  | .cons _ tl => natListLen tl + 1\n\n",
            "inductive BinTree where\n",
            "  | leaf (v : Nat)\n",
            "  | branch (left : BinTree) (right : BinTree)\n",
            "deriving DecidableEq, Repr\n\n",
            "def binTreeLeaves : BinTree → Nat\n",
            "  | .leaf _ => 1\n",
            "  | .branch l r => binTreeLeaves l + binTreeLeaves r\n\n",
            "theorem buggy_natlist_bounded (xs : NatList) : natListLen xs ≤ 1 := by\n",
            "  sorry\n\n",
            "theorem sound_natlist_step (x : Nat) (xs : NatList) :\n",
            "    natListLen (NatList.cons x xs) = natListLen xs + 1 := by\n",
            "  rfl\n\n",
            "theorem buggy_bintree_leaves (t : BinTree) : binTreeLeaves t = 1 := by\n",
            "  sorry\n\n",
            "-- Container-nested recursive ADTs (`List Tree`, `Option Chain`) placed after\n",
            "-- direct-recursive theorems (Lean live-shard KernelGate forbids `iVal.isNested` sea-monsters).\n",
            "inductive Tree where\n",
            "  | leaf\n",
            "  | node (children : List Tree)\n\n",
            "inductive Chain where\n",
            "  | stop\n",
            "  | link (val : Nat) (next : Option Chain)\n\n",
            "def chainDepth : Chain → Nat\n",
            "  | .stop => 0\n",
            "  | .link _ none => 1\n",
            "  | .link _ (some nxt) => chainDepth nxt + 1\n\n",
            "theorem chain_nonneg (c : Chain) : 0 ≤ chainDepth c := by\n",
            "  omega\n\n",
            "theorem tree_refl (t : Tree) : t = t := by\n",
            "  rfl\n",
        ),
    )
    .unwrap();

    let build = Command::new("lake")
        .arg("build")
        .current_dir(&proj)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .expect("lake build RecModels");
    assert!(
        build.status.success(),
        "lake build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let mut mcp = McpSession::spawn(&proj, &cache);

    // 1. Track A regression: `Fin 18446744073709551615` (`u64::MAX`) subtraction/addition/mul
    //    and huge `Nat`/`Int` literals across multi-core `n_states: 512` MUST NOT overflow/panic!
    let fin_res = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "stmt_src": "(i j : Fin 18446744073709551615) : (i - j + j).val = i.val",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert_eq!(fin_res["ok"], true, "Fin u64::MAX must not panic or refute true identity: {fin_res}");

    let big_int_res = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "stmt_src": "(x : Int) : x - 0 = x + (18446744073709551615 - 18446744073709551615)",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert_eq!(big_int_res["ok"], true, "large Nat/Int literal must not overflow/panic: {big_int_res}");

    // 2. Track B regression (direct self-recursive ADT `NatList`):
    //    `buggy_natlist_bounded` MUST find & shrink a minimal length-2 counterexample in <50ms,
    //    while `sound_natlist_step` reports `ok: true` with 0 false positives!
    let nl_bug = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": rec_file.to_str().unwrap(),
            "decl": "buggy_natlist_bounded",
            "n_states": 512,
            "shrink_budget_ms": 40,
            "compact": false,
        }),
    );
    assert_eq!(
        nl_bug["ok"], false,
        "direct self-recursive NatList false theorem must be refuted cleanly: {nl_bug}"
    );
    assert!(
        nl_bug["shrink_ms"].as_f64().unwrap_or(999.0) < 50.0,
        "NatList shrinking must stay <50ms: {nl_bug}"
    );

    let nl_ok = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": rec_file.to_str().unwrap(),
            "decl": "sound_natlist_step",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert_eq!(nl_ok["ok"], true, "sound NatList theorem must pass without workers panicking: {nl_ok}");

    // 3. Multi-branch direct recursion (`BinTree`) counterexample + `<50ms` shrinking,
    //    AND container-nested self-recursive ADTs (`Option Chain` and `List Tree`) in both
    //    file mode and `stmt_src` mode MUST never panic worker or main threads!
    let bt_bug = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": rec_file.to_str().unwrap(),
            "decl": "buggy_bintree_leaves",
            "n_states": 512,
            "shrink_budget_ms": 40,
            "compact": false,
        }),
    );
    assert_eq!(
        bt_bug["ok"], false,
        "branching self-recursive BinTree false theorem must be refuted cleanly: {bt_bug}"
    );
    assert!(
        bt_bug["shrink_ms"].as_f64().unwrap_or(999.0) < 50.0,
        "BinTree shrinking must stay <50ms: {bt_bug}"
    );

    let chain_ok = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": rec_file.to_str().unwrap(),
            "decl": "chain_nonneg",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert_eq!(
        chain_ok["ok"], true,
        "Option-recursive Chain theorem in file mode must not panic: {chain_ok}"
    );

    let tree_ok = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "file": rec_file.to_str().unwrap(),
            "decl": "tree_refl",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert_eq!(tree_ok["ok"], true, "List-recursive Tree theorem in file mode must not panic: {tree_ok}");

    let tree_stmt_res = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "stmt_src": "inductive Tree where\n  | leaf : Tree\n  | node (children : List Tree) : Tree\ntheorem probe (t u : Tree) : t = u := by sorry",
            "n_states": 512,
            "compact": true,
        }),
    );
    assert!(
        tree_stmt_res.get("ok").is_some(),
        "List-recursive Tree in stmt_src mode must return structured JSON without panicking MCP server: {tree_stmt_res}"
    );

    // 4. Subsequent request on the SAME persistent MCP session proves zero server crash!
    let post_alive = mcp.call_tool(
        "turbo_fast_check",
        json!({
            "stmt_src": "(a b : Fin 18446744073709551615) : (a * b).val < 18446744073709551615",
            "n_states": 256,
            "compact": true,
        }),
    );
    assert_eq!(post_alive["ok"], true, "persistent MCP server must remain alive after all stress probes: {post_alive}");
}
