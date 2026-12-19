//! `turbo-lean` CLI Entrypoint.
//!
//! Modular Architecture:
//! - [`check`]: Theorem-level & directory-level incremental verification (`turbo-lean check`)
//! - [`db`]: Machine-wide SQLite WAL coordinator, Singleflight, and hardlinked CAS (`state.db`)
//! - [`fast_check`]: Local multi-core CPU fast-check, Lean-kernel counterexample certification, and `agent-step` (`turbo-lean fast-check`)
//! - [`lake_build`]: Lake environment resolution, `/dev/shm` stat-summary cache, and `turbo-lean build`
//! - [`pack`]: `.tlpack` archive export/import, remote HTTP clients, and delta sync
//! - [`pr_verify`]: Git tree-aware PR classifier (`turbo-lean pr-verify`) and CI gate (`turbo-lean ci-verify`)
//! - [`receipt`]: BLAKE3 / HMAC-BLAKE3 / Ed25519 cryptographic verification receipts
//! - [`server`]: HTTP remote coordinator (`turbo-lean serve`) and endpoint handlers
//! - [`shm_cache`]: Unified `/dev/shm` atomic write, quota LRU, and debug logging helpers
//! - [`splitter`]: Stateful AST Command Splitter, Scope Tracker, and Axiom Hygiene Scanner
//! - [`zygote`]: Persistent Lean 4 Zygote daemon and Prefix-Tree `fork()` Copy-on-Write cache

mod authority_pack;
pub mod c_abi;
pub mod cache_sync;
mod check;
pub mod dag_scheduler;
mod db;
pub mod fast_check;
pub mod kernel;
mod lake_build;
pub mod materialize_plan;
pub mod matryoshka;
pub mod mcp;
pub mod module_builder;
mod onboarding;
mod pack;
pub mod phase_timing;
mod pr_verify;
pub mod rbe;
pub mod receipt;
pub mod remote_prebuild;
pub mod server;
pub mod shm_cache;
mod splitter;
mod trusted_tools;
#[cfg(all(test, unix))]
mod worktree_test_support;
pub mod zygote;

pub use fast_check::*;
pub use lake_build::*;
pub use pr_verify::*;
pub use rbe::*;

/// Deterministic BLAKE3 digest of all Rust sources, Lean specs/workers, and compiled C-ABI inputs
/// baked at build time by `crates/turbo-lean/build.rs`.
pub const TURBO_LEAN_BUILD_EPOCH: &str = env!("TURBO_LEAN_BUILD_EPOCH");

/// Fixed-width 16-hex prefix of [`TURBO_LEAN_BUILD_EPOCH`] for compact `/dev/shm` and filename tags.
pub fn build_epoch_short() -> &'static str {
    &TURBO_LEAN_BUILD_EPOCH[..16]
}

use anyhow::Result;
use clap::{Parser, Subcommand};
#[cfg_attr(not(test), allow(unused_imports))]
use db::TurboStore;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Parser)]
#[command(
    name = "turbo-lean",
    version = env!("TURBO_LEAN_VERSION"),
    about = "High-performance, distributed build, verification, and counterexample tooling for Lean 4"
)]
pub(crate) struct Cli {
    /// Optional custom CAS & SQLite directory (defaults to $TURBO_LEAN_HOME or ~/.cache/turbo-lean)
    #[arg(long, global = true)]
    cache_dir: Option<PathBuf>,

    /// Run once without starting or using a persistent local daemon
    #[arg(long, global = true)]
    no_daemon: bool,

    /// Output JSON results for agent/CI consumption
    #[arg(long, global = true)]
    json: bool,

    /// Optional memory budget cap in MiB (sets TURBO_LEAN_MAX_MEMORY_MB for hardware-adaptive governor)
    #[arg(long, global = true)]
    max_memory_mb: Option<u64>,

    /// Disable all local and remote telemetry for this invocation
    #[arg(long, global = true, default_value_t = false)]
    no_telemetry: bool,

    /// Telemetry mode (`on`/`metrics` [default: local metrics, remote off unless opted in], `full`/`opt-in` [remote opt-in], `local` [local spool only], `off`)
    #[arg(long, global = true, value_name = "MODE")]
    telemetry: Option<String>,

    /// Preserve `.lake` inodes and permissions: disable automatic linking/copying and worktree-dedup
    #[arg(long, global = true, default_value_t = false)]
    no_auto_worktree_link: bool,

    /// Never rebuild upstream dependencies: fail fast naming the missing/stale upstream .olean (leaf workers; alias --frozen-cone; also TURBO_LEAN_NO_REBUILD_UPSTREAM=1)
    #[arg(
        long,
        global = true,
        visible_alias = "frozen-cone",
        default_value_t = false
    )]
    no_rebuild_upstream: bool,

    /// Allow `run_cmd`/`run_elab`/`run_meta` inside balanced syntax quotations (`macro ... => \`(...)`, e.g. `Mathlib.Tactic.Linter.MinImports`; also `[hygiene] allow_macro_cmd = true` or `TURBO_LEAN_ALLOW_MACRO_CMD=1`)
    #[arg(long, global = true, default_value_t = false)]
    allow_macro_cmd: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Manage this user's local coordinator and workers
    Daemon {
        #[command(subcommand)]
        command: DaemonCommands,
    },
    /// Incremental two-level CAS build with automatic multi-agent Singleflight coalescing
    Build {
        /// Optional Lake targets to build
        targets: Vec<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Trust domain ('trusted' or 'untrusted:<id>')
        #[arg(long, default_value = "trusted")]
        trust_domain: String,
        /// Pin built artifacts in CAS (0=normal, 1=main_branch, 2=toolchain)
        #[arg(long, default_value_t = 0)]
        pin_level: i64,
        /// Seed TheoremProofCAS with all verified theorem shards after build completes
        #[arg(long, default_value_t = false)]
        seed_shards: bool,
        /// Run full independent kernel replay (`Kernel.Environment.replay`) and `KernelGate` audit
        /// on all built/restored `.olean`s and mint `trusted` CAS authority
        #[arg(long, default_value_t = false)]
        audit: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// After a successful build, write the Lean messages of every module of the targets'
        /// cone (compiled, cached or reused alike) to this file as JSON lines: module, origin,
        /// severity, file, line, column, message
        #[arg(long)]
        diagnostics_out: Option<PathBuf>,
        /// Stateless remote elaboration pool endpoint (`http://...`, `https://...`, or
        /// `vsock://<cid>:<port>`; falls back to `TURBO_LEAN_RBE_URL`, with instant local fallback
        /// on `503`/timeout/error)
        #[arg(long, env = "TURBO_LEAN_RBE_URL")]
        remote: Option<String>,
    },
    /// Hydrate `.turbo_verified_sources.json` content-addressed manifests from existing `.olean` + Lake `.trace` artifacts (mtime-immune after git checkout/rebase)
    HydrateTraces {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Fast theorem-level or declaration-level check using PrefixEnv sharding & direct Lean env
    Check {
        /// Path to the .lean file to check
        file: PathBuf,
        /// Optional specific theorem/lemma declaration name to check in isolation
        #[arg(long)]
        decl: Option<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Number of parallel worker threads for multi-shard verification (defaults to available parallelism or 4)
        #[arg(short, long)]
        jobs: Option<usize>,
        /// Verify uncached theorem shards concurrently across worker threads
        #[arg(long, default_value_t = false)]
        parallel_shards: bool,
        /// Offload uncached theorem shard verification to a remote `turbo-lean serve` HTTP endpoint (e.g. http://127.0.0.1:9400)
        #[arg(long)]
        remote_http: Option<String>,
        /// Wall-clock budget in seconds for the whole check, from its start, shared by its Lean
        /// requests (0 = the `[zygote] timeout_secs` / `TURBO_LEAN_TIMEOUT_MS` budget if set, else
        /// 90 s per Lean request and 15 min in total for the checking phase; the one-time import
        /// replay of a large dependency such as Mathlib is not counted)
        #[arg(long, default_value_t = 0)]
        timeout: u64,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Emit `.olean`, `.ilean`, `.hash`, and Lake `.trace` artifacts into `.lake/build` on 0-sorry module check
        #[arg(long, default_value_t = false)]
        emit_olean: bool,
        /// Trusted-only interactive proof-sketching mode: permit `sorry`/`sorryAx` without polluting verified caches
        #[arg(long, default_value_t = false)]
        allow_sorry: bool,
        /// Verification mode (`trusted` or `untrusted`; `--untrusted` / `--mode untrusted` is incompatible with `--allow-sorry`)
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Run in untrusted mode (alias for `--mode untrusted`)
        #[arg(long, default_value_t = false)]
        untrusted: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// Fail at once if the file's statements (interface) differ from `HEAD`, before any Lean
        /// run, instead of re-checking every dependent with Lake (for proof-only edits)
        #[arg(long, default_value_t = false)]
        disallow_statement_changes: bool,
    },
    /// Read-only public-signature & dependent blast-radius analyzer (`turbo-lean impact <file>` or `turbo-lean impact --changed-from <git-rev>`)
    Impact {
        /// Path to the `.lean` file to inspect (omit when using `--changed-from`)
        file: Option<PathBuf>,
        /// Optional Lean project root directory (defaults to auto-detected project root)
        #[arg(long, visible_alias = "dir")]
        project_dir: Option<PathBuf>,
        /// Optional git baseline revision to diff public/meta signatures against (defaults to `HEAD` in git repos)
        #[arg(long, visible_alias = "base")]
        rev: Option<String>,
        /// Compute the exact union of affected modules across all `.lean` and Lake input files changed since `<git-rev>`
        #[arg(long)]
        changed_from: Option<String>,
        /// Refine dependent impact using the declaration-level constant-cone index (`DeclConeIndex`,
        /// respecting `Prop` proof irrelevance vs `def` body propagation)
        #[arg(long, default_value_t = false)]
        decl_cone: bool,
    },
    /// Run local multi-core CPU fast counterexample search with Lean-kernel witness certification
    FastCheck {
        /// Path to a `.lean` fast-check file or harness
        file: PathBuf,
        /// Optional declaration name (`auto` selects the first extractable theorem/lemma)
        #[arg(long, alias = "transpile-lean")]
        decl: Option<String>,
        /// Compute backend (`cpu` or `auto`)
        #[arg(long, default_value = "cpu")]
        backend: String,
        /// Lean project root; a relative `FILE` is resolved against it (like `check`)
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Show live machine-wide CAS, SQLite WAL, and Singleflight status
    Status,
    /// Run Cost-Aware GDSF garbage collection and prune stale/deleted worktrees
    Gc {
        /// Maximum reclaimable (unlinked) bytes to keep in CAS (e.g. 10737418240 for 10 GiB)
        #[arg(long, default_value_t = 10 * 1024 * 1024 * 1024)]
        max_reclaimable_bytes: u64,
        /// Prune worktrees not seen in more than N seconds (-1 to only prune deleted directories)
        #[arg(long, default_value_t = 7 * 86400)]
        prune_worktrees_older_than_secs: i64,
        /// Preserve pinned blobs (pin_level > 0)
        #[arg(long, default_value_t = true)]
        keep_pinned: bool,
        /// Optional Lean project root directory
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Export deduplicated zstd CAS bundle (.tlpack) for CI or cross-machine sync
    Export {
        /// Output .tlpack file path
        #[arg(short, long)]
        output: PathBuf,
        /// Export only architecture-independent portable artifacts (.olean, .ilean, .c, expr_shard)
        #[arg(long, default_value_t = true)]
        portable_only: bool,
        /// Optional Ed25519 private signing key (32-byte hex seed; falls back to TURBO_LEAN_PACK_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Optional target module or library whose transitive DAG cone should be exported
        #[arg(long)]
        cone: Option<String>,
        /// Optional Lean project directory used to resolve `--cone` (defaults to current working directory)
        #[arg(short = 'p', long)]
        project_dir: Option<PathBuf>,
        /// Optional base `.tlpack` archive or manifest JSON; export only actions/blobs absent from the base with a bound `BaseAttestation`
        #[arg(long)]
        delta_from: Option<PathBuf>,
        /// Write the pack even when it has 0 actions while the store holds `local_unaudited`
        /// (fast-local build) actions, which are never exported; by default this fails
        #[arg(long)]
        allow_empty: bool,
    },
    /// Import and BLAKE3-verify a .tlpack CAS bundle into local SQLite & CAS
    Import {
        /// Input .tlpack file path
        input: PathBuf,
        /// Requested trust domain ('trusted' or 'untrusted')
        #[arg(long)]
        trust_domain: Option<String>,
        /// Optional Ed25519 public key (32-byte hex) required to accept packs into 'trusted'
        #[arg(long)]
        trusted_pubkey: Option<String>,
        /// Explicitly allow unattested (unsigned) packs into 'trusted' when no public key is configured
        #[arg(long, default_value_t = false)]
        allow_unattested_trusted: bool,
        /// Optional expected SHA-256 hex digest of the .tlpack archive
        #[arg(long)]
        expected_sha256: Option<String>,
    },
    /// Bidirectional delta synchronization with another machine (via HTTP URL or SSH host:path)
    Sync {
        /// Remote endpoint (e.g., http://100.77.4.93:9400 or ssh://dgx-spark)
        remote: String,
        /// Push only missing local actions/blobs to the remote coordinator via POST /import-delta (skip pull)
        #[arg(long, default_value_t = false)]
        push: bool,
        /// Explicitly perform bidirectional pull + push delta synchronization
        #[arg(long, default_value_t = false)]
        bidirectional: bool,
        /// Requested trust domain for pulled artifacts ('trusted' or 'untrusted')
        #[arg(long)]
        trust_domain: Option<String>,
        /// Optional Ed25519 public key (32-byte hex) required to accept pulled packs into 'trusted'
        #[arg(long)]
        trusted_pubkey: Option<String>,
        /// Explicitly allow unattested (unsigned) pulled packs into 'trusted' when no public key is configured
        #[arg(long, default_value_t = false)]
        allow_unattested_trusted: bool,
        /// Optional expected SHA-256 hex digest of pulled .tlpack payload
        #[arg(long)]
        expected_sha256: Option<String>,
    },
    /// Run remote offload & CAS synchronization server (e.g., on DGX Spark)
    Serve {
        /// Listen address (host:port)
        #[arg(long, visible_alias = "bind", default_value = "127.0.0.1:9400")]
        listen: String,
        /// Enable CUDA GPU fast-check offload
        #[arg(long, default_value_t = false)]
        gpu_enable: bool,
        /// Shared API token required via `X-Turbo-Token` or `Authorization: Bearer` (falls back to TURBO_LEAN_API_TOKEN)
        #[arg(long)]
        api_token: Option<String>,
        /// Explicitly allow unauthenticated HTTP requests when bound strictly to loopback (127.0.0.1 / ::1)
        #[arg(long, default_value_t = false)]
        allow_unauthenticated_local: bool,
    },
    /// CI verification gate with Trusted vs Untrusted PR sandboxing, axiom hygiene, and kernel attestation
    CiVerify {
        /// Verification mode: 'trusted' or 'untrusted'
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Trusted git revision supplying allowlists (without --base, use restrictive defaults)
        #[arg(long)]
        base: Option<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional path to write a cryptographic JSON verification receipt
        #[arg(long)]
        receipt: Option<PathBuf>,
        /// Optional Ed25519 signing key (32-byte hex seed; falls back to TURBO_LEAN_RECEIPT_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Seed TheoremProofCAS with all verified theorem shards after CI verification succeeds
        #[arg(long, default_value_t = false)]
        seed_shards: bool,
        /// Optional subdirectory or file scope to restrict verification to (e.g. ProximityPrize/SubmissionUpper)
        #[arg(long)]
        scope: Option<PathBuf>,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Seed TheoremProofCAS with theorem shards from verified/hygienic project modules in a single SQLite transaction
    SeedShards {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Trust domain ('trusted' or 'untrusted:<id>')
        #[arg(long, default_value = "trusted")]
        trust_domain: String,
        /// Require a pre-compiled .olean in .lake/build/lib/lean for each seeded module
        #[arg(long, default_value_t = false)]
        require_olean: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Adopt up-to-date on-disk .olean artifacts into per-module CAS after batched kernel audit/replay
    SeedOleans {
        /// Project root directory
        #[arg(short = 'p', long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional Lake library/module targets to scope seeding to (repeatable)
        #[arg(long = "target")]
        targets: Vec<String>,
        /// Maximum parallel module workers (0 = auto)
        #[arg(short = 'j', long, default_value_t = 0)]
        jobs: usize,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Verify a cryptographic CI verification receipt and detect any altered theorem statements in < 1 ms
    VerifyReceipt {
        /// Path to the verification receipt JSON file (positional)
        receipt: Option<PathBuf>,
        /// Path to the verification receipt JSON file (--receipt flag)
        #[arg(long = "receipt")]
        receipt_flag: Option<PathBuf>,
        /// Optional expected project-wide InterfaceHash (BLAKE3 hex)
        #[arg(long)]
        expected_interface_hash: Option<String>,
        /// Require an exact, independently supplied CI or pr-verify action key (does not authenticate the receipt)
        #[arg(long)]
        expected_action_key: Option<String>,
        /// Optional baseline receipt JSON file to diff per-file theorem interfaces against
        #[arg(long)]
        baseline_receipt: Option<PathBuf>,
        /// Optional Ed25519 public key (32-byte hex; falls back to TURBO_LEAN_RECEIPT_VERIFY_PUBKEY)
        #[arg(long)]
        verify_pubkey: Option<String>,
        /// Fail closed if the receipt does not carry a valid Ed25519 signature
        #[arg(long, default_value_t = false)]
        require_signature: bool,
    },
    /// Git-aware incremental PR verifier: diffs against `--base <git-ref>` and verifies only modified theorem proofs in isolation
    PrVerify {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Baseline git reference to compare against (e.g. HEAD, origin/main)
        #[arg(long, default_value = "HEAD")]
        base: String,
        /// Verification mode: 'trusted' or 'untrusted'
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Fail closed immediately if any theorem statement or definition signature changed relative to --base
        #[arg(long, default_value_t = false)]
        disallow_statement_changes: bool,
        /// Optional path to write a cryptographic JSON verification receipt
        #[arg(long)]
        receipt: Option<PathBuf>,
        /// Optional Ed25519 signing key (32-byte hex seed; falls back to TURBO_LEAN_RECEIPT_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Offload uncached theorem shard verification to a remote `turbo-lean serve` HTTP endpoint (e.g. http://127.0.0.1:9400)
        #[arg(long)]
        remote_http: Option<String>,
        /// Optional subdirectory or file scope to restrict verification to (e.g. ProximityPrize/SubmissionUpper)
        #[arg(long)]
        scope: Option<PathBuf>,
        /// Emit cone pruning statistics (`total_project_theorems`, `dirty_cone_theorems`, `pruned_percentage`, `estimated_lake_build_saved_ms`)
        #[arg(long, default_value_t = false)]
        cone_stats: bool,
        /// Cap the maximum number of cone verification jobs (`0` = uncapped)
        #[arg(long, default_value_t = 0)]
        max_cone_jobs: usize,
        /// Absolute external kernel checker path outside the checkout for dual-auditor cross-checking
        #[arg(long)]
        nanoda_bin: Option<PathBuf>,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Unified sub-millisecond to few-millisecond agent verification funnel:
    /// Stage 0 (hygiene & cone cache) -> Stage 1 (spec vacuity & certified fast-check with hypothesis suggestion) -> Stage 2 (Zygote kernel verification)
    #[command(visible_alias = "prove-step")]
    AgentStep {
        /// Path to the .lean file
        file: PathBuf,
        /// Optional declaration name to verify
        #[arg(long)]
        decl: Option<String>,
        /// Optional Lean project root
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Enable low-memory mode
        #[arg(long)]
        low_memory: bool,
    },
    /// Audit theorem specifications for vacuous preconditions, postcondition tightness, and anti-reward-hacking policy compliance
    AuditSpec {
        /// Path(s) to the .lean file(s) or directory(s)
        #[arg(required = true, num_args = 1..)]
        files: Vec<PathBuf>,
        /// Optional declaration name
        #[arg(long)]
        decl: Option<String>,
        /// Policy preset (`permissive` | `default` | `strict-proofs`)
        #[arg(long)]
        policy: Option<String>,
        /// Explicit path to `turbo-lean.toml` or JSON policy configuration
        #[arg(long)]
        config: Option<PathBuf>,
        /// Additional forbidden namespace(s) for audited files
        #[arg(long = "forbid-namespace")]
        forbid_namespaces: Vec<String>,
        /// Additional forbidden declaration kind(s) (e.g. `inductive`, `structure`, `def`)
        #[arg(long = "forbid-decl-kinds", value_delimiter = ',')]
        forbid_decl_kinds: Vec<String>,
        /// Fail (`ok: false`, non-zero exit) when zero theorem/lemma specifications are recognized
        #[arg(long)]
        require_nonempty: bool,
        /// Kernel-backed witness: also audit each file's compiled `.olean` in the Lean kernel
        /// (axioms incl. `sorryAx`, `native_decide`, `implemented_by`/`extern`, `unsafe`) and
        /// fail closed when the `.olean` is missing, stale or tampered
        #[arg(long)]
        kernel: bool,
        /// Enforce `--proved-runs` executable reachability from `main`/`@[export]`/`certs/`
        /// across `@[csimp]`, `@[implemented_by]`, and compiled LCNF/IR (with line-locked
        /// `TRUSTED.md` pins for reachable runtime boundaries, module-wide `0 sorryAx` /
        /// `0 native_decide` / `0 trustCompiler` across all declarations, universal extensional
        /// `twins` lint, and in-process `TurboLean.ProvedRuns.verifyProvedRunsCertificate`)
        #[arg(long)]
        proved_runs: bool,
        /// Explicit path to a line-locked `TRUSTED.md` waiver manifest for `--proved-runs`
        /// (defaults to `<project_root>/TRUSTED.md` when present)
        #[arg(long)]
        trusted_manifest: Option<PathBuf>,
        /// Lean project root; relative `FILES` are resolved against it (like `check`)
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    #[command(
        about = "Source-level human spec card: contract surface, syntactic refs, hygiene, and audit witnesses"
    )]
    SpecCard {
        #[arg(required = true, num_args = 1.., help = "Path(s) to .lean file(s) or directory(s)")]
        files: Vec<PathBuf>,
        #[arg(long, help = "Declaration name to card")]
        decl: Option<String>,
        #[arg(long, help = "Policy preset: permissive, default, or strict-proofs")]
        policy: Option<String>,
        #[arg(long, help = "Explicit turbo-lean.toml or JSON policy configuration")]
        config: Option<PathBuf>,
        #[arg(
            long,
            help = "Keep declarations extract_public_signature treats as public"
        )]
        public_only: bool,
    },
    /// Deterministic fast evaluation of a Lean file (preserving all info/warning/error messages and stdout, drop-in for `lean <file.lean>`)
    Eval {
        /// Path to the Lean file to evaluate
        file: PathBuf,
        /// Project root directory (defaults to file parent or current directory)
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Optional override for LEAN_PATH (defaults to LEAN_PATH env var or lake env)
        #[arg(long)]
        lean_path: Option<String>,
        /// Per-request wall-clock timeout in milliseconds (0 = no artificial timeout; exits 124 on timeout)
        #[arg(long, default_value_t = 0)]
        timeout_ms: u64,
        /// Self-test determinism by comparing output against a fresh `lean <file>` process and failing closed on any difference
        #[arg(long)]
        verify_determinism: bool,
    },
    /// Deduplicate .lake/packages across multi-agent git worktrees via CAS hardlinks and compact .git packs preserving HEAD
    WorktreeDedup {
        /// Path to the Lean project root
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Run the Model Context Protocol (MCP) JSON-RPC 2.0 server over stdio with token-compacting diagnostics & live /dev/shm agent analytics
    Mcp {
        /// Optional Lean project root directory
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Build the proof worker for a project's toolchain in the background.
    #[command(hide = true)]
    PrewarmWorker {
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Register the MCP server with this machine's coding agents (Claude Code, Codex, OpenCode)
    Setup {
        /// Agent to configure (`auto` = every detected agent; `all` = try all three)
        #[arg(long, value_enum, default_value = "auto")]
        agent: onboarding::AgentChoice,
        /// `user` registers once for every project; `project` writes `.mcp.json`, `opencode.json` and
        /// `.codex/config.toml` in the project root (default: `project` with `--project-dir`, else `user`)
        #[arg(long, value_enum)]
        scope: Option<onboarding::Scope>,
        /// Project directory (defaults to the current one); implies `--scope project`
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Show what would change without writing anything
        #[arg(long)]
        dry_run: bool,
    },
    /// Diagnose the install: toolchain, git >= 2.46, bwrap, MCP handshake and agent registration
    Doctor {
        /// Project directory (defaults to the current one)
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Inspect or reset live multi-agent /dev/shm latency, bottleneck, and token-efficiency analytics
    Analytics {
        /// Reset accumulated analytics counters
        #[arg(long, default_value_t = false)]
        reset: bool,
    },
    /// Inspect or persistently configure telemetry (`status`, `enable`, `disable`, `local`) in `~/.config/turbo-lean/config.toml`
    Telemetry {
        /// Action: `status` (default), `enable` (opt-in to remote anonymous telemetry), `disable` (turn off all telemetry), or `local` (local metrics only)
        #[arg(default_value = "status")]
        action: String,
        /// Optional Lean project directory to inspect `<project_dir>/turbo-lean.toml`
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Request and retrieve a verified prebuilt artifact or failing-module diagnostic from a remote prebuild coordinator
    RemotePrebuild {
        /// Remote prebuild coordinator URL or base origin (falls back to TURBO_LEAN_REMOTE_PREBUILD_URL; base origins auto-resolve to /v1/prebuilds)
        #[arg(long, env = "TURBO_LEAN_REMOTE_PREBUILD_URL")]
        url: String,
        /// Lean project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional git repository clone URL override (auto-detected from git remote / GITHUB_REPOSITORY)
        #[arg(long)]
        repo_url: Option<String>,
        /// Optional git commit SHA override (auto-detected from HEAD / GITHUB_SHA)
        #[arg(long)]
        commit_sha: Option<String>,
        /// Explicit space- or comma-separated target modules to prebuild (e.g. `Solution`)
        #[arg(long, value_delimiter = ',')]
        targets: Vec<String>,
        /// Optional requested artifact format (e.g. `export.zst` or `tlpack`)
        #[arg(long)]
        artifact_format: Option<String>,
        /// Optional local path to stream and SHA-256-verify the ready artifact into
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Optional bearer token (falls back to TURBO_LEAN_REMOTE_TOKEN or TURBO_LEAN_API_TOKEN)
        #[arg(long)]
        token: Option<String>,
        /// Maximum wall-clock wait time in seconds before emitting a clean `fallback` status
        #[arg(long, default_value_t = 300)]
        timeout_secs: u64,
        /// Poll interval in milliseconds while the remote job is queued/running
        #[arg(long, default_value_t = 1000)]
        poll_interval_ms: u64,
        /// Proceed although the local checkout differs from the commit the remote builds (uncommitted/untracked files or another HEAD); the result is flagged `working_tree_dirty`
        #[arg(long)]
        allow_dirty: bool,
    },
    /// Rolling GitHub Pre-Release portable CAS sync (`cache push` / `cache pull`)
    Cache {
        #[command(subcommand)]
        command: cache_sync::CacheCommands,
    },    /// Portable Ed25519-signed kernel-replay authority bundles (`authority export` / `authority import`)
    Authority {
        #[command(subcommand)]
        command: authority_pack::AuthorityCommands,
    },
}

#[derive(Subcommand)]
enum DaemonCommands {
    /// Stop local servers and workers and remove their owned staging files
    Stop,
}

fn main() -> Result<()> {
    #[cfg(target_os = "linux")]
    {
        let mut args = std::env::args_os().skip(1);
        if args.next().as_deref() == Some(std::ffi::OsStr::new(zygote::LANDLOCK_EXEC)) {
            return zygote::landlock_exec(args);
        }
    }
    let process_t0 = std::time::Instant::now();
    let cli = Cli::parse();
    if std::env::var_os("TURBO_LEAN_DAEMON").is_some() {
        for k in ["LEAN_PATH", "TURBO_LEAN_PROJECT_DIR", "TURBO_LEAN_CALLER_CWD"] {
            std::env::remove_var(k);
        }
    } else if let Some(anchored_lp) = module_builder::caller_lean_path_utf8()? {
        std::env::set_var("LEAN_PATH", anchored_lp);
    }
    // Global flags (`--max-memory-mb`, `--no-auto-worktree-link`, `--no-rebuild-upstream` /
    // `--frozen-cone`) must reach the process env before ANY early return (the `daemon`
    // short-circuit below) or lifecycle/one-shot setup, not only inside `run`. Idempotent.
    apply_global_cli_env(&cli);
    let check_phase_timer = matches!(&cli.command, Commands::Check { .. })
        .then(|| phase_timing::PhaseTimer::from_start(process_t0));
    let _check_phase_guard = check_phase_timer
        .as_ref()
        .map(phase_timing::activate_phase_timer);
    // `check` and `agent-step` vouch for declarations, not for the modules that use them: when the
    if matches!(&cli.command, Commands::Daemon { .. }) {
        return run(cli);
    }
    if let Commands::PrewarmWorker { project_dir } = &cli.command {
        let note = zygote::ensure_worker_for_project(project_dir, cli.cache_dir.as_deref())?;
        eprintln!("turbo-lean: proof worker ready ({})", note.as_deref().unwrap_or("already built"));
        return Ok(());
    }
    match &cli.command {
        Commands::Setup {
            agent,
            scope,
            project_dir,
            dry_run,
        } => {
            let scope = onboarding::effective_scope(*scope, project_dir.as_deref());
            let dir = project_dir.as_deref().unwrap_or(Path::new("."));
            return onboarding::run_setup(*agent, scope, dir, *dry_run, cli.json);
        }
        Commands::Doctor { project_dir } => return onboarding::run_doctor(project_dir, cli.json),
        _ => {}
    }
    let _lifecycle = if matches!(
        &cli.command,
        Commands::Serve { .. }
            | Commands::Mcp { .. }
            | Commands::Gc { .. }
            | Commands::Impact { .. }
    ) {
        None
    } else {
        Some(zygote::lifecycle_lock(false)?)
    };
    let _one_shot = if matches!(&cli.command, Commands::Impact { .. }) {
        None
    } else {
        Some(zygote::OneShotGuard::new(cli.no_daemon)?)
    };
    phase_timing::record_active_span_since("cli_startup", process_t0);
    shm_cache::reset_recorded_child_exit_status();
    let receipt_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT").map(PathBuf::from);
    let oom_before = receipt_path
        .as_ref()
        .and_then(|_| shm_cache::current_cgroup_oom_kill_count());
    let tracked_project_dir = match &cli.command {
        Commands::Build { project_dir, .. }
        | Commands::Check { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::CiVerify { project_dir, .. }
        | Commands::PrVerify { project_dir, .. } => Some(project_dir.clone()),
        _ => None,
    };
    install_invocation_receipt_context(InvocationReceiptContext {
        receipt_path,
        started: process_t0,
        oom_before,
        project_dir: tracked_project_dir,
        preflight_passed: false,
    });
    let res = run(cli).map_err(zygote::with_timeout_knob_hint);
    let emitted = finish_invocation_receipt(res.is_ok(), None, None);
    if let (Err(ref err), Some(code)) = (&res, emitted.as_ref().and_then(receipt_sigkill_exit_code))
    {
        eprintln!("Error: {err:?}");
        std::process::exit(code);
    }
    res
}

/// Exit `137` for a failed invocation whose emitted receipt attributes the terminal failure to an
/// unrecovered child `SIGKILL` / exit `137` (recovered crashes are withdrawn from the ledger).
fn receipt_sigkill_exit_code(receipt: &shm_cache::BuildReceipt) -> Option<i32> {
    #[cfg(unix)]
    let killed =
        receipt.signal == Some(libc::SIGKILL) || receipt.exit_code == Some(128 + libc::SIGKILL);
    #[cfg(not(unix))]
    let killed = receipt.exit_code == Some(137);
    killed.then_some(137)
}

struct InvocationReceiptContext {
    receipt_path: Option<PathBuf>,
    started: std::time::Instant,
    oom_before: Option<u64>,
    project_dir: Option<PathBuf>,
    preflight_passed: bool,
}

static INVOCATION_RECEIPT_CTX: std::sync::Mutex<Option<InvocationReceiptContext>> =
    std::sync::Mutex::new(None);

fn install_invocation_receipt_context(ctx: InvocationReceiptContext) {
    *INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = Some(ctx);
}

fn mark_invocation_preflight_passed() {
    if let Some(ctx) = INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_mut()
    {
        ctx.preflight_passed = true;
    }
}

/// Persist this invocation's peak RSS for future pre-flight guards (only once pre-flight passed)
/// and, under `TURBO_LEAN_BUILD_RECEIPT=<path>`, atomically emit and return a structured JSON
/// receipt with the real child `ExitStatus` (`SIGKILL` / `137` / signal / exit code), peak RSS,
/// and cgroup `oom_kill` delta. Returns `None` when no receipt was requested.
fn finish_invocation_receipt(
    ok: bool,
    fallback_exit_code: Option<i32>,
    explicit_status: Option<&std::process::ExitStatus>,
) -> Option<shm_cache::BuildReceipt> {
    let ctx = INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()?;
    let recorded_child = shm_cache::take_recorded_child_exit_status();
    let peak_rss_kib = match (
        shm_cache::self_peak_rss_kib(),
        shm_cache::children_peak_rss_kib(),
    ) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, b) => a.or(b),
    };
    if ctx.preflight_passed {
        if let (Some(proj), Some(kib)) = (ctx.project_dir.as_deref(), peak_rss_kib) {
            shm_cache::record_project_peak_rss_kib(proj, kib);
        }
    }
    let path = ctx.receipt_path.as_ref()?;
    let cgroup_oom_kill = shm_cache::cgroup_oom_kill_delta(
        ctx.oom_before,
        shm_cache::current_cgroup_oom_kill_count(),
    );
    let olean_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT_OLEAN").map(PathBuf::from);
    let receipt = shm_cache::BuildReceipt::for_invocation(
        ok,
        explicit_status,
        recorded_child.as_ref(),
        fallback_exit_code,
        ctx.started.elapsed(),
        peak_rss_kib,
        cgroup_oom_kill,
        olean_path.as_deref(),
    );
    if let Err(e) = shm_cache::write_build_receipt_atomic(path, &receipt) {
        eprintln!(
            "[turbo-lean] failed to write build receipt {}: {e}",
            path.display()
        );
    }
    Some(receipt)
}

#[cfg(all(test, unix))]
mod invocation_receipt_tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    #[test]
    fn test_sigkill_exit_remap_is_receipt_gated() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let ctx = |receipt_path| InvocationReceiptContext {
            receipt_path,
            started: std::time::Instant::now(),
            oom_before: None,
            project_dir: None,
            preflight_passed: false,
        };
        // No `TURBO_LEAN_BUILD_RECEIPT`: no receipt, so a child SIGKILL never remaps the exit code.
        shm_cache::reset_recorded_child_exit_status();
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(libc::SIGKILL));
        install_invocation_receipt_context(ctx(None));
        assert!(finish_invocation_receipt(false, None, None).is_none());
        assert_eq!(
            shm_cache::take_recorded_child_exit_status(),
            None,
            "ledger drained"
        );

        // With a receipt: an unrecovered SIGKILL exits 137, an ordinary failure does not.
        let dir = std::env::temp_dir().join(format!("tl-inv-receipt-{}", std::process::id()));
        let path = dir.join("r.json");
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(libc::SIGKILL));
        install_invocation_receipt_context(ctx(Some(path.clone())));
        let r = finish_invocation_receipt(false, None, None).expect("receipt");
        assert_eq!(receipt_sigkill_exit_code(&r), Some(137));
        assert!(path.is_file());
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(1 << 8));
        install_invocation_receipt_context(ctx(Some(path.clone())));
        let r = finish_invocation_receipt(false, None, None).expect("receipt");
        assert_eq!(receipt_sigkill_exit_code(&r), None);
        assert_eq!(r.exit_code, Some(1));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// `file` under `--project-dir` when relative and present there, as `check` resolves it.
fn under_project_dir(project_dir: Option<&Path>, file: &Path) -> PathBuf {
    match project_dir {
        Some(dir) if file.is_relative() && dir.join(file).exists() => dir.join(file),
        _ => file.to_path_buf(),
    }
}

#[cfg(test)]
mod global_cli_flag_tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn no_rebuild_upstream_and_frozen_cone_parse_globally_and_reach_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env = module_builder::NO_REBUILD_UPSTREAM_ENV;
        let saved = std::env::var(env).ok();

        // Default: off.
        let cli = Cli::try_parse_from(["turbo-lean", "build"]).expect("plain build parses");
        assert!(!cli.no_rebuild_upstream);

        // Both spellings, before and after the subcommand (global flag), including the
        // `daemon` subcommand whose `main` path short-circuits before `run`.
        for args in [
            vec!["turbo-lean", "--no-rebuild-upstream", "build"],
            vec!["turbo-lean", "build", "--no-rebuild-upstream"],
            vec!["turbo-lean", "--frozen-cone", "build"],
            vec!["turbo-lean", "check", "--frozen-cone", "Main.lean"],
            vec!["turbo-lean", "--frozen-cone", "daemon", "stop"],
            vec!["turbo-lean", "daemon", "stop", "--no-rebuild-upstream"],
        ] {
            let cli = Cli::try_parse_from(args.clone())
                .unwrap_or_else(|e| panic!("{args:?} must parse: {e}"));
            assert!(cli.no_rebuild_upstream, "{args:?} must enable the flag");
            std::env::remove_var(env);
            apply_global_cli_env(&cli);
            assert!(
                module_builder::no_rebuild_upstream_enabled(),
                "{args:?} must reach the freshness gates via the env"
            );
        }

        match saved {
            Some(v) => std::env::set_var(env, v),
            None => std::env::remove_var(env),
        }
    }

    #[test]
    fn project_dir_is_accepted_by_fast_check_audit_spec_and_setup() {
        let parse = |args: &str| Cli::try_parse_from(args.split(' ')).unwrap().command;
        let cmd = parse("turbo-lean fast-check A.lean --decl t --project-dir /p");
        assert!(matches!(cmd, Commands::FastCheck { project_dir: Some(p), .. } if p == Path::new("/p")));
        let cmd = parse("turbo-lean audit-spec A.lean B.lean --project-dir .");
        assert!(matches!(cmd, Commands::AuditSpec { files, project_dir: Some(_), .. } if files.len() == 2));
        let scope = |args: &str| match parse(args) {
            Commands::Setup { scope, project_dir, .. } => {
                onboarding::effective_scope(scope, project_dir.as_deref())
            }
            _ => unreachable!(),
        };
        use onboarding::Scope::{Project, User};
        assert_eq!(scope("turbo-lean setup"), User);
        assert_eq!(scope("turbo-lean setup --project-dir ."), Project);
        assert_eq!(scope("turbo-lean setup --scope project"), Project);
        assert_eq!(scope("turbo-lean setup --scope user --project-dir ."), User);
        // Relative files resolve under --project-dir when they exist there; otherwise unchanged.
        let dir = std::env::temp_dir().join(format!("tl_under_dir_{}", std::process::id()));
        std::fs::create_dir_all(dir.join("Sub")).unwrap();
        std::fs::write(dir.join("Sub/A.lean"), "").unwrap();
        let under = |dir: Option<&Path>, f: &str| under_project_dir(dir, Path::new(f));
        assert_eq!(under(Some(&dir), "Sub/A.lean"), dir.join("Sub/A.lean"));
        assert_eq!(under(Some(&dir), "Missing.lean"), Path::new("Missing.lean"));
        assert_eq!(under(Some(&dir), "/abs/X.lean"), Path::new("/abs/X.lean"));
        std::fs::remove_dir_all(dir).unwrap();
    }
}

fn exit_with_receipt(code: i32, explicit_status: Option<&std::process::ExitStatus>) -> ! {
    let _ = finish_invocation_receipt(code == 0, Some(code), explicit_status);
    std::process::exit(code);
}

pub(crate) fn apply_global_cli_env(cli: &Cli) {
    if let Some(mb) = cli.max_memory_mb {
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", mb.to_string());
    }
    if cli.no_auto_worktree_link {
        std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", "1");
    }
    // #483.2 / #339 (P10): `--no-rebuild-upstream` / `--frozen-cone` flips the freshness gates
    // (`module_builder::no_rebuild_upstream_enabled`) so leaf workers fail fast on a missing or
    // stale upstream `.olean` instead of silently triggering an upstream rebuild.
    if cli.no_rebuild_upstream {
        std::env::set_var(module_builder::NO_REBUILD_UPSTREAM_ENV, "1");
    }
}

fn run(cli: Cli) -> Result<()> {
    module_builder::ensure_caller_lean_path_utf8()?;
    let run_setup_started = std::time::Instant::now();
    apply_global_cli_env(&cli);
    if let Some((what, project_dir)) = match &cli.command {
        Commands::Build { project_dir, .. } => Some(("build", project_dir.as_path())),
        Commands::Check { project_dir, .. } => Some(("check", project_dir.as_path())),
        Commands::SeedOleans { project_dir, .. } => Some(("seed-oleans", project_dir.as_path())),
        Commands::CiVerify { project_dir, .. } => Some(("ci-verify", project_dir.as_path())),
        Commands::PrVerify { project_dir, .. } => Some(("pr-verify", project_dir.as_path())),
        _ => None,
    } {
        let receipt_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT").map(PathBuf::from);
        let historical_peak_mb =
            shm_cache::resolve_historical_peak_rss_mb(Some(project_dir), receipt_path.as_deref());
        let target_label = project_dir
            .file_name()
            .and_then(|n| n.to_str())
            .filter(|s| !s.is_empty() && *s != ".")
            .map(|name| format!("turbo-lean {what} ({name})"))
            .unwrap_or_else(|| format!("turbo-lean {what}"));
        shm_cache::preflight_memory_guard_live(&target_label, historical_peak_mb)?;
        mark_invocation_preflight_passed();
        // `check --jobs` is exported command-wide; `seed-oleans --jobs` scopes `TURBO_LEAN_JOBS`
        // itself and only sizes the memory-bounded replay budget (`TURBO_LEAN_REPLAY_JOBS`).
        let (export_jobs, budget_jobs) = match &cli.command {
            Commands::Check { jobs, .. } => (*jobs, None),
            Commands::SeedOleans { jobs, .. } => (None, Some(*jobs).filter(|&j| j > 0)),
            _ => (None, None),
        };
        zygote::export_replay_worker_budget(export_jobs, budget_jobs);
    }
    if let Commands::Daemon {
        command: DaemonCommands::Stop,
    } = &cli.command
    {
        let stopped = zygote::stop_daemons(cli.cache_dir.as_deref())?;
        println!(
            "{}",
            serde_json::json!({"status": "stopped", "processes": stopped})
        );
        return Ok(());
    }

    if let Commands::Check {
        allow_sorry,
        ref mode,
        untrusted,
        ..
    } = cli.command
    {
        let env_trust_untrusted = std::env::var("TURBO_LEAN_TRUST_DOMAIN")
            .ok()
            .map(|v| {
                let t = v.trim();
                t.eq_ignore_ascii_case("untrusted") || t.starts_with("untrusted:")
            })
            .unwrap_or(false);
        let is_untrusted = untrusted
            || env_trust_untrusted
            || mode.eq_ignore_ascii_case("untrusted")
            || mode.starts_with("untrusted:");
        if !untrusted && !mode.eq_ignore_ascii_case("trusted") && !is_untrusted {
            anyhow::bail!(
                "Invalid `--mode {}` for `turbo-lean check`: expected `trusted` or `untrusted`",
                mode
            );
        }
        if allow_sorry && is_untrusted {
            anyhow::bail!(
                "`--allow-sorry` is strictly restricted to trusted interactive `turbo-lean check` and cannot be combined with `--untrusted` or `--mode untrusted`"
            );
        }
        if is_untrusted {
            anyhow::bail!(
                "`turbo-lean check` is an interactive trusted command; for untrusted verification use `turbo-lean pr-verify --mode untrusted` or `turbo-lean ci-verify --mode untrusted`"
            );
        }
    }

    let (tel_dir, trust_proj_toml) = match &cli.command {
        Commands::PrVerify {
            mode, project_dir, ..
        }
        | Commands::CiVerify {
            mode, project_dir, ..
        } => (Some(project_dir.as_path()), mode != "untrusted"),
        Commands::Check { project_dir, .. }
        | Commands::Build { project_dir, .. }
        | Commands::SeedShards { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::WorktreeDedup { project_dir } => (Some(project_dir.as_path()), true),
        Commands::AgentStep {
            project_dir, file, ..
        }
        | Commands::Eval {
            project_dir, file, ..
        } => (project_dir.as_deref().or_else(|| file.parent()), true),
        Commands::Mcp { project_dir }
        | Commands::Gc { project_dir, .. } => (project_dir.as_deref(), true),
        _ => (None, true),
    };
    if !trust_proj_toml {
        std::env::set_var("TURBO_LEAN_TRUST_PROJECT_TELEMETRY", "0");
    }
    let is_telemetry_cmd = matches!(cli.command, Commands::Telemetry { .. });
    // MCP resolves consent per request; do not promote startup project policy into env.
    if cli.no_telemetry {
        std::env::set_var("TURBO_LEAN_TELEMETRY", "off");
        std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
    } else if let Some(ref mode) = cli.telemetry {
        let trimmed = mode.trim();
        std::env::set_var("TURBO_LEAN_TELEMETRY", trimmed);
        if matches!(
            trimmed.to_ascii_lowercase().as_str(),
            "0" | "off" | "false" | "no" | "none" | "disable" | "disabled"
        ) {
            std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
        }
    } else if !is_telemetry_cmd
        && !matches!(cli.command, Commands::Mcp { .. })
        && std::env::var("TURBO_LEAN_TELEMETRY").is_err()
    {
        let pol = mcp::resolve_telemetry_policy_with_trust(tel_dir, trust_proj_toml);
        if !pol.enabled {
            std::env::set_var("TURBO_LEAN_TELEMETRY", "off");
            std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
        } else if pol.remote {
            std::env::set_var(
                "TURBO_LEAN_TELEMETRY",
                if pol.mode == "full" { "full" } else { "remote" },
            );
        } else if pol.mode == "local" {
            std::env::set_var("TURBO_LEAN_TELEMETRY", "local");
        }
    } else if !is_telemetry_cmd
        && !mcp::resolve_telemetry_policy_with_trust(tel_dir, trust_proj_toml).enabled
    {
        std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
    }

    if let Commands::Telemetry {
        ref action,
        ref project_dir,
    } = cli.command
    {
        return mcp::run_telemetry_command(action, project_dir.as_deref(), cli.json);
    }

    // Project settings from `turbo-lean.toml` (at `--base` for PR/CI verification),
    // unless set explicitly in the environment inherited by workers and daemons:
    // the axiom allowlist and the per-theorem
    // zygote timeout (`check --timeout` wins over `[zygote] timeout_secs`).
    let here = std::path::Path::new(".");
    let eval_project_root = match &cli.command {
        Commands::Eval {
            project_dir, file, ..
        } => Some(lake_build::find_project_root(
            project_dir.as_deref().unwrap_or(file),
        )),
        Commands::AgentStep {
            project_dir, file, ..
        } => Some(
            project_dir
                .as_ref()
                .map(|p| p.to_path_buf())
                .unwrap_or_else(|| lake_build::find_project_root(file)),
        ),
        _ => None,
    };
    let (dir, rev) = match &cli.command {
        Commands::Check {
            file, project_dir, ..
        } => {
            let check_cfg_dir = if project_dir == std::path::Path::new(".") {
                lake_build::find_project_root(file)
            } else {
                project_dir.clone()
            };
            (Some(check_cfg_dir), None)
        }
        Commands::PrVerify {
            project_dir, base, ..
        } => (Some(project_dir.clone()), Some(base.as_str())),
        Commands::CiVerify {
            project_dir,
            base: Some(base),
            ..
        } => (Some(project_dir.clone()), Some(base.as_str())),
        Commands::CiVerify { base: None, .. } => (None, None),
        Commands::Build { project_dir, .. }
        | Commands::SeedShards { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::HydrateTraces { project_dir } => (Some(project_dir.clone()), None),
        // Root modules' environment digests bind the kernel policy, read like `build`.
        Commands::Authority { command } => (Some(command.project_dir().to_path_buf()), None),
        Commands::Impact {
            file,
            project_dir,
            changed_from,
            ..
        } => {
            let imp_dir = if let Some(p) = project_dir {
                Some(p.clone())
            } else if changed_from.is_some() {
                Some(here.to_path_buf())
            } else {
                file.as_ref().map(|f| lake_build::find_project_root(f))
            };
            (imp_dir, None)
        }
        Commands::AgentStep { .. } | Commands::Eval { .. } => (eval_project_root.clone(), None),
        // `--cone` builds the dependency cone, so it reads `[host_effects] trust` like `build`.
        Commands::Export {
            cone, project_dir, ..
        } => (export_config_dir(cone.as_deref(), project_dir.as_deref()), None),
        Commands::Mcp { project_dir } => (
            Some(project_dir.clone().unwrap_or_else(|| here.to_path_buf())),
            None,
        ),
        // Dependency-cone keys bind `[host_effects] trust`: read it like the builds that use them
        // (at `--base` for a pinned pull).
        Commands::Cache {
            command: cache_sync::CacheCommands::Push { project_dir, .. },
        } => (Some(project_dir.clone()), None),
        Commands::Cache {
            command: cache_sync::CacheCommands::Pull {
                project_dir, base, ..
            },
        } => (Some(project_dir.clone()), base.as_deref()),
        _ => (None, None),
    };
    let cli_excludes: &[String] = match &cli.command {
        Commands::Build { exclude, .. }
        | Commands::Check { exclude, .. }
        | Commands::CiVerify { exclude, .. }
        | Commands::SeedShards { exclude, .. }
        | Commands::SeedOleans { exclude, .. }
        | Commands::PrVerify { exclude, .. } => exclude.as_slice(),
        _ => &[],
    };
    let normalized_cli_excludes: Vec<String> = cli_excludes
        .iter()
        .flat_map(|s| s.split(','))
        .map(splitter::normalize_exclude_pattern)
        .filter(|s| !s.is_empty())
        .collect();
    if normalized_cli_excludes.is_empty() {
        std::env::remove_var(splitter::CLI_EXCLUDE_ENV);
    } else {
        std::env::set_var(splitter::CLI_EXCLUDE_ENV, normalized_cli_excludes.join(","));
    }
    let exclude_root_dir: Option<PathBuf> = match &cli.command {
        Commands::CiVerify {
            project_dir,
            base: None,
            ..
        } => Some(project_dir.clone()),
        _ => dir.clone(),
    };
    if let Some(ref er) = exclude_root_dir {
        let canon_er = er.canonicalize().unwrap_or_else(|_| er.clone());
        std::env::set_var(splitter::EXCLUDE_ROOT_ENV, canon_er);
    } else {
        std::env::remove_var(splitter::EXCLUDE_ROOT_ENV);
    }
    let exclude_from_config =
        std::env::var(splitter::EXCLUDE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    let kernel_from_config =
        std::env::var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if matches!(&cli.command, Commands::CiVerify { base: None, .. }) {
        // Neither checkout policy nor inherited allowlists can authorize CI
        // without a trusted revision, in either execution mode.
        for key in [
            splitter::ALLOWED_AXIOMS_ENV,
            splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV,
            splitter::EXCLUDE_ENV,
            splitter::EXCLUDE_FROM_CONFIG_ENV,
            "TURBO_LEAN_ALLOWED_CSIMP",
            "TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_UNSAFE",
            "TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_FFI",
            "TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG",
            splitter::FFI_CACHE_SOURCES_ENV,
            splitter::HYGIENE_TEST_MODULES_ENV,
            splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            splitter::TRUSTED_HOST_EFFECTS_ENV,
            "TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG",
            splitter::TRUSTED_PURE_ELAB_ENV,
            "TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG",
            splitter::ALLOW_MACRO_CMD_ENV,
            splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV,
        ] {
            std::env::remove_var(key);
        }
        if kernel_from_config {
            std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
        eprintln!("[turbo-lean] ci-verify without --base: using restrictive default policy (no project allowlists)");
    }
    let from_cfg_env =
        std::env::var(splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV).as_deref() == Ok("1");
    let csimp_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG").as_deref() == Ok("1");
    let unsafe_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG").as_deref() == Ok("1");
    let impl_by_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG").as_deref() == Ok("1");
    if csimp_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG");
    }
    if unsafe_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_UNSAFE");
        std::env::remove_var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG");
    }
    let ffi_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG").as_deref() == Ok("1");
    if ffi_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG");
    }
    let host_effects_from_config =
        std::env::var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG").as_deref() == Ok("1");
    if host_effects_from_config && dir.is_none() {
        std::env::remove_var(splitter::TRUSTED_HOST_EFFECTS_ENV);
        std::env::remove_var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG");
    }
    // Always clear any inherited `TURBO_LEAN_TRUSTED_PURE_ELAB` / `TURBO_LEAN_PURE_ELAB_TRUST`
    // environment variables: `[host_effects] trust_pure_elab` MUST come strictly from config
    // (base-pinned in `pr-verify`, and forcibly disabled in `--mode untrusted`).
    std::env::remove_var(splitter::TRUSTED_PURE_ELAB_ENV);
    std::env::remove_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG");
    std::env::remove_var("TURBO_LEAN_PURE_ELAB_TRUST");
    let allow_macro_cmd_from_config =
        std::env::var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if allow_macro_cmd_from_config && dir.is_none() {
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV);
    }
    if cli.allow_macro_cmd {
        std::env::set_var(splitter::ALLOW_MACRO_CMD_ENV, "1");
        std::env::set_var(splitter::CLI_ALLOW_MACRO_CMD_ENV, "1");
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV);
    } else {
        std::env::remove_var(splitter::CLI_ALLOW_MACRO_CMD_ENV);
    }
    if impl_by_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG");
    }
    if exclude_from_config && dir.is_none() {
        std::env::remove_var(splitter::EXCLUDE_ENV);
        std::env::remove_var(splitter::EXCLUDE_FROM_CONFIG_ENV);
    }
    if kernel_from_config && dir.is_none() {
        std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
        std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
    }
    let cli_kernel_override = match &cli.command {
        Commands::Check { kernel, .. }
        | Commands::CiVerify { kernel, .. }
        | Commands::PrVerify { kernel, .. } => kernel.as_deref(),
        _ => None,
    };
    let caller_kernel_env = if kernel_from_config {
        None
    } else {
        std::env::var(kernel::KERNEL_ENGINE_ENV)
            .ok()
            .filter(|s| !s.trim().is_empty())
    };
    let mut config_kernel_setting: Option<String> = None;
    // `[ffi] cache_sources` and `[hygiene]` module lists come only from the project config.
    std::env::remove_var(splitter::FFI_CACHE_SOURCES_ENV);
    std::env::remove_var(splitter::HYGIENE_TEST_MODULES_ENV);
    std::env::remove_var(splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
    if let Some(ref dir) = dir {
        let config = splitter::read_project_config(dir, rev)?.unwrap_or_default();
        if let Some(warning) = shm_cache::unknown_project_toml_warning(&config) {
            eprintln!("turbo-lean: warning: {warning}");
        }
        config_kernel_setting = shm_cache::toml_value(&config, "kernel", "engine")
            .map(|v| shm_cache::unquote_toml_scalar(&v));
        if rev.is_some()
            || std::env::var_os("TURBO_LEAN_ALLOWED_CSIMP").is_none()
            || csimp_from_config
        {
            let allow = shm_cache::toml_string_array(&config, "csimp", "allow");
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_CSIMP",
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG", "1");
        }
        if rev.is_some()
            || std::env::var_os("TURBO_LEAN_ALLOWED_UNSAFE").is_none()
            || unsafe_from_config
        {
            let allow = shm_cache::toml_string_array(&config, "unsafe", "allow");
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_UNSAFE",
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG", "1");
        }
        if rev.is_some()
            || std::env::var_os("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY").is_none()
            || impl_by_from_config
        {
            let allow = shm_cache::toml_string_array(&config, "implemented_by", "allow");
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG", "1");
        }
        if rev.is_some() || std::env::var_os("TURBO_LEAN_ALLOWED_FFI").is_none() || ffi_from_config
        {
            // `[ffi] allow = ["Module=decl=c_symbol", ...]`: root-package `@[extern]` opaques the
            // project declares as trusted FFI, admitted by the kernel gate like pinned FFI packages.
            let allow = shm_cache::toml_string_array(&config, "ffi", "allow");
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI", allow.unwrap_or_default().join(","));
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG", "1");
        }
        // `[ffi] cache_sources = ["c/shim.c", "c/include/**"]`: opt-in to caching root-package
        // modules whose only runtime replacement is allowlisted `@[extern]`; the listed files are
        // bound into their module keys. Config only (base-pinned with `--base`), never inherited.
        let cache_sources = shm_cache::toml_string_array(&config, "ffi", "cache_sources");
        std::env::set_var(
            splitter::FFI_CACHE_SOURCES_ENV,
            cache_sources.unwrap_or_default().join(","),
        );
        // `[hygiene] test_modules = ["App.Tests.*"]`: test modules whose top-level `run_cmd`
        // is built (never cached) instead of refused.
        let test_modules = shm_cache::toml_string_array(&config, "hygiene", "test_modules");
        std::env::set_var(
            splitter::HYGIENE_TEST_MODULES_ENV,
            test_modules.unwrap_or_default().join(","),
        );
        let neg_control_modules =
            shm_cache::toml_string_array(&config, "hygiene", "negative_control_modules");
        std::env::set_var(
            splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            neg_control_modules.unwrap_or_default().join(","),
        );
        if rev.is_some()
            || std::env::var_os(splitter::TRUSTED_HOST_EFFECTS_ENV).is_none()
            || host_effects_from_config
        {
            // `[host_effects] trust = ["Mathlib.Tactic.Says", ...]`: clean git-pinned dependency
            // modules whose host reads the project declares harmless to their `.olean`.
            let trust = shm_cache::toml_string_array(&config, "host_effects", "trust");
            std::env::set_var(
                splitter::TRUSTED_HOST_EFFECTS_ENV,
                trust.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG", "1");
        }
        let pr_verify_untrusted = matches!(
            &cli.command,
            Commands::PrVerify { mode, .. } if mode == "untrusted"
        );
        if pr_verify_untrusted {
            // `--mode untrusted` forcibly disables `[host_effects] trust_pure_elab` and `--allow-macro-cmd`.
            std::env::set_var(splitter::TRUSTED_PURE_ELAB_ENV, "");
            std::env::set_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG", "1");
            std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
            std::env::remove_var(splitter::CLI_ALLOW_MACRO_CMD_ENV);
            std::env::set_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV, "1");
        } else {
            // `[host_effects] trust_pure_elab = ["Verity.Macro.*", ...]`: config-only pure
            // elaborator/macro module allowlist (base-pinned in `pr-verify`; never inherited from
            // caller env; still subject to mandatory defense-in-depth).
            let trust_pure =
                shm_cache::toml_string_array(&config, "host_effects", "trust_pure_elab");
            std::env::set_var(
                splitter::TRUSTED_PURE_ELAB_ENV,
                trust_pure.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG", "1");
            if !cli.allow_macro_cmd
                && (rev.is_some()
                    || std::env::var_os(splitter::ALLOW_MACRO_CMD_ENV).is_none()
                    || allow_macro_cmd_from_config)
            {
                let cfg_allow_macro =
                    shm_cache::toml_value(&config, "hygiene", "allow_macro_cmd")
                        .map(|v| shm_cache::unquote_toml_scalar(&v))
                        .is_some_and(|v| {
                            matches!(v.trim().to_ascii_lowercase().as_str(), "true" | "1")
                        });
                if cfg_allow_macro {
                    std::env::set_var(splitter::ALLOW_MACRO_CMD_ENV, "1");
                } else {
                    std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
                }
                std::env::set_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV, "1");
            }
        }
        if rev.is_some() || std::env::var_os(splitter::ALLOWED_AXIOMS_ENV).is_none() || from_cfg_env
        {
            let allow = shm_cache::toml_string_array(&config, "axioms", "allow");
            std::env::set_var(
                splitter::ALLOWED_AXIOMS_ENV,
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var(splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV, "1");
        }
        if rev.is_some() || std::env::var_os(splitter::EXCLUDE_ENV).is_none() || exclude_from_config
        {
            let cfg_excludes =
                shm_cache::toml_string_array(&config, "project", "exclude").unwrap_or_default();
            let merged = splitter::configured_exclude_patterns(&cfg_excludes);
            std::env::set_var(splitter::EXCLUDE_ENV, merged.join(","));
            std::env::set_var(splitter::EXCLUDE_FROM_CONFIG_ENV, "1");
        }
        let timeout_secs = match &cli.command {
            Commands::Check { timeout, .. } if *timeout > 0 => Some(*timeout),
            _ => shm_cache::toml_value(&config, "zygote", "timeout_secs")
                .and_then(|v| v.parse::<u64>().ok()),
        };
        if let Some(secs) = timeout_secs {
            if matches!(&cli.command, Commands::Check { timeout, .. } if *timeout > 0)
                || std::env::var_os("TURBO_LEAN_TIMEOUT_MS").is_none()
            {
                std::env::set_var(
                    "TURBO_LEAN_TIMEOUT_MS",
                    secs.saturating_mul(1000).to_string(),
                );
            }
        }
        if std::env::var_os("TURBO_LEAN_DAEMON_IDLE_SECS").is_none() {
            if let Some(secs) = shm_cache::toml_value(&config, "zygote", "idle_ttl_secs") {
                let secs: u64 = secs.parse()?;
                std::env::set_var("TURBO_LEAN_DAEMON_IDLE_SECS", secs.to_string());
            }
        }
        if std::env::var_os("TURBO_LEAN_MODULE_TIMEOUT_SECS").is_none() {
            if let Some(secs) = shm_cache::toml_value(&config, "build", "module_timeout_secs") {
                let secs: u64 = secs.parse()?;
                if secs > 0 {
                    std::env::set_var("TURBO_LEAN_MODULE_TIMEOUT_SECS", secs.to_string());
                }
            }
        }
    }
    // Zero-config `csimp` import policy (`#411`/`#412`, roadmap P9), CLI side: for interactive
    // `check`/`build` runs, `@[csimp]` theorems declared by dependency packages are auto-allowed
    // so imported batteries-style replacements get a verdict without a manual `[csimp] allow`
    // flag. The effective allowlist is exported here (single-threaded startup, so the env write
    // is race-free) before any worker spawns; project-owned entries stay gated by the
    // freshness-preflight fail-closed check. `pr-verify`/`ci-verify` keep their pinned-revision
    // policy machinery and do not opt in.
    if matches!(&cli.command, Commands::Check { .. } | Commands::Build { .. }) {
        if let Some(ref dir) = dir {
            lake_build::preflight_zero_config_csimp_import_policy(
                std::path::Path::new(dir),
                lake_build::CsimpPreflightScope::AllDependencyPackages,
                true,
            )?;
        }
    }
    if matches!(
        &cli.command,
        Commands::Check { .. } | Commands::CiVerify { .. } | Commands::PrVerify { .. }
    ) {
        let selected_kernel = kernel::resolve_kernel_selection(
            cli_kernel_override,
            caller_kernel_env.as_deref(),
            config_kernel_setting.as_deref(),
        )?;
        std::env::set_var(kernel::KERNEL_ENGINE_ENV, selected_kernel.as_str());
        if cli_kernel_override.is_none()
            && caller_kernel_env.is_none()
            && config_kernel_setting.is_some()
        {
            std::env::set_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV, "1");
        } else {
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
    } else if cli_kernel_override.is_none() && caller_kernel_env.is_none() {
        if let Some(ref cfg_kernel) = config_kernel_setting {
            let selected_kernel = kernel::KernelEngineSelection::parse_selection(cfg_kernel)?;
            std::env::set_var(kernel::KERNEL_ENGINE_ENV, selected_kernel.as_str());
            std::env::set_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV, "1");
        } else if kernel_from_config {
            std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
    }

    module_builder::ensure_caller_lean_path_utf8()?;
    // Fast stateless paths that do not need to open SQLite (`state.db`):
    if let Commands::Impact {
        file,
        project_dir,
        rev,
        changed_from,
        decl_cone,
    } = cli.command
    {
        if rev.is_some() && changed_from.is_some() {
            anyhow::bail!("Cannot combine `--rev` with `--changed-from`");
        }
        if file.is_some() != changed_from.is_some() {
            // #791: put the persisted dependency-closure memo back; prefetch the closure when cold.
            let near = file.as_deref().unwrap_or(Path::new(".")).canonicalize();
            let root = project_dir
                .clone()
                .unwrap_or_else(|| lake_build::find_project_root(&near.unwrap_or_default()));
            module_builder::warm_import_closure_when_cold(&root);
        }
        return match (file, changed_from) {
            (Some(_), Some(_)) => {
                anyhow::bail!("Cannot combine positional `<file>` with `--changed-from`")
            }
            (None, None) => {
                anyhow::bail!("Either `<file>` or `--changed-from <git-rev>` must be provided")
            }
            (None, Some(base_rev)) => lake_build::run_impact_changed_from_command_with_options(
                cli.json,
                base_rev,
                project_dir,
                decl_cone,
            ),
            (Some(path), None) => lake_build::run_impact_command_with_options(
                cli.json,
                path,
                project_dir,
                rev,
                decl_cone,
            ),
        };
    }
    if let Commands::Mcp { ref project_dir } = cli.command {
        return mcp::run_mcp_stdio_server(project_dir.as_deref(), cli.cache_dir.as_deref());
    }
    if let Commands::Analytics { reset } = cli.command {
        return mcp::run_analytics_command(reset, cli.json);
    }
    if let Commands::AuditSpec {
        ref files,
        ref decl,
        ref policy,
        ref config,
        ref forbid_namespaces,
        ref forbid_decl_kinds,
        require_nonempty,
        kernel,
        proved_runs,
        ref trusted_manifest,
        ref project_dir,
    } = cli.command
    {
        let files: Vec<PathBuf> = files
            .iter()
            .map(|f| under_project_dir(project_dir.as_deref(), f))
            .collect();
        return fast_check::run_audit_spec_command_with_proved_runs(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            forbid_namespaces,
            forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest.as_deref(),
        );
    }
    if let Commands::SpecCard {
        ref files,
        ref decl,
        ref policy,
        ref config,
        public_only,
    } = cli.command
    {
        return fast_check::run_spec_card_command(
            files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            public_only,
        );
    }
    if let Commands::RemotePrebuild {
        url,
        project_dir,
        repo_url,
        commit_sha,
        targets,
        artifact_format,
        output,
        token,
        timeout_secs,
        poll_interval_ms,
        allow_dirty,
    } = cli.command
    {
        return remote_prebuild::run_remote_prebuild_command(
            cli.json,
            &url,
            &project_dir,
            repo_url,
            commit_sha,
            targets,
            artifact_format,
            output,
            token,
            timeout_secs,
            poll_interval_ms,
            allow_dirty,
        );
    }
    if let Commands::Serve {
        ref listen,
        gpu_enable,
        ref api_token,
        allow_unauthenticated_local,
    } = cli.command
    {
        return pack::run_server_with_auth(
            cli.cache_dir.as_deref(),
            listen,
            gpu_enable,
            api_token.as_deref(),
            allow_unauthenticated_local,
        );
    }
    if let Commands::VerifyReceipt {
        receipt,
        receipt_flag,
        expected_interface_hash,
        expected_action_key,
        baseline_receipt,
        verify_pubkey,
        require_signature,
    } = cli.command
    {
        return pr_verify::run_verify_receipt_command(
            cli.json,
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        );
    }
    let resolved_cache_root = cli
        .cache_dir
        .clone()
        .unwrap_or_else(shm_cache::cache_root);
    if let Commands::HydrateTraces { project_dir } = cli.command {
        return lake_build::run_hydrate_traces_command_with_cache_root(
            cli.json,
            project_dir,
            Some(&resolved_cache_root),
        );
    }
    let db_warm_on_open = db::open_store_regular_nofollow(
        &resolved_cache_root,
        &resolved_cache_root.join("state.db"),
    )
    .is_ok_and(|(_, m)| m.len() >= 4096);

    if let Commands::AgentStep {
        ref file,
        ref decl,
        ref project_dir,
        low_memory,
    } = cli.command
    {
        if let Some(out_json) = fast_check::try_stateless_agent_step_cex(
            file,
            decl.as_deref(),
            project_dir.as_deref(),
            low_memory,
            false,
        )? {
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                let decl_name = out_json
                    .get("decl")
                    .and_then(|v| v.as_str())
                    .unwrap_or("decl");
                let elapsed_ms = out_json
                    .get("elapsed_ms")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.0);
                let violations = out_json
                    .get("violations")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(1);
                let hyp = out_json
                    .get("suggested_hypothesis")
                    .and_then(|v| v.as_str())
                    .unwrap_or("none");
                println!(
                    "[turbo-lean] AGENT-STEP STAGE 1 COUNTEREXAMPLE REJECTED `{}` ({} violations in {:.3} ms) -> suggested hypothesis: `{}`",
                    decl_name, violations, elapsed_ms, hyp
                );
            }
            return Ok(());
        }
    }

    if let Commands::Eval {
        ref file,
        ref project_dir,
        ref lean_path,
        timeout_ms: 0,
        verify_determinism: false,
    } = cli.command
    {
        let anchored_cli_lp = match lean_path.as_deref() {
            Some(lp) => Some(module_builder::anchor_lean_path_str(lp, Some(&std::env::current_dir()?))?),
            None => None,
        };
        if std::env::var("TURBO_LEAN_VERIFY_DETERMINISM").as_deref() != Ok("1") {
            if let Some((_, reply)) = zygote::try_stateless_eval_shm_cache(
                &resolved_cache_root,
                file,
                project_dir.as_deref(),
                anchored_cli_lp.as_deref(),
            ) {
                if cli.json {
                    println!("{}", serde_json::to_string_pretty(&reply)?);
                    if !reply.ok {
                        exit_with_receipt(1, None);
                    }
                    return Ok(());
                }
                if !reply.crashed && reply.import_ok {
                    let mut rendered_stdout = String::new();
                    if !reply.stdout.is_empty() {
                        rendered_stdout.push_str(&reply.stdout);
                        if !reply.stdout.ends_with('\n') {
                            rendered_stdout.push('\n');
                        }
                    }
                    for msg in &reply.messages {
                        rendered_stdout.push_str(msg);
                        if !msg.ends_with('\n') {
                            rendered_stdout.push('\n');
                        }
                    }
                    if !reply.ok && reply.messages.is_empty() {
                        for err in &reply.errors {
                            rendered_stdout.push_str(err);
                            if !err.ends_with('\n') {
                                rendered_stdout.push('\n');
                            }
                        }
                    }
                    print!("{}", rendered_stdout);
                    if !reply.ok {
                        exit_with_receipt(1, None);
                    }
                    return Ok(());
                }
            }
        }
    }

    if let Commands::Check {
        ref file,
        ref decl,
        ref project_dir,
        jobs,
        remote_http: Some(ref remote_url),
        emit_olean: false,
        allow_sorry: false,
        ref mode,
        untrusted: false,
        ..
    } = cli.command
    {
        if mode == "trusted"
            && !db_warm_on_open
            && check::try_stateless_remote_check(
                &resolved_cache_root,
                cli.json,
                file,
                decl.as_deref(),
                project_dir,
                jobs,
                remote_url,
            )?
        {
            return Ok(());
        }
    }

    // Overlap remote HTTP export/manifest fetch with SQLite schema initialization on cold sync
    let mut prefetched_export: Option<std::thread::JoinHandle<Result<pack::PrefetchedExportItem>>> =
        None;
    let mut prefetched_manifest: Option<std::thread::JoinHandle<Option<pack::DeltaManifest>>> =
        None;
    let mut prefetched_import: Option<
        std::thread::JoinHandle<Option<pack::PrefetchedPackPrestage>>,
    > = None;
    if let Commands::Import {
        ref input,
        ref trust_domain,
        ref trusted_pubkey,
        allow_unattested_trusted,
        ref expected_sha256,
    } = cli.command
    {
        let has_expected_sha = expected_sha256
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .is_some()
            || std::env::var("TURBO_LEAN_PACK_EXPECTED_SHA256")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .is_some();
        if !has_expected_sha {
            if db_warm_on_open {
                if let Some(counts) = pack::try_stateless_warm_import_with_domain(
                    &resolved_cache_root,
                    input,
                    trust_domain.as_deref(),
                    trusted_pubkey.as_deref(),
                    allow_unattested_trusted,
                ) {
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "imported_actions": counts.0,
                                "imported_blobs": counts.1,
                                "archive": input.display().to_string()
                            }))?
                        );
                    } else {
                        println!(
                            "[turbo-lean] Imported & BLAKE3-verified {} actions and {} blobs from {}",
                            counts.0,
                            counts.1,
                            input.display()
                        );
                    }
                    return Ok(());
                }
            } else if let Some(counts) = pack::try_stateless_cold_import_with_domain(
                &resolved_cache_root,
                input,
                trust_domain.as_deref(),
                trusted_pubkey.as_deref(),
                allow_unattested_trusted,
            ) {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "imported_actions": counts.0,
                            "imported_blobs": counts.1,
                            "archive": input.display().to_string()
                        }))?
                    );
                } else {
                    println!(
                        "[turbo-lean] Imported & BLAKE3-verified {} actions and {} blobs from {}",
                        counts.0,
                        counts.1,
                        input.display()
                    );
                }
                return Ok(());
            }
            let inp = input.clone();
            let root_for_prestage = resolved_cache_root.clone();
            prefetched_import = Some(std::thread::spawn(move || {
                pack::try_read_and_prestage_pack(&root_for_prestage, &inp)
            }));
        }
    }
    if let Commands::Sync {
        ref remote,
        push,
        bidirectional: false,
        ref trust_domain,
        ref trusted_pubkey,
        allow_unattested_trusted,
        ref expected_sha256,
    } = cli.command
    {
        let has_expected_sha = expected_sha256
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .is_some();
        let has_strict_pull_policy = has_expected_sha
            || trust_domain.is_some()
            || trusted_pubkey.is_some()
            || std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .is_some();
        if remote.starts_with("http://") || remote.starts_with("https://") {
            let base = remote.trim_end_matches('/').to_string();
            if !push
                && !has_strict_pull_policy
                && db_warm_on_open
                && pack::try_stateless_noop_pull_sync(&resolved_cache_root, &base)
            {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "synced",
                            "mode": "bidirectional",
                            "remote": remote,
                            "pulled_actions": 0,
                            "pulled_blobs": 0,
                            "pulled_pack_bytes": 0,
                            "pushed_actions": 0,
                            "pushed_blobs": 0,
                            "pushed_raw_bytes": 0,
                            "pushed_pack_bytes": 0,
                            "delta_push_noop": true,
                            "elapsed_ms": 0
                        }))?
                    );
                } else {
                    println!(
                        "[turbo-lean] Synced with {} in 0 ms: pulled 0 actions (0 blobs), pushed 0 actions (0 blobs)",
                        remote
                    );
                }
                return Ok(());
            }
            if !push && !db_warm_on_open && !has_expected_sha {
                if let Some((pulled, pulled_bytes)) = pack::try_stateless_cold_pull_sync_with_domain(
                    &resolved_cache_root,
                    &base,
                    trust_domain.as_deref(),
                    trusted_pubkey.as_deref(),
                    allow_unattested_trusted,
                ) {
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "status": "synced",
                                "mode": "bidirectional",
                                "remote": remote,
                                "pulled_actions": pulled.0,
                                "pulled_blobs": pulled.1,
                                "pulled_pack_bytes": pulled_bytes,
                                "pushed_actions": 0,
                                "pushed_blobs": 0,
                                "pushed_raw_bytes": 0,
                                "pushed_pack_bytes": 0,
                                "delta_push_noop": true,
                                "elapsed_ms": 0
                            }))?
                        );
                    } else {
                        println!(
                            "[turbo-lean] Synced with {} in 0 ms: pulled {} actions ({} blobs), pushed 0 actions (0 blobs)",
                            remote, pulled.0, pulled.1
                        );
                    }
                    return Ok(());
                }
            }
            if push {
                if db_warm_on_open {
                    if let Some(((p_acts, p_blobs, p_raw, p_pack, p_noop), rem_dm)) =
                        pack::try_stateless_push_sync(&resolved_cache_root, &base)
                    {
                        if rem_dm.is_none() {
                            if cli.json {
                                println!(
                                    "{}",
                                    serde_json::to_string_pretty(&serde_json::json!({
                                        "status": "synced",
                                        "mode": "push_only",
                                        "remote": remote,
                                        "pulled_actions": 0,
                                        "pulled_blobs": 0,
                                        "pulled_pack_bytes": 0,
                                        "pushed_actions": p_acts,
                                        "pushed_blobs": p_blobs,
                                        "pushed_raw_bytes": p_raw,
                                        "pushed_pack_bytes": p_pack,
                                        "delta_push_noop": p_noop,
                                        "elapsed_ms": 0
                                    }))?
                                );
                            } else {
                                println!(
                                    "[turbo-lean] Delta-pushed to {} in 0 ms: {} actions ({} blobs, {} bytes)",
                                    remote, p_acts, p_blobs, p_pack
                                );
                            }
                            return Ok(());
                        }
                        prefetched_manifest = Some(std::thread::spawn(move || rem_dm));
                    } else {
                        prefetched_manifest = Some(std::thread::spawn(move || {
                            let url = format!("{}/manifest", base);
                            pack::http_request("GET", &url, "application/json", &[])
                                .ok()
                                .and_then(|bytes| serde_json::from_slice(&bytes).ok())
                        }));
                    }
                } else {
                    prefetched_manifest = Some(std::thread::spawn(move || {
                        let url = format!("{}/manifest", base);
                        pack::http_request("GET", &url, "application/json", &[])
                            .ok()
                            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
                    }));
                }
            } else if !db_warm_on_open {
                let is_loopback = pack::is_loopback_http_url(&base);
                let url = if is_loopback {
                    format!("{}/export-local", base)
                } else {
                    format!("{}/export", base)
                };
                let root_for_prestage = resolved_cache_root.clone();
                prefetched_export = Some(std::thread::spawn(move || {
                    let bytes = pack::http_request("GET", &url, "application/octet-stream", &[])?;
                    let prestaged = pack::try_parse_v3_header(&bytes).and_then(|manifest| {
                        let pub_guard =
                            crate::db::acquire_cas_publication_guard(&root_for_prestage).ok()?;
                        pack::prestage_blobs_from_shared_cas(&root_for_prestage, &manifest)
                            .map(|(staged, n)| (manifest, staged, n, pub_guard))
                    });
                    Ok((bytes, prestaged))
                }));
            }
        }
    }

    let mut store = zygote::open_store_with_retry(cli.cache_dir.as_deref())?;
    // Dependency cones installed in this store are consulted unless explicitly disabled.
    if shm_cache::parse_relaxed_bool(&std::env::var("TURBO_LEAN_NO_DEP_CONES").unwrap_or_default())
        != Some(true)
    {
        module_builder::set_dep_cone_store_root(Some(&store.root));
    }

    // Open the Lake-input memo window for this command (see `reset_lake_inputs_tag_memo`). A CLI
    // process runs one command, so this is belt-and-braces here; `serve` and the MCP server call it
    // per request, which is what actually bounds it.
    module_builder::reset_lake_inputs_tag_memo();

    if matches!(
        &cli.command,
        Commands::Build { .. }
            | Commands::Check { .. }
            | Commands::CiVerify { base: Some(_), .. }
            | Commands::PrVerify { .. }
    ) {
        if let Some(ref ap_dir) = dir {
            let ap_untrusted = matches!(&cli.command, Commands::Build { trust_domain, .. } if trust_domain.starts_with("untrusted"))
                || matches!(&cli.command, Commands::CiVerify { mode, .. } | Commands::PrVerify { mode, .. } if mode == "untrusted");
            cache_sync::maybe_auto_pull_on_cold_build(&mut store, ap_dir, rev, false, ap_untrusted);
        }
    }

    match cli.command {
        Commands::Cache { command } => cache_sync::run_cache_command(&mut store, cli.json, command),
        Commands::Authority { command } => {
            authority_pack::run_authority_command(&mut store, cli.json, &command)
        }

        Commands::Build {
            targets,
            project_dir,
            trust_domain,
            pin_level,
            seed_shards,
            audit,
            diagnostics_out,
            remote,
            ..
        } => {
            if let Some(rem_url) = remote.as_ref().filter(|s| !s.trim().is_empty()) {
                std::env::set_var(rbe::RBE_URL_ENV, rem_url.trim());
            }
            lake_build::run_build_command_with_diagnostics_and_audit(
                &mut store,
                cli.json,
                targets,
                project_dir,
                trust_domain,
                pin_level,
                seed_shards,
                diagnostics_out.as_deref(),
                audit,
            )
        }

        Commands::HydrateTraces { project_dir } => {
            lake_build::run_hydrate_traces_command(cli.json, project_dir)
        }

        Commands::Check {
            file,
            decl,
            project_dir,
            jobs,
            parallel_shards,
            remote_http,
            timeout,
            kernel,
            emit_olean,
            allow_sorry,
            mode,
            untrusted,
            disallow_statement_changes,
            ..
        } => {
            let env_trust_untrusted = std::env::var("TURBO_LEAN_TRUST_DOMAIN")
                .ok()
                .map(|v| {
                    let t = v.trim();
                    t.eq_ignore_ascii_case("untrusted") || t.starts_with("untrusted:")
                })
                .unwrap_or(false);
            let is_untrusted = untrusted
                || env_trust_untrusted
                || mode.eq_ignore_ascii_case("untrusted")
                || mode.starts_with("untrusted:");
            if !untrusted && !mode.eq_ignore_ascii_case("trusted") && !is_untrusted {
                anyhow::bail!(
                    "Invalid `--mode {}` for `turbo-lean check`: expected `trusted` or `untrusted`",
                    mode
                );
            }
            if allow_sorry && is_untrusted {
                anyhow::bail!(
                    "`--allow-sorry` is strictly restricted to trusted interactive `turbo-lean check` and cannot be combined with `--untrusted` or `--mode untrusted`"
                );
            }
            if emit_olean && allow_sorry {
                anyhow::bail!("`--emit-olean` cannot be combined with `--allow-sorry`");
            }
            if is_untrusted {
                anyhow::bail!(
                    "`turbo-lean check` is an interactive trusted command; for untrusted verification use `turbo-lean pr-verify --mode untrusted` or `turbo-lean ci-verify --mode untrusted`"
                );
            }
            if let Some(ref k) = kernel {
                let sel = kernel::KernelEngineSelection::parse_selection(k)?;
                std::env::set_var(kernel::KERNEL_ENGINE_ENV, sel.as_str());
                std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
            }
            if disallow_statement_changes {
                std::env::set_var(lake_build::DISALLOW_STATEMENT_CHANGES_ENV, "1");
            }
            // Build the proof worker (and the `--allow-macro-cmd` plugins) before `--timeout`
            // or any request budget starts: the check's clock runs from process start, so it
            // restarts after this process built or waited for the worker. The worker is the one
            // of the project the check runs in, which `.` may only contain (`check proj/A.lean`).
            let _budget_restart = if remote_http.is_none() {
                // Refuse a bad Lake config or an unknown `--decl` before the worker build (#815).
                check::check_static_preflight(&file, &project_dir, decl.as_deref())?;
                let worker_project = check::check_project_dir(&file, &project_dir);
                let built = zygote::ensure_worker_for_project(&worker_project, Some(&store.root))?;
                if splitter::allow_macro_cmd_enabled() {
                    zygote::ensure_poison_plugins_for_project(&worker_project, &store.root)?;
                }
                built.map(|_| phase_timing::activate_phase_timer(&phase_timing::PhaseTimer::new()))
            } else {
                None
            };
            if timeout > 0 {
                let file_disp = file.display().to_string();
                let decl_disp = decl.clone();
                std::thread::spawn(move || {
                    std::thread::sleep(
                        std::time::Duration::from_secs(timeout)
                            .saturating_add(std::time::Duration::from_millis(500)),
                    );
                    match decl_disp {
                        Some(d) => eprintln!(
                            "[turbo-lean] ERROR: check timed out after {}s for `{}` in {}",
                            timeout, d, file_disp
                        ),
                        None => eprintln!(
                            "[turbo-lean] ERROR: check timed out after {}s for {}",
                            timeout, file_disp
                        ),
                    }
                    exit_with_receipt(124, None);
                });
            }
            let done_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
            if !cli.json && std::env::var("TURBO_LEAN_NO_PROGRESS").is_err() {
                let done_watch = done_flag.clone();
                let file_disp = file.display().to_string();
                let decl_disp = decl.clone();
                std::thread::spawn(move || {
                    let t_start = std::time::Instant::now();
                    loop {
                        std::thread::sleep(std::time::Duration::from_secs(5));
                        if done_watch.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let elapsed_s = t_start.elapsed().as_secs();
                        let what = match decl_disp {
                            Some(ref d) => format!("`{d}` in {file_disp}"),
                            None => file_disp.clone(),
                        };
                        match phase_timing::check_activity() {
                            "" => eprintln!("[turbo-lean] still checking {what} ({elapsed_s}s elapsed)..."),
                            phase => eprintln!("[turbo-lean] {phase} for {what} ({elapsed_s}s elapsed)..."),
                        }
                    }
                });
            }
            phase_timing::record_active_span_since("setup", run_setup_started);
            let res = check::run_check_command_with_options(
                &mut store,
                db_warm_on_open,
                cli.json,
                file,
                decl,
                project_dir,
                jobs,
                parallel_shards,
                remote_http,
                emit_olean,
                allow_sorry,
            );
            done_flag.store(true, std::sync::atomic::Ordering::Relaxed);
            res
        }

        Commands::Impact { .. } => unreachable!("handled before opening SQLite store"),

        Commands::FastCheck {
            file,
            decl,
            backend,
            project_dir,
        } => {
            let file = under_project_dir(project_dir.as_deref(), &file);
            if !matches!(backend.trim().to_ascii_lowercase().as_str(), "cpu" | "auto") {
                anyhow::bail!(
                    "Unsupported fast-check backend `{backend}` (only local multi-core `cpu` / `auto` is supported)"
                );
            }
            fast_check::run_fast_check_command(&mut store, cli.json, file, decl)
        }

        Commands::Status => {
            let st = store.storage_status()?;
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&st)?);
            } else {
                println!("=== turbo-lean Machine-Wide CAS & Coordinator Status ===");
                println!("Cache Root              : {}", st.cache_root);
                println!("Completed Actions       : {}", st.total_actions);
                println!("Stored Immutable Blobs  : {}", st.total_blobs);
                println!("Total Shard Cache Hits  : {}", st.total_shard_hits);
                println!("Saved Compute Time      : {} ms", st.saved_compute_ms);
                println!("Active Worktrees        : {}", st.active_worktrees);
                println!("In-Flight Singleflights : {}", st.active_inflight_leases);
                println!("Coalesced Agent Saves   : {}", st.total_coalesced_waits);
                println!(
                    "Cached FastCheck Bins   : {} ({:.2} MiB)",
                    st.fastcheck_cached_bins,
                    st.fastcheck_cached_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "Total Logical Bytes     : {:.2} MiB",
                    st.total_logical_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Reclaimable (nlink=1): {:.2} MiB",
                    st.reclaimable_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Retained by Worktrees: {:.2} MiB",
                    st.worktree_retained_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Pinned (main/stdlib) : {:.2} MiB",
                    st.pinned_bytes as f64 / (1024.0 * 1024.0)
                );
            }
            Ok(())
        }

        Commands::Gc {
            max_reclaimable_bytes,
            prune_worktrees_older_than_secs,
            keep_pinned,
            project_dir: _,
        } => {
            let report = store.run_gc(
                max_reclaimable_bytes,
                prune_worktrees_older_than_secs,
                keep_pinned,
            )?;
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
                println!(
                    "[turbo-lean] GC complete: pruned {} worktrees, evicted {} actions ({} blobs), cleaned {} staging files, pruned {} fastcheck bins, reaped {} zygotes, freed {} bytes ({} bytes remaining reclaimable)",
                    report.pruned_worktrees,
                    report.evicted_actions,
                    report.unlinked_blobs,
                    report.cleaned_staging_files,
                    report.pruned_fastcheck_bins,
                    report.reaped_zygote_workers,
                    report.freed_reclaimable_bytes,
                    report.remaining_reclaimable_bytes
                );
            }
            Ok(())
        }

        Commands::Export {
            output,
            portable_only,
            signing_key,
            cone,
            project_dir,
            delta_from,
            allow_empty,
        } => pack::run_export_command_with_delta(
            &store,
            cli.json,
            output,
            portable_only,
            signing_key,
            cone,
            project_dir,
            delta_from,
            allow_empty,
        ),

        Commands::Import {
            input,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
        } => pack::run_import_command(
            &mut store,
            cli.json,
            input,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
            prefetched_import,
        ),

        Commands::Sync {
            remote,
            push,
            bidirectional,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
        } => pack::run_sync_command(
            &mut store,
            cli.json,
            remote,
            push,
            bidirectional,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
            prefetched_export,
            prefetched_manifest,
        ),

        Commands::Serve {
            listen,
            gpu_enable,
            api_token,
            allow_unauthenticated_local,
        } => pack::run_server_with_auth(
            cli.cache_dir.as_deref(),
            &listen,
            gpu_enable,
            api_token.as_deref(),
            allow_unauthenticated_local,
        ),

        Commands::CiVerify {
            mode,
            project_dir,
            receipt,
            signing_key,
            seed_shards,
            scope,
            ..
        } => {
            if mode != "untrusted" {
                // #791: put the persisted dependency-closure memo back; prefetch it when cold.
                module_builder::warm_import_closure_when_cold(&project_dir);
            }
            pr_verify::run_ci_verify_command(
                &mut store,
                cli.json,
                mode,
                project_dir,
                receipt,
                signing_key,
                seed_shards,
                scope,
            )
        }

        Commands::SeedShards {
            project_dir,
            trust_domain,
            require_olean,
            ..
        } => pr_verify::run_seed_shards_command(
            &mut store,
            cli.json,
            project_dir,
            trust_domain,
            require_olean,
        ),

        Commands::SeedOleans {
            project_dir,
            targets,
            jobs,
            ..
        } => module_builder::run_seed_oleans_command(
            &mut store,
            cli.json,
            project_dir,
            targets,
            jobs,
        ),

        Commands::VerifyReceipt {
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        } => pr_verify::run_verify_receipt_command(
            cli.json,
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        ),

        Commands::PrVerify {
            project_dir,
            base,
            mode,
            disallow_statement_changes,
            receipt,
            signing_key,
            remote_http,
            scope,
            cone_stats,
            max_cone_jobs,
            nanoda_bin,
            ..
        } => pr_verify::run_pr_verify_command(
            &mut store,
            cli.json,
            project_dir,
            base,
            mode,
            disallow_statement_changes,
            receipt,
            signing_key,
            remote_http,
            scope,
            cone_stats,
            max_cone_jobs,
            nanoda_bin,
        ),

        Commands::AgentStep {
            file,
            decl,
            project_dir,
            low_memory,
        } => fast_check::run_agent_step_command(
            &mut store,
            &file,
            decl.as_deref(),
            project_dir.as_deref(),
            low_memory,
            cli.json,
        ),

        Commands::AuditSpec {
            files,
            decl,
            policy,
            config,
            forbid_namespaces,
            forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest,
            ..
        } => fast_check::run_audit_spec_command_with_proved_runs(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            &forbid_namespaces,
            &forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest.as_deref(),
        ),

        Commands::SpecCard {
            files,
            decl,
            policy,
            config,
            public_only,
        } => fast_check::run_spec_card_command(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            public_only,
        ),

        Commands::Eval {
            file,
            project_dir,
            lean_path,
            timeout_ms,
            verify_determinism,
        } => {
            let source = fs::read_to_string(&file)?;
            let proj_dir = project_dir
                .map(|p| lake_build::find_project_root(&p))
                .unwrap_or_else(|| lake_build::find_project_root(&file));
            // The PRECISE declared-inputs signal: the parse-level inputs tag, read by
            // the same pass the per-file keys trust. It reads the RESOLVED workspace,
            // not the root alone: Some when the root or any dependency the resolve
            // adopts declares `input_file`/`input_dir`, and also when any of them
            // declares a custom `target` or an `extern_lib`, or a dependency's
            // recipes were deferred (`workspace_lake_inputs_digest`). The SCAN
            // (`may_declare_inputs` below) over-approximates by design — it matches
            // comments and strings, reads candidate configs the resolve may not
            // adopt, and reads an unreadable candidate as true — which is the safe
            // direction for the FALLBACK gate (a false positive only refuses a
            // scratch eval) but far too blunt to hard-refuse an EXPLICIT flag on.
            let declared_inputs_tag = if lake_build::has_lake_config(&proj_dir) {
                module_builder::try_project_lake_inputs_tag(&proj_dir)?
            } else {
                None
            };
            let declares_inputs = declared_inputs_tag.is_some();
            let toolchain = lake_build::detect_toolchain(&proj_dir);
            if !server::is_toolchain_installed(&toolchain) {
                eprintln!("error: toolchain '{}' is not installed", toolchain);
                exit_with_receipt(1, None);
            }
            let may_declare_inputs = module_builder::workspace_may_declare_lake_inputs(&proj_dir);

            let caller_cwd = std::env::current_dir()?;
            let caller_cwd_utf8 = module_builder::path_to_utf8_lean_path_entry(&caller_cwd)?;
            let (mut env_vars, lean_bin, req_lp) = if let Some(raw_lp) = lean_path {
                // A project that DECLARES Lake file inputs is refused HERE, before the
                // gate below can even be reached: declared inputs are wired by the
                // resolved Lake environment (input_file/input_dir contents feed module
                // builds), so no caller-supplied search path can stand in for it. Without
                // this check, --lean-path would be exactly the bypass the gate's own
                // rationale says it prevents — and the gate's error text would be
                // teaching it (it offers the flag only for non-declaring projects).
                // The refusal keys on the PRECISE parse-level signal, never the text
                // scan: hard-refusing an explicit flag on a scan that matches comments
                // and reads an unreadable DEP config as true would strand exactly the
                // broken workspaces the flag exists to escape. The SPLIT is deliberate:
                // the fallback gate below keeps the scan, so the two differ only on a
                // scan false positive, which gates there, is offered this flag by the
                // hint (keyed on this same tag), and evaluates here.
                if declares_inputs {
                    anyhow::bail!(
                        "--lean-path cannot evaluate `{}`, which declares Lake file inputs: declared inputs are wired by the resolved Lake environment, not by a search path, and nothing ties the oleans an explicit path names to the inputs' current contents",
                        proj_dir.display()
                    );
                }
                let lp = module_builder::anchor_lean_path_str(&raw_lp, Some(&caller_cwd))?;
                let (mut ev, lb) = pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?;
                ev.insert("LEAN_PATH".to_string(), lp.clone());
                (ev, lb, lp)
            } else if !may_declare_inputs
                && !proj_dir.join(".lake/packages").is_dir()
                && proj_dir.join(".lake/build/lib/lean").exists()
                && zygote::has_active_local_zygote_daemon(&store)
            {
                let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
                let lp = lake_build::try_resolve_remote_lean_path(&canon_proj, None)?;
                let mut ev = std::collections::HashMap::new();
                ev.insert("LEAN_PATH".to_string(), lp.clone());
                (
                    ev,
                    pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?.1,
                    lp,
                )
            } else if lake_build::has_lake_config(&proj_dir) {
                // Fail closed when the project's Lake env does not resolve — a CORRECTNESS
                // rule: falling back to the caller's LEAN_PATH alone drops the project's
                // own lib dirs, so imports resolve against whatever stale or unrelated
                // oleans happen to sit on the caller's path (or fail as unknown modules),
                // silently evaluating something other than the project. The gate's COST
                // COMPLEMENT: a file whose imports the TOOLCHAIN alone serves (none, or
                // only Init/Std/Lean/Lake) evaluates exactly what the user asked for
                // whatever the project's lib dirs hold, so such a scratch eval keeps the
                // caller-path arm, with the unresolved env said out loud. A file outside
                // any Lake config keeps the caller-path arm below unconditionally: there
                // the caller's path IS the declared search space, not a fallback.
                match lake_build::resolve_lake_env(&store, &proj_dir) {
                    Ok((ev, _)) => {
                        let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                        let (_, lb) =
                            pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?;
                        (ev, lb, lp)
                    }
                    Err(e) => {
                        let hdr = module_builder::parse_header_info(&source);
                        // Toolchain-only is decided by RESOLUTION, never by name prefix:
                        // each import must BE a builtin of the RESOLVED toolchain
                        // (githash-bound), so a project's own `Lean.*`/`Std.*` module —
                        // the same prefix over different bytes, the stale-olean shape
                        // this gate exists for — still gates, and a toolchain that does
                        // not resolve proves nothing and gates too. `import_specs` is
                        // the authoritative header read (the hash path's source; it
                        // carries the implicit `Init` pair whenever `prelude` is
                        // absent, so an import-less file is checked too).
                        // BEING a builtin is not enough: this arm evaluates on the
                        // caller's LEAN_PATH verbatim (`resolve_server_lean_env_and_bin`
                        // serves it as given, and `apply_env` sets PATH/LEAN/LAKE/LEANC,
                        // never LEAN_PATH), and Lean resolves the whole import CLOSURE
                        // through that path — the toolchain's own oleans import across
                        // the `Init`/`Std`/`Lean`/`Lake` roots, so a caller dir that
                        // CLAIMS any of the four shadows modules no written import
                        // names (`import Lean` over a caller `Std/` tree loads the
                        // caller's Std). The claims check over the four roots therefore
                        // covers every builtin, written or transitive; a claiming dir
                        // that IS the toolchain lib itself is no shadow. An unreadable
                        // caller path proves nothing about shadows: gate. A workspace
                        // that DECLARES Lake file inputs gates whatever the imports
                        // say, as the remote arm above already does: declared inputs
                        // mean the workspace wires files into elaboration, and this
                        // arm would evaluate without them. This conjunct reads the
                        // SCAN, never the tag the --lean-path refusal keys on: here a
                        // false positive costs only a scratch eval.
                        let toolchain_only = !may_declare_inputs
                            && hdr.header_error.is_none()
                            && match module_builder::resolve_toolchain_compiler_with_trust(
                                &proj_dir, &toolchain, false,
                            ) {
                                Ok((_, githash, tc_lib_lean, _)) => {
                                    match module_builder::caller_lean_path_utf8() {
                                        Err(_) => false,
                                        Ok(lp) => {
                                            let caller_dirs: Vec<std::path::PathBuf> =
                                                module_builder::split_lean_path_entries(
                                                    std::ffi::OsStr::new(
                                                        lp.as_deref().unwrap_or(""),
                                                    ),
                                                )
                                                .collect();
                                            ["Init", "Std", "Lean", "Lake"].iter().all(
                                                |head| {
                                                    caller_dirs.iter().all(|d| {
                                                        !module_builder::dir_claims_module_prefix(
                                                            d, head,
                                                        ) || zygote::is_toolchain_dir_match(
                                                            d,
                                                            Some(tc_lib_lean.as_path()),
                                                        )
                                                    })
                                                },
                                            ) && hdr.import_specs.iter().all(|spec| {
                                                zygote::is_resolved_toolchain_builtin_with_githash(
                                                    &caller_dirs,
                                                    &spec.module,
                                                    Some(tc_lib_lean.as_path()),
                                                    Some(githash.as_str()),
                                                )
                                            })
                                        }
                                    }
                                }
                                Err(_) => false,
                            };
                        if !toolchain_only {
                            // The --lean-path hint rides only the refusals that flag can
                            // actually serve: a DECLARING project is refused by the
                            // --lean-path arm itself (declared inputs are wired by the
                            // resolved env, not a search path), so offering the flag here
                            // would spell out the gate's own bypass. Both the declaring
                            // claim and the hint's omission key on the PRECISE signal,
                            // so a scan false positive (a comment, a string, a config
                            // the resolve does not adopt) neither
                            // mislabels the project nor hides the escape that works.
                            return Err(e.context(format!(
                                "Failed to resolve Lake environment for `{}`{}: fail-closed eval gate{}",
                                proj_dir.display(),
                                if declares_inputs {
                                    " which declares Lake file inputs"
                                } else {
                                    ""
                                },
                                if declares_inputs {
                                    ""
                                } else {
                                    "; pass --lean-path to evaluate against an explicit search path"
                                }
                            )));
                        }
                        eprintln!(
                            "[turbo-lean] warning: the Lake environment for `{}` did not resolve ({:#}); evaluating `{}` on the caller's path, since its imports need only the toolchain",
                            proj_dir.display(),
                            e,
                            file.display()
                        );
                        let caller_lp =
                            module_builder::caller_lean_path_utf8()?.unwrap_or_default();
                        let (ev, lb) =
                            pack::resolve_server_lean_env_and_bin(&store, &toolchain, &caller_lp)?;
                        let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                        (ev, lb, lp)
                    }
                }
            } else {
                let caller_lp = module_builder::caller_lean_path_utf8()?.unwrap_or_default();
                let (ev, lb) =
                    pack::resolve_server_lean_env_and_bin(&store, &toolchain, &caller_lp)?;
                let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                (ev, lb, lp)
            };

            for (k, v) in std::env::vars() {
                if k != "LEAN_PATH" {
                    env_vars.entry(k).or_insert(v);
                }
            }
            if lake_build::has_lake_config(&proj_dir) {
                let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
                env_vars.insert(
                    "TURBO_LEAN_PROJECT_DIR".to_string(),
                    canon_proj.to_string_lossy().to_string(),
                );
            }
            env_vars.insert("TURBO_LEAN_CALLER_CWD".to_string(), caller_cwd_utf8);

            let needs_direct_lean = source.contains("IO.Process.exit")
                || source.lines().take(20).any(|l| {
                    let t = l.split("--").next().unwrap_or(l).trim();
                    t == "module"
                        || t.starts_with("module ")
                        || t.starts_with("public import ")
                        || t.starts_with("meta import ")
                });

            let file_lean_args =
                module_builder::try_resolve_lean_args_for_path(&proj_dir, Some(&file))?;
            let filtered_file_lean_args = module_builder::filter_allowed_lean_args(&file_lean_args);

            let file_audit = splitter::split_lean_source(&source, &[])
                .shards
                .into_iter()
                .map(|sh| sh.name)
                .collect();
            let run_direct_lean = || -> Result<()> {
                use std::io::Write;
                let out = zygote::run_audited_lean_shard(
                    &store,
                    &lean_bin,
                    &env_vars,
                    Some(&proj_dir),
                    &source,
                    &file_audit,
                    &file_lean_args,
                    zygote::eval_request_timeout_ms(timeout_ms),
                )?;
                std::io::stdout().write_all(&out.stdout)?;
                std::io::stderr().write_all(&out.stderr)?;
                std::io::stdout().flush()?;
                std::io::stderr().flush()?;
                #[cfg(unix)]
                {
                    use std::os::unix::process::ExitStatusExt;
                    if let Some(code) = out.status.code() {
                        exit_with_receipt(code, Some(&out.status));
                    } else if let Some(sig) = out.status.signal() {
                        exit_with_receipt(128 + sig, Some(&out.status));
                    }
                }
                exit_with_receipt(out.status.code().unwrap_or(1), Some(&out.status));
            };

            if needs_direct_lean && !cli.json {
                run_direct_lean()?;
            }

            let file_display = file.to_string_lossy().to_string();
            let reply = match zygote::try_local_zygote_eval_with_args(
                &store,
                &env_vars,
                &lean_bin,
                &toolchain,
                &req_lp,
                &source,
                Some(&file_display),
                timeout_ms,
                &filtered_file_lean_args,
            ) {
                Ok(Some(daemon_rep)) => daemon_rep,
                Ok(None) => zygote::eval_with_zygote_pool_opts_with_args(
                    &store,
                    &toolchain,
                    &req_lp,
                    &env_vars,
                    &lean_bin,
                    &source,
                    false,
                    true,
                    Some(&file_display),
                    zygote::eval_request_timeout_ms(timeout_ms),
                    &filtered_file_lean_args,
                )?,
                Err(e) => return Err(e),
            };

            if reply.timed_out {
                if source.contains("#rsgb_") || std::env::var("TURBO_LEAN_RSGB_MODE").is_ok() {
                    println!("RSGB_TIMEOUT");
                } else {
                    eprintln!("[turbo-lean] evaluation timed out after {} ms", timeout_ms);
                }
                exit_with_receipt(124, None);
            }

            if !reply.import_ok && !reply.crashed && !reply.timed_out && !cli.json {
                run_direct_lean()?;
            }

            let mut rendered_stdout = String::new();
            if !reply.stdout.is_empty() {
                rendered_stdout.push_str(&reply.stdout);
                if !reply.stdout.ends_with('\n') {
                    rendered_stdout.push('\n');
                }
            }
            for msg in &reply.messages {
                rendered_stdout.push_str(msg);
                if !msg.ends_with('\n') {
                    rendered_stdout.push('\n');
                }
            }
            if !reply.ok && reply.messages.is_empty() {
                for err in &reply.errors {
                    rendered_stdout.push_str(err);
                    if !err.ends_with('\n') {
                        rendered_stdout.push('\n');
                    }
                }
            }

            let check_det = verify_determinism
                || std::env::var("TURBO_LEAN_VERIFY_DETERMINISM").as_deref() == Ok("1");
            if check_det {
                let lean_out = zygote::run_audited_lean_shard(
                    &store,
                    &lean_bin,
                    &env_vars,
                    Some(&proj_dir),
                    &source,
                    &file_audit,
                    &file_lean_args,
                    zygote::eval_request_timeout_ms(timeout_ms),
                )?;
                let lean_ok = lean_out.status.success();
                if reply.ok != lean_ok
                    || rendered_stdout.as_bytes() != lean_out.stdout.as_slice()
                    || !lean_out.stderr.is_empty()
                {
                    eprintln!(
                        "[turbo-lean eval --verify-determinism] Byte mismatch against `lean {}`!\n  turbo ok={} stdout_len={}\n  lean  ok={} stdout_len={} stderr_len={}",
                        file.display(),
                        reply.ok,
                        rendered_stdout.len(),
                        lean_ok,
                        lean_out.stdout.len(),
                        lean_out.stderr.len()
                    );
                    exit_with_receipt(2, None);
                }
            }

            if cli.json {
                println!("{}", serde_json::to_string_pretty(&reply)?);
                if !reply.ok {
                    exit_with_receipt(1, None);
                }
                return Ok(());
            }

            print!("{}", rendered_stdout);
            if !reply.ok {
                exit_with_receipt(1, None);
            }
            Ok(())
        }

        Commands::WorktreeDedup { project_dir } => {
            lake_build::run_worktree_dedup_command(&store, &project_dir, cli.json)
        }

        Commands::Mcp { project_dir } => {
            mcp::run_mcp_stdio_server(project_dir.as_deref(), cli.cache_dir.as_deref())
        }

        Commands::Analytics { reset } => mcp::run_analytics_command(reset, cli.json),

        Commands::Telemetry {
            action,
            project_dir,
        } => mcp::run_telemetry_command(&action, project_dir.as_deref(), cli.json),

        Commands::Daemon { .. } | Commands::PrewarmWorker { .. } => unreachable!("handled before opening SQLite store"),
        Commands::RemotePrebuild { .. } => unreachable!("handled before opening SQLite store"),
        Commands::Setup { .. } | Commands::Doctor { .. } => {
            unreachable!("handled before opening SQLite store")
        }
    }
}

/// Directory whose `turbo-lean.toml` configures `export`: the `--cone` project (as resolved by
/// the cone export), none for a whole-store export.
fn export_config_dir(cone: Option<&str>, project_dir: Option<&std::path::Path>) -> Option<PathBuf> {
    cone.map(|_| project_dir.unwrap_or(std::path::Path::new(".")).to_path_buf())
}

#[cfg(test)]
mod export_cli_tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn export_cone_reads_project_config_and_allow_empty_parses() {
        let dir = std::env::temp_dir().join(format!("tl_export_cfg_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("turbo-lean.toml"),
            "[host_effects]\ntrust = [\"ProofWidgets.Component.Basic\"]\n",
        )
        .unwrap();
        let p = dir.to_str().unwrap();
        let parse = |args: &[&str]| match Cli::try_parse_from(args).unwrap().command {
            Commands::Export {
                cone,
                project_dir,
                allow_empty,
                ..
            } => (export_config_dir(cone.as_deref(), project_dir.as_deref()), allow_empty),
            _ => unreachable!(),
        };
        let cone = ["turbo-lean", "export", "-o", "x", "--cone", "Main", "-p", p];
        let (cfg, allow_empty) = parse(&cone);
        assert!(!allow_empty);
        let config = splitter::read_project_config(&cfg.unwrap(), None).unwrap().unwrap();
        assert_eq!(
            shm_cache::toml_string_array(&config, "host_effects", "trust").unwrap(),
            ["ProofWidgets.Component.Basic"]
        );
        let (cfg, _) = parse(&["turbo-lean", "export", "-o", "x", "--cone", "Main"]);
        assert_eq!(cfg.as_deref(), Some(std::path::Path::new(".")));
        assert_eq!(parse(&["turbo-lean", "export", "-o", "x", "--allow-empty"]), (None, true));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
