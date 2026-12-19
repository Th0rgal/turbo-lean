# Performance Research Charter

`turbo-lean` operates as a continuous, evidence-driven performance research organization governed by a central **Research Director & Chief Architect** and three persistent, autonomous research programs. This charter defines the organization, scientific method, decision rights, epistemic and soundness boundaries, integration rules, and resource policies.

Architectural TCB invariants, C-ABI specification rules, and PR trust tiers remain governed by [`AGENTS.md`](../AGENTS.md), [`docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), [`docs/ARCHITECTURE_AND_TCB.md`](../docs/ARCHITECTURE_AND_TCB.md), [`roadmap/VALIDATION_CONTRACTS.md`](../roadmap/VALIDATION_CONTRACTS.md), and [`CONTRIBUTING.md`](../CONTRIBUTING.md).

---

## 1. Organization & Decision Rights

### Three Persistent Research Programs

| Program | Directory | Mission |
| --- | --- | --- |
| **Program A — Cold Build Performance** | [`research/programs/cold-build/`](programs/cold-build/README.md) | Make `turbo-lean` the fastest practical way to build Lean 4 projects from scratch without compromising correctness, outperforming `lake build` and credible alternatives across small, medium, and Mathlib-scale repositories. |
| **Program B — Incremental CI Performance** | [`research/programs/incremental-ci/`](programs/incremental-ci/README.md) | Make `turbo-lean` the best verification infrastructure for Lean continuous integration (especially `boost.ci`) and developer inner loops: clean worktrees with warm caches, no-ops, proof edits, declaration changes, foundational touches, branch switches, `.tlpack` cross-machine sync, `pr-verify`, and large Mathlib cones. |
| **Program C — Multi-Agent Verification** | [`research/programs/multi-agent/`](programs/multi-agent/README.md) | Make `turbo-lean` the best verification infrastructure for large-scale autonomous mathematical research (especially Maxwell): maximize useful kernel-verified mathematical progress per unit of time and compute across `1..32+` concurrent agents sharing computation, memory, and persistent environments under contention. |

### Decentralize Exploration, Centralize Production Architecture

- **Program Leaders** are principal performance researchers and technical leads. Each leader owns bottleneck profiling, literature and cross-system analysis (compilers, build systems, theorem provers, databases, OS primitives), competing hypothesis generation, cheap discriminating experiments, and isolated branch prototypes (`exp/cold-build/<slug>`, `exp/incremental-ci/<slug>`, `exp/multi-agent/<slug>`).
- **Research Director & Chief Architect** owns global research strategy, production architecture (`main`), shared infrastructure (`module_builder`, `lake_build`, `db`, `check`, `zygote`, `lean/TurboLean`), cross-program synthesis, compute allocation, independent multi-family review, and all integration/release decisions.
- **Single Production Spine**: Three competing production implementations must never emerge. Experimental branches may explore radical architectural departures freely, but production integration passes strictly through the Director into one coherent `main` codebase.

---

## 2. Scientific Method & Rolling Epochs

Each program progresses in asynchronous, rolling **research epochs** without artificial cross-program lockstep. Every epoch executes the 10-step loop:

1. **Establish the measured frontier** ([`FRONTIER.md`](FRONTIER.md)) on representative real repositories.
2. **Profile and isolate the dominant bottleneck** (wall time, CPU, syscall/I/O amplification, RSS/PSS, lock contention, tail latency).
3. **Generate competing hypotheses**, including non-local and architectural alternatives beyond the current roadmap.
4. **Estimate expected impact and experimental cost** (Amdahl ceiling vs. implementation and compute cost).
5. **Design the cheapest discriminating experiment** capable of falsifying the hypothesis quickly.
6. **Build an isolated prototype** on `exp/<program>/<slug>` when code validation is warranted. Architectural prototypes require a concrete hypothesis, bounded cost, and evaluation plan—not prior proof of gain—before prototyping.
7. **Measure against credible external baselines** (`lake build`, `LAKE_ARTIFACT_CACHE`, `lake env lean`, `lake serve`) under identical documented conditions.
8. **Reject, refine, or reproduce**: log negative and falsified hypotheses in [`EXPERIMENTS.md`](EXPERIMENTS.md) so failed ideas are never rediscovered.
9. **Integrate winning improvements through the Director** after reproduction, cross-program regression checks, and TCB/soundness review.
10. **Re-profile the updated system** and open the next epoch—never continue optimizing a bottleneck that no longer dominates.

### Explicit Stopping Criteria

Every experiment and research direction must declare an upfront **falsification / stopping rule** (time/compute ceiling and minimum measurable win threshold). When an approach fails its discriminating test twice or plateaus below noise, cut it, record the negative result in [`EXPERIMENTS.md`](EXPERIMENTS.md), challenge the underlying premise, and pivot to a structurally different mechanism.

---

## 3. Correctness, Epistemic Tiers & Benchmark Standards

1. **Inviolable Mathematical & Security Guarantees**:
   Never weaken kernel checking (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`), statement pinning, nested-inductive or `@[csimp]`/`@[implemented_by]` hygiene, path-traversal/symlink (`O_NOFOLLOW`) defenses, or untrusted `bwrap` isolation. Never weaken tests or silently skip verification to post faster numbers.
2. **Three Explicit Epistemic Tiers**:
   Every command, API, and benchmark claim must preserve a sharp boundary between:
   - **Trusted Verification** (`build --audit`, `ci-verify`, `pr-verify`, audited `pool.attach` / `check`): independent `Kernel.Environment.replay` + `KernelGate` + cryptographically bound provenance.
   - **Fast Local / Speculative Feedback** (`build`, `fast-check`, speculative tactic racing): `local_unaudited` CAS or pre-kernel counterexample/elaboration feedback; never stamped as `"trusted"` or exported via `cache push`.
   - **Experimental Verification** (`exp/*` prototypes): isolated research prototypes under evaluation; ineligible for production claims until reproduced, reviewed, and merged.
3. **Honest Equivalence & Two-Stage Measurement**:
   - Never misrepresent cached work as a cold computation or compare mismatched dependency states.
   - Record exact git SHAs (both `turbo-lean` and target corpus), Lean toolchain, CPU/RAM/filesystem, `--jobs` / `LEAN_NUM_THREADS`, cache state, exact commands, median + p95/max + variance, and peak RSS/PSS.
   - **Stage 1 (Screening)**: inexpensive targeted microbenchmarks or single-cone runs to falsify weak ideas cheaply.
   - **Stage 2 (Production Claim)**: $N \ge 3$ repeated measurements on an uncontended machine (isolated VM or quiet dedicated cores) plus independent reproduction and full CI (`6/6` Rust shards, Lean `AxiomAudit`, `pr-verify`, `x86_64` + `arm64`).
4. **Cross-Program Regression & Simplicity Ratchet**:
   Shared-infrastructure changes must be evaluated for regressions across Cold Build, Incremental CI, and Multi-Agent workloads before merge. When performance is comparable, prefer the simpler design and actively delete superseded complexity ($\Delta\text{LOC} \le 0$ where practical).

---

## 4. Resource Policy & Operational Continuity

- **Dynamic Value-Based Allocation**: Compute is allocated by expected research value rather than fixed equal quotas or permanent VM ownership.
- **Zero Idle Paid Compute**: Leaders perform code analysis, profiling design, unit testing, and lightweight prototyping without holding dedicated cloud VMs. Ephemeral isolated VMs are rented on demand for heavy builds and uncontaminated benchmarks—serializing heavy runs on any single machine—and must be destroyed (or snapshot-archived and stopped) immediately once artifacts and git bundles/branches are harvested.
- **Separation of Durable Knowledge vs. Operational State**:
  - **Repository (`research/`)**: Durable charter, measured performance frontier, architectural principles, program agendas, and confirmed/falsified experiment ledger (zero internal hostnames or ephemeral local paths).
  - **Mission Boards**: Live operational state (active mission IDs, leased VM IDs and TTLs, in-flight epoch step, current branch head, spending ledger).
- **Leader Context Recovery**: After any reset or epoch resumption, a leader recovers complete context by reading (1) its own mission board, (2) `research/CHARTER.md`, `research/FRONTIER.md`, and `research/EXPERIMENTS.md`, and (3) `research/programs/<program>/README.md`.
