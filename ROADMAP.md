# `turbo-lean` Live Roadmap & Open Targets

<!-- active-globs: crates/turbo-lean/src/audit_spec.rs, crates/turbo-lean/src/mcp.rs, crates/turbo-lean/src/zygote/** -->

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically at `--base` by [`.github/workflows/pr-triage.yml`](.github/workflows/pr-triage.yml). Deep architectural milestones, cheat-proof theorem contracts, and horizon DAGs live under [`./roadmap/`](./roadmap/README.md):

| Detailed Specification | Scope |
| --- | --- |
| [`./roadmap/README.md`](./roadmap/README.md) | Asymmetric-autonomy architecture and strict separation of goals vs. execution strategies |
| [`./roadmap/GOALS.md`](./roadmap/GOALS.md) | North-star technical milestones (`G1`–`G5`: `con-leche` bridge, elaboration de-trusting, C-ABI & CAS compression) |
| [`./roadmap/OPEN_CHALLENGES.md`](./roadmap/OPEN_CHALLENGES.md) | Detailed Track A (zero-TCB JSONL-stdio accelerators) and Track B (core Lean 4 / Rust verification) specs |
| [`./roadmap/VALIDATION_CONTRACTS.md`](./roadmap/VALIDATION_CONTRACTS.md) | Locked theorem signatures, mutant-kill obligations, and anti-reward-hacking contracts (`V1`–`V5`) |
| [`./roadmap/HORIZONS.md`](./roadmap/HORIZONS.md) | Horizon sequencing (`H1`–`H3`) and file-ownership dependency graph |

---

## 1. Active Core Tracks (`warn:active-overlap`)

The globs declared in `<!-- active-globs: ... -->` at the top of this file are currently under active core refactoring. Uncoordinated PRs touching these paths are automatically labeled `warn:active-overlap` and held from fast-track auto-merge:

| Track | Active Glob Footprint | Focus |
| --- | --- | --- |
| **Stage B `audit-spec` Cross-Module Closure** | `crates/turbo-lean/src/audit_spec.rs` | Per-project ancestor config isolation, witness provenance, and transitive definition-closure checks |
| **MCP Workspace & Telemetry Routing** | `crates/turbo-lean/src/mcp.rs` | Forwarding `project_dir` in `turbo_audit_spec` and low-overhead multi-agent session diagnostics |
| **CoW Zygote Prefix & Pool Lifecycle** | `crates/turbo-lean/src/zygote/**` | Memory-bounded `turbo-zygote` fork-shard pooling, cgroup/RSS pressure eviction, and G1 `csimp` posture attestation |

---

## 2. Non-Overlapping Open Targets (Ready for Contributors & Agents)

Each target below owns a **disjoint file footprint** outside `active-globs`. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` files), and include benchmark or test receipts.

### Track A — Zero-TCB Plugins & Counterexample Search (`tier:mechanical-only` eligible)

| Target ID | Owned Footprint (Disjoint) | Deliverable & Mechanical Gate |
| --- | --- | --- |
| **`T-A1`** | `plugins/bitvec_distill_plugin.py` *(new)* + unit test in `scripts/` | Out-of-process JSONL-stdio proof-distillation plugin emitting minimal `simp only` / `omega` / `decide` rewrites (`rewritten_proof`) behind `SpeculativeGate` (`>= 1%` warm/cold geomean improvement; [`OPEN_CHALLENGES.md` §A1](./roadmap/OPEN_CHALLENGES.md)). |
| **`T-A2`** | `crates/turbo-lean/src/fast_check.rs` *(diagonal seed generator)* | Native diagonal/boundary witness seeding (`x = y`, `0`, `1`, `2^k - 1`) in CPU `fast-check` with `0` false refutations on true theorems (`cargo test --locked --bin turbo-lean fast_check::`). |
| **`T-A3`** | `crates/turbo-lean/src/splitter.rs` + `crates/turbo-lean/src/check/` | Sound implication-chain verification for external `subgoal_cuts` shards (`0 sorryAx`, `--disallow-statement-changes`; [`OPEN_CHALLENGES.md` §A3](./roadmap/OPEN_CHALLENGES.md)). |

### Track B — Formal Proofs, Compression & Soundness Bridges (`tier:mechanical-only` or `tier:spec-or-tcb-delta`)

| Target ID | Owned Footprint (Disjoint) | Deliverable & Mechanical Gate |
| --- | --- | --- |
| **`T-B1`** | `lean/TurboLean/Proofs/KernelElabProofs.lean` | Proof-body algebraic compression (`win:net-deletion`, `0` statement edits, `0` `maxHeartbeats` bumps) passing `./scripts/ci_verify.sh` and `turbo-lean pr-verify --disallow-statement-changes`. |
| **`T-B2`** | `lean/TurboLean/ElabAudit.lean` *(requires `Spec Brief`)* | Kernel-backed `HeaderPin` binder-shadowing & macro-spoofing mutant regression theorems (`>= 3` mutants refuted, `audit-spec --policy strict-proofs`; [`OPEN_CHALLENGES.md` §B2](./roadmap/OPEN_CHALLENGES.md)). |
| **`T-B3`** | `verification/con-leche-bridge/ConLecheBridge/` *(requires `Spec Brief`)* | Additional `.olean` constant-closure & environment-extension bridge lemmas against pinned upstream `leanprover/con-leche`, verified by `python3 scripts/check_con_leche_bridge_sync.py`. |

---

## 3. 7-Day Expiring Claims Protocol

To prevent stale reservations while avoiding duplicate work across human contributors and agent swarms:

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID (`T-A1`..`T-B3`) and its exact file glob. `pr-triage.yml` automatically detects file overlaps across open PRs (`warn:active-overlap`).
2. **Automatic 7-day expiry**: Every claim expires automatically **7 calendar days** (`UTC`) after its last pushed commit with green or progressing CI. An expired claim may be picked up immediately by another contributor without waiting for manual unassignment.
3. **No spec edits inside proof-golf claims**: If working a `tier:mechanical-only` target reveals a genuine specification gap, do not weaken the theorem in place — open a separate minimal `tier:spec-or-tcb-delta` PR with a `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`).

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| --- | --- | --- | --- | --- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target above |
