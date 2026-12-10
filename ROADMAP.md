# `turbo-lean` Live Roadmap & Open Targets

<!-- active-globs: none -->

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically at `--base` by [`.github/workflows/pr-triage.yml`](.github/workflows/pr-triage.yml). Deep architectural milestones, cheat-proof theorem contracts, and horizon DAGs live under [`./roadmap/`](./roadmap/README.md):

| Detailed Specification | Scope |
| --- | --- |
| [`./roadmap/README.md`](./roadmap/README.md) | Asymmetric-autonomy architecture and strict separation of goals vs. execution strategies |
| [`./roadmap/GOALS.md`](./roadmap/GOALS.md) | North-star technical milestones (`G1`–`G5`: `con-leche` bridge, elaboration de-trusting, C-ABI & CAS compression) |
| [`./roadmap/OPEN_CHALLENGES.md`](./roadmap/OPEN_CHALLENGES.md) | Detailed Track A (zero-TCB JSONL-stdio accelerators) and Track B (core Lean 4 / Rust verification) specs |
| [`./roadmap/VALIDATION_CONTRACTS.md`](./roadmap/VALIDATION_CONTRACTS.md) | Locked theorem signatures, mutant-kill obligations, and anti-reward-hacking contracts (`V1`–`V5`) |
| [`./roadmap/HORIZONS.md`](./roadmap/HORIZONS.md) | Horizon sequencing (`H1`–`H3`) and file-ownership dependency graph |

---

## Status (10 Dec 2026)

Facts below are taken from `main` at `2a6d345` (`gh pr list --state merged` / `gh pr view` / `gh issue view 728`). `gh pr list --state open` returned no pull requests.

| Target | State | Evidence |
| --- | --- | --- |
| **`T-A2`** | **DONE** | [#712](https://github.com/Th0rgal/turbo-lean/pull/712) (`1a595c5`), merged 2026-12-10. Credit [@awsmadi](https://github.com/awsmadi). Stage B diagonal/boundary probe schedule pinned by measure-zero regression vectors in `fast_check.rs`. |
| **`T-A3`** | **DONE** | [#725](https://github.com/Th0rgal/turbo-lean/pull/725) (`d79b2bd`), merged 2026-12-10, superseding [#713](https://github.com/Th0rgal/turbo-lean/pull/713) (closed, not merged). Credit [@awsmadi](https://github.com/awsmadi) for the design; #725 cherry-picks their commits and records `Co-authored-by`. Sound kernel verification of untrusted subgoal-cut shards. |
| **`T-B2`** | **DONE** | [#716](https://github.com/Th0rgal/turbo-lean/pull/716) (`a9df1b7`), merged 2026-12-10. Credit [@awsmadi](https://github.com/awsmadi). Two-sided mutant regression theorems for the header-pin verifiers. |
| **`T-B3`** | **DONE** | [#714](https://github.com/Th0rgal/turbo-lean/pull/714) (`27acb6d`), merged 2026-12-10. Credit [@awsmadi](https://github.com/awsmadi). Constant-closure and environment-extension lemmas for the con-leche bridge. |
| **`T-A1`** | **open** | `plugins/bitvec_distill_plugin.py` is not on `main`. No merged or open PR claims this target. |
| **`T-B1`** | **open** | `lean/TurboLean/Proofs/KernelElabProofs.lean` on `main` re-exports M2/M3 theorems; it does not contain the proof-body algebraic compression (`win:net-deletion`) this target asks for. No merged or open PR claims it. |
| **`#728`** | **open** | [#728](https://github.com/Th0rgal/turbo-lean/issues/728), filed 2026-12-10 by @Th0rgal. Follow-up to #725: replace the untrusted-cut keyword token gate (`reject_cut_shard_effects`) with bwrap shard replay. Not implemented on `main`. |

`roadmap/OPEN_CHALLENGES.md` has no per-target status table. Its challenge write-ups (`A1`–`A5`, `B1`–`B5`) are the long-horizon specs, not these `T-*` dispatch rows, and are unchanged.

---

## 1. Active Core Tracks (`warn:active-overlap`)

The globs declared in `<!-- active-globs: ... -->` at the top of this file are currently under active core refactoring. Uncoordinated PRs touching these paths are automatically labeled `warn:active-overlap` and held from fast-track auto-merge.

As of 10 Dec 2026, `gh pr list -R Th0rgal/turbo-lean --state open` is empty, so no core track is active and the comment lists no globs:

| Track | Active Glob Footprint | Focus |
| --- | --- | --- |
| *(none)* | — | No open pull request is refactoring a core path. |

---

## 2. Non-Overlapping Open Targets (Ready for Contributors & Agents)

Each target below owns a **disjoint file footprint** outside `active-globs`. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` files), and include benchmark or test receipts.

### Track A — Zero-TCB Plugins & Counterexample Search (`tier:mechanical-only` eligible)

| Target ID | Owned Footprint (Disjoint) | Deliverable & Mechanical Gate |
| --- | --- | --- |
| **`T-A1`** | `plugins/bitvec_distill_plugin.py` *(new)* + unit test in `scripts/` | **Open.** Out-of-process JSONL-stdio proof-distillation plugin emitting minimal `simp only` / `omega` / `decide` rewrites (`rewritten_proof`) behind `SpeculativeGate` (`>= 1%` warm/cold geomean improvement; [`OPEN_CHALLENGES.md` §A1](./roadmap/OPEN_CHALLENGES.md)). |
| **`T-A2`** | `crates/turbo-lean/src/fast_check.rs` *(diagonal seed generator)* | **DONE** — [#712](https://github.com/Th0rgal/turbo-lean/pull/712) by [@awsmadi](https://github.com/awsmadi). Native diagonal/boundary witness seeding (`x = y`, `0`, `1`, `2^k - 1`) in CPU `fast-check` with `0` false refutations on true theorems (`cargo test --locked --bin turbo-lean fast_check::`). |
| **`T-A3`** | `crates/turbo-lean/src/splitter.rs` + `crates/turbo-lean/src/check/` | **DONE** — [#725](https://github.com/Th0rgal/turbo-lean/pull/725) (supersedes [#713](https://github.com/Th0rgal/turbo-lean/pull/713)); credit [@awsmadi](https://github.com/awsmadi). Sound implication-chain verification for external `subgoal_cuts` shards (`0 sorryAx`, `--disallow-statement-changes`; [`OPEN_CHALLENGES.md` §A3](./roadmap/OPEN_CHALLENGES.md)). |

### Track B — Formal Proofs, Compression & Soundness Bridges (`tier:mechanical-only` or `tier:spec-or-tcb-delta`)

| Target ID | Owned Footprint (Disjoint) | Deliverable & Mechanical Gate |
| --- | --- | --- |
| **`T-B1`** | `lean/TurboLean/Proofs/KernelElabProofs.lean` | **Open.** Proof-body algebraic compression (`win:net-deletion`, `0` statement edits, `0` `maxHeartbeats` bumps) passing `./scripts/ci_verify.sh` and `turbo-lean pr-verify --disallow-statement-changes`. |
| **`T-B2`** | `lean/TurboLean/ElabAudit.lean` *(requires `Spec Brief`)* | **DONE** — [#716](https://github.com/Th0rgal/turbo-lean/pull/716) by [@awsmadi](https://github.com/awsmadi). Kernel-backed `HeaderPin` binder-shadowing & macro-spoofing mutant regression theorems (`>= 3` mutants refuted, `audit-spec --policy strict-proofs`; [`OPEN_CHALLENGES.md` §B2](./roadmap/OPEN_CHALLENGES.md)). |
| **`T-B3`** | `verification/con-leche-bridge/ConLecheBridge/` *(requires `Spec Brief`)* | **DONE** — [#714](https://github.com/Th0rgal/turbo-lean/pull/714) by [@awsmadi](https://github.com/awsmadi). Additional `.olean` constant-closure & environment-extension bridge lemmas against pinned upstream `leanprover/con-leche`, verified by `python3 scripts/check_con_leche_bridge_sync.py`. |
| **`#728`** | `crates/turbo-lean/src/check.rs` + `crates/turbo-lean/src/zygote/**` *(follow-up to `T-A3`)* | **Open.** Replace the untrusted-cut keyword token gate with bwrap shard replay ([#728](https://github.com/Th0rgal/turbo-lean/issues/728)). The keyword gate stays until this lands; do not delete `reject_cut_shard_effects` as part of an incomplete sandbox. |

---

## 3. 7-Day Expiring Claims Protocol

To prevent stale reservations while avoiding duplicate work across human contributors and agent swarms:

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** open Target ID (`T-A1`, `T-B1`, or [#728](https://github.com/Th0rgal/turbo-lean/issues/728)) and its exact file glob. `T-A2`, `T-A3`, `T-B2`, and `T-B3` are done (see Status). `pr-triage.yml` automatically detects file overlaps across open PRs (`warn:active-overlap`).
2. **Automatic 7-day expiry**: Every claim expires automatically **7 calendar days** (`UTC`) after its last pushed commit with green or progressing CI. An expired claim may be picked up immediately by another contributor without waiting for manual unassignment.
3. **No spec edits inside proof-golf claims**: If working a `tier:mechanical-only` target reveals a genuine specification gap, do not weaken the theorem in place — open a separate minimal `tier:spec-or-tcb-delta` PR with a `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`).

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| --- | --- | --- | --- | --- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target above |
