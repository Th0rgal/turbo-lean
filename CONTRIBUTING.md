# Contributing to `turbo-lean`

`turbo-lean` welcomes focused contributions from both human engineers and autonomous coding/proving agents. Every pull request is gated mechanically by the Lean 4 kernel (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`), base-pinned statement & protected-path checks (`turbo-lean pr-verify`), and our zero-checkout triage workflow ([`.github/workflows/pr-triage.yml`](.github/workflows/pr-triage.yml)).

---

## 1. Contribute in 60 Seconds

1. **Pick a disjoint target**: Check [`ROADMAP.md`](ROADMAP.md) (`<!-- active-globs: ... -->` + non-overlapping open targets) and open PRs so your diff does not collide with an active track (`warn:active-overlap`).
2. **Hydrate prebuilt Lean artifacts (zero cold rebuild)**:
   ```bash
   turbo-lean cache pull --project-dir lean
   ```
   *(Or run `turbo-lean build --project-dir lean` directly — `[cache] auto_pull = true` in [`turbo-lean.toml`](turbo-lean.toml) automatically hydrates cold `.lake/build` checkouts from the nearest ancestor `.tlpack`.)*
3. **Iterate in milliseconds**:
   ```bash
   # Single-declaration inner loop (memory-bounded, warm Zygote worker):
   turbo-lean check lean/TurboLean/<File>.lean --decl <Full.DeclName> --project-dir lean --max-memory-mb 6144

   # Audit Lean specs/proofs for non-vacuity, tightness & zero shadow stubs:
   turbo-lean --json audit-spec lean/TurboLean/Spec.lean
   ```
4. **Run the local untrusted PR gate before pushing**:
   ```bash
   turbo-lean --json pr-verify --project-dir lean --base origin/main --mode untrusted
   python3 scripts/pr_triage.py --self-test
   python3 scripts/sync_docs_inventory.py --check
   ```

---

## 2. Three PR Trust Tiers & Fast-Track Routing

Both `turbo-lean pr-verify` and `.github/workflows/pr-triage.yml` classify every PR against **base-pinned** `turbo-lean.toml` unioned fail-closed with `IMPLICIT_PROTECTED_PATHS`:

| Trust Tier | Label | What Qualifies | Merge Path |
| --- | --- | --- | --- |
| **`docs_only`** | `tier:docs-only` | Non-protected documentation only (`*.md`, `docs/**`, `SPEC_CARDS/**`, `roadmap/**`, `LICENSE*` — excluding `TRUSTED.md`, `docs/TRUSTED_BASE.md`, `AGENTS.md`, `roadmap/VALIDATION_CONTRACTS.md`, and `.github/**`). | Clean same-repo PRs arm `gh pr merge --auto --squash`; clean fork PRs receive `ready:fast-track`. |
| **`mechanical_only`** | `tier:mechanical-only` | Proof-body golfing, zero-TCB plugins (`plugins/`), or non-TCB code with **`0` protected paths**, **`0` `.lean` declaration/signature edits**, **`<= +400` net non-doc LOC**, **`<= 12` non-doc files**, **`0` Lean option/attribute escalations**, and **`0` overlaps**. | Clean same-repo PRs arm `gh pr merge --auto --squash` once CI passes; clean fork PRs receive `ready:fast-track`. |
| **`spec_or_tcb_delta`** | `tier:spec-or-tcb-delta` | Touches any implicit/configured protected path (`Spec.lean`, `Kernel.lean`, `PolicyGates.lean`, `TRUSTED*.md`, `.github/**`, `Cargo.*`, `build.rs`, `*.c`/`*.h`, `lakefile.*`, `lean-toolchain`, `turbo-lean.toml`) or alters any `.lean` `theorem`/`def`/`axiom` signature. | Requires human/architect review (`@Th0rgal` via [`.github/CODEOWNERS`](.github/CODEOWNERS)) + a **Spec Brief** in the PR body. |

---

## 3. Anti-Slop Guards & Soundness Charter

Read [`AGENTS.md`](AGENTS.md) for the full 8-rule architectural charter. In short, `pr-verify` and `pr-triage.yml` automatically flag (`warn:anti-slop`) or fail closed on:

- **Forbidden Lean escalations in mechanical PRs**: adding `maxHeartbeats`, `maxRecDepth`, `skipKernelTC`, `trustCompiler`, `linter.* false`, `@[implemented_by]`, `@[extern]`, or `@[csimp]` in `.lean` diffs blocks fast-track auto-merge and binds `slop_flags` into `VerificationReceipt`.
- **Diff bloat**: mechanical PRs exceeding `+400` net non-doc LOC (`max_mechanical_net_loc`) or `12` non-doc files (`max_mechanical_files`) are flagged `warn:anti-slop`. Net code compressions earn `win:net-deletion`.
- **Zero shadow stubs (`AGENTS.md` Rule 8)**: never invent local shadow namespaces (`namespace ConLeche`, `namespace LeanMLIR`, `namespace LNSym`) or tautological helper definitions to make a theorem compile. Escalate missing upstream dependencies as `BLOCKED_MISSING_DEPENDENCY`.

---

## 4. `Spec Brief` Requirement for `tier:spec-or-tcb-delta`

If your PR touches a protected path or changes a `.lean` declaration signature, include a `## Spec Brief` section in the PR description naming **at least one active justification tag** (`spec:bug-gap`, `spec:simplify`, or `spec:relax-constraint`), or triage will apply `needs:spec-brief`:

```markdown
## Spec Brief
- Justification: `spec:bug-gap` <!-- choose: `spec:bug-gap` | `spec:simplify` | `spec:relax-constraint` -->
- Observable contract / TCB delta:
  - What changed in the statement, specification, or TCB boundary, and why.
  - Two-sided regression / mutant refutation (`¬ NewSpec buggyImpl`) or in-kernel preservation theorem (`NewSpec impl → ExternalPromise impl`).
  - Updated Spec Card / inventory check (`python3 scripts/sync_docs_inventory.py --check`).
```

---

## 5. Reusing Zero-Checkout PR Triage in Downstream Lean 4 Repos

Any Lean 4 repository can reuse `turbo-lean`'s zero-checkout PR triage (`0` `actions/checkout` steps on `pull_request_target`) by adding `.github/workflows/triage.yml`:

```yaml
name: PR Triage
on:
  pull_request_target:
    types: [opened, synchronize, reopened, edited, ready_for_review]

permissions:
  contents: write
  issues: write
  pull-requests: write

jobs:
  triage:
    uses: Th0rgal/turbo-lean/.github/workflows/pr-triage.yml@main
    with:
      enable-auto-merge: true
      max-mechanical-net-loc: "400"
      max-mechanical-files: "12"
```
