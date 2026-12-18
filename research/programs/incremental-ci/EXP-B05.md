# EXP-B05 — Audited left-out lakefiles (`H-B12`), promisor-safe Mechanism A and invocation-style audits (`H-B13`)

- **Program / Epoch**: Program B, Epoch 5. Branch `exp/incremental-ci/epoch5-analysis-5of5-and-mathlib-d9-zero`
  on `main` `07adea60` (PR `#894`): `522c3c31` (prototype) + `dc6fbdb3` (review hardening). VM-measured code `dc6fbdb3`.
- **Budget**: `$0.50` of `$1.20` (one boat `xlarge`, destroyed right after harvest; 0 idle VMs).
- **Reviews**: cross-family `review-astra-exp-b05` (`B05-01..07`, executable Lean 4.36 counterexamples) and a Chief
  Architect audit (`CA-B05-01..03`) folded into `dc6fbdb3`; Director delta review `APPROVED`.
- **Outcome**: **`PARTIAL`**.
  - `H-B12` **CONFIRMED** for its claim: on the clean VM analysis gets past the output-ownership preflight for the first
    time (no ownership error in any phase), with `0` `lake` execve and `0` lakefile elaborations (strace, three phases).
    analysis then fails at the next gate, the `D9` host-effect refusal (`10` roots, `2876` importers), so `#819` stays 4/5.
  - `H-B13` **CONFIRMED** for `D9`: riemann-hypothesis `IntegerPowerProducts` has **0** host-effect refusals with stock
    Git 2.43 on Lake's promisor clones (EXP-B04: 139). The proof is `SHARD VERIFIED` cold and `CACHE HIT` warm, but every
    run still exits 1 on a different fail-closed gate (`scripts.Cache` executable root, see below).

## Commits

| Item | Commit | What |
| --- | --- | --- |
| `H-B12` | `522c3c31`, `dc6fbdb3` | Real analysis tree has four left-out packages; two failed the reader. doc-gen4 `b3ed25bf`: one guillemet package name (`package «doc-gen4»`) accepted. subverso `f9c40d40` (nine load-time `#eval CommandElabM`, `meta if`): `AUDITED_LEFT_OUT_LAKEFILES` (manifest package name + BLAKE3 of the exact `lakefile.lean`; never untrusted; same C04 scope; table folded into `current_policy_identity()`). Hardening (`B05-01/04`): after a package declaration or its `where` body the next significant line must start a top-level command; `;` refused in field bodies; any non-binder `<outputDir> :=` refused. |
| `H-B13` part 1 | `522c3c31`, `dc6fbdb3` | Mechanism A's pinned-blob read through `git_readonly_checkout` (no-lazy-fetch shadow repository on Git 2.39–2.45). Real promisor-clone test with `/usr/bin/git` 2.43, incl. hidden-altered asset and a genuinely missing blob (refused, never fetched). |
| `H-B13` part 2 | `522c3c31`, `dc6fbdb3` | Digest-pinned audited modules: `Mathlib.Tactic.Says` (`says` stays tainted: `CI` selects the proof term), `Plausible.{Testable,Tactic}`, `LeanSearchClient.{Syntax,LoogleSyntax}` (incl. `SearchServer`, `instInhabitedSearchServer`), `Mathlib.Tactic.Linter.UnusedTactic` (names the `says` kind only as data; imported by `Mathlib.Init`). `#`-prefixed tokens matched as symbol-trie atoms (`B05-02`). |

## Clean-VM receipt (boat `xlarge`, Ubuntu 24.04.4, 16 vCPU / 31 GiB, system Git 2.43.0, `turbo-lean 0.1.0 (dc6fbdb3)` from GitHub)

Raw: `incr-ci-epoch5-vm/results/` (`b05-results.tgz` sha256 `18c2db7e…e762`). Step 4 (riemann) overlapped the end of
step 2 and the start of step 3 (shared daemon-stop lock delayed analysis cold ~5 min): riemann and analysis timings were
taken under load; verdicts are unaffected.

`#819` table (`bench.sh`, wall s):

| theorem | cold | warm ×3 | edit | revert | verdict |
| --- | --- | --- | --- | --- | --- |
| cedar `applicative_none` | 1.82 | 0.14 / 0.14 / 0.13 | 0.99 | 0.86 | **PASS** |
| cedar `and_bool_operands_is_boolean_and` | 7.48 | 0.23 / 0.22 / 0.23 | 1.07 | 0.96 | **PASS** |
| cedar `lub_comm` | 9.40 | 0.25 / 0.24 / 0.26 | 1.97 | 0.85 | **PASS** |
| verity `Uint256.add_comm` | 544.8 (`SHARD VERIFIED` 7.6 s) | 1.23 / 0.99 / 0.97 | 3.74 | 0.97 | **PASS** (warm `-25%` vs EXP-B04) |
| analysis `Chapter2.Nat.add_comm` | 34.2 | 13.6–14.3 | 14.6 | 14.8 | **FAIL** (`D9`, past ownership) |

- cedar warm `--json` (evaluator): runs 2–3 **182 / 177 ms** (`setup` 84–92 ms, `import_refresh` 65–78 ms).
- **analysis** (every phase, `--json` and strace runs): `Refusing to trust stale external host-effect dependency
  module(s): 2886 … 10 on their own account … 2876 only because they import one of those`. Roots: `Batteries.Tactic.Lint.Frontend`
  (batteries `b4b25a38`), `Mathlib.Tactic.Linter.{FindDeprecations,Header,UnusedTactic,ValidatePRTitle}`,
  `Mathlib.Tactic.NormNum.Ineq` (a real `says` user), `Mathlib.Tactic.Says`, `Mathlib.Tactic.Widget.{CommDiag,StringDiagram}`
  (mathlib `fc4f59e5`, not the audited `b19a33db` digests) and `ProofWidgets.Component.HtmlDisplay` (two include sites).
  Mechanism A admitted analysis' seven single-site ProofWidgets modules (the static closure had 17 roots).
  strace (cold/warm/edit): `0` `lake` execve, `0` lines naming verso/subverso/doc-gen4/lakefile; only `git` (41×),
  `turbo-lean` and one `lean --githash`. On the VM Lake did not clone doc-gen4/leansqlite at all.
- **riemann-hypothesis** `check src/Lib/General/Algebra/IntegerPowerProducts.lean --decl New.DiscreteSeries.zpow_sum_of_ne_zero`
  (11 promisor clones, `TURBO_LEAN_GIT=/usr/bin/git` 2.43): no refusal, no `trusted Git unavailable`; cold `SHARD VERIFIED`
  (33.9 s), warm `SHARD CACHE HIT` ×2; then each run spends ~5 min in the Lake-file-input path (`lake build Lib Main New`,
  replay of 847 modules) and exits 1: ``Non-importable executable root `scripts.Cache` in `GRH` shadows module prefix
  `scripts`: fail-closed`` (rh's `[[lean_exe]] cache`, `root = "scripts.Cache"`, `srcDir = ".."`). Negative control
  `TURBO_LEAN_GIT=/nonexistent`: fails closed (759 refused, `trusted Git unavailable`). Its hint still says
  "Install Git >= 2.46", which is stale since Git 2.39–2.45 works through the shadow repository.

## Local test receipt
Targeted subsets at `dc6fbdb3` (C04, #816, KernelGate, #819, ownership, host effects, policy, lakefile, trusted Git,
shadow/promisor, audit, pr_verify, splitter, hygiene): 449 passed, 2 known (one baseline failure, one load-only). Mutants:
6/7 (`H-B12`, survivor equivalent) + 9/9 (hardening) killed; Mechanism A revert killed.

## Epoch 6 queue (EXP-B06, Director ruling on `says`)
1. **analysis `D9`** (10 roots): re-pinned entries for the `fc4f59e5`/`b4b25a38` variants (Header, UnusedTactic,
   Frontend, Says); new audits for ValidatePRTitle and FindDeprecations; `NormNum.Ineq` as a `Prop`-only entry (both `says`
   sites are inside theorem proofs; record that `simp` may add auxiliary lemma constants); `says` stays tainted globally.
2. **Multi-site `include_str`** (HtmlDisplay, StringDiagram, CommDiag): presence-only N-site checks are unsound (an
   `.olean` last built when the assets held each other's current contents passes while stale; pinning the revision does
   not pin the `.olean`'s provenance). Needs site→declaration correspondence read from the `.olean` (constant values +
   declaration ranges); `CommDiag.mkCommDiag` has two sites in one declaration.
3. **riemann rc**: model rh's out-of-library executable root (`scripts.Cache`, `srcDir = ".."`) instead of failing closed,
   and find why every warm run re-enters the Lake-file-input path (~5 min).
4. Update the trusted-Git hint for Git 2.39–2.45; `H-B4'''` (< 0.2 s `link_exe`) still open.
