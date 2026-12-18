# EXP-B04 — Left-out dependency ownership (`H-B10b`), audited host effects (`H-B11a'`), fast executable restore (`H-B4''`)

- **Program / Epoch**: Program B, Epoch 4. Branch `exp/incremental-ci/epoch4-analysis-verity-and-fast-exe-restore`,
  stacked on EXP-B03's frozen merge head `242fb587` (PR `#892`). VM-measured code `bfaae6e4`.
- **Budget**: `$0.50` of `$1.20` (one boat `xlarge`, destroyed right after harvest; 0 idle VMs).
- **Reviews**: cross-family `review-astra-exp-b04-p1`, `-p2a` (live Lean 4.36 / Git 2.43 probes), `-p2b`, plus two
  Chief Architect audits — every finding fixed before the VM run (Director clearance for `bfaae6e4`).
- **Outcome**: **`PARTIAL`** — `H-B4''` CONFIRMED for restore cost (`link_exe` 13–14.5 s cold → 0.64–0.79 s restore,
  byte-identical binary Lake replays) but the < 0.2 s target is not met; `H-B11c` PARTIAL (cedar warm 0.12–0.26 s,
  verity warm 1.26–1.35 s); `H-B10b` PARTIAL (TauCeti and verso placed; analysis still fails closed on `subverso`);
  `H-B11a'` PARTIAL (Mechanism B clears `Mathlib.Init`'s closure; riemann still refused on 9 roots). `#819` 4/5.

## Commits

| Item | Commit(s) | What |
| --- | --- | --- |
| `H-B10b` | `b39e8cda`, `b52e760a` | `downloadCacheService`/`downloadCacheService?` are known-unsupported package fields (download source, not an output directory), so TauCeti keeps its output directories known. A left-out refused `lakefile.lean` is placed only if `lakefile_lean_keeps_default_output_dirs` proves Lake's default output directories (one column-0 `package`, strict known fields, no declaring/altering construct, attribute allowlist, Lake/Lean/Std/Init imports, no column-0 top-level `;`, no indented continuation after a bare `package`, `.word` exempt only after a lowercase non-`_root_` receiver); C04 scope: the five directories only, for a package turbo-lean never builds or loads. |
| `H-B4''` | `d9aa1f53`, `b52e760a` | Executable restore and link key hash each file once (stat-validated cache for the `.c` key inputs; a transaction-local fresh read for the binary/objects at the restore and publication acceptance boundaries); `exe_link <t>: key=…ms restore=…ms` profile lines. |
| `H-B11a'` A | `7adc1be5`, `34147971` | Lake's `.olean` of a clean pinned dependency module whose only host effect is ONE `include_str` is reused when the asset (leading-`..` path walked without symlinks/`.lake`, inside the package) equals the manifest-pinned blob (`git cat-file blob <rev>:<path>`), the module source does not contain it (raw or decoded literal), the `.olean` holds it as a persistent Lean string object (exact header, aligned, 64-bit LE) and it is no newer than the `.olean`. Strict single-pass site scanner. Local reuse only: a trusted `module_full` never flattens such an `.olean`. |
| `H-B11a'` B | `4595fd5d`, `0b37ae17`, `196071dd`, `a45c68c2`, `b7464e71`, `bfaae6e4` | `AUDITED_PINNED_MODULES`: digest-pinned reviewed entries (`Mathlib.Tactic.Linter.Header` @ mathlib `b19a33db`, `Batteries.Linter.Frontend` @ batteries `18769424`) with full effect contracts, invoking syntax and namespace-scoped helpers (incl. in-module deprecated aliases); importers that use the syntax or can resolve a helper stay tainted. `current_policy_identity()` binds the table into every persistent host-effect-dependent record; canonical versioned table encoding; zygote CoW audit policy folds it too. |

## Clean-VM receipt (boat `xlarge`, 16 vCPU / 31 GiB, Ubuntu 24.04.4, `turbo-lean 0.1.0 (bfaae6e4)` from GitHub, system Git 2.43.0, unmodified repos, porcelain clean throughout)

Raw: `incr-ci-epoch4-vm/results/` (`b04-results.tgz` sha256 `51ed46b8…cf6f`).

`#819` table (`bench.sh`, wall s):

| theorem | cold | warm ×3 | edit | revert | verdict | vs EXP-B03 |
| --- | --- | --- | --- | --- | --- | --- |
| cedar `applicative_none` | 1.45 | 0.12 / 0.12 / 0.12 | 0.91 | 0.81 | **PASS** | warm 0.21 → 0.12 |
| cedar `and_bool_operands_is_boolean_and` | 6.49 | 0.21 / 0.20 / 0.20 | 1.04 | 0.88 | **PASS** | warm 0.37–0.44 → 0.20 |
| cedar `lub_comm` | 8.81 | 0.26 / 0.25 / 0.24 | 2.14 | 0.94 | **PASS** | warm 0.42–0.50 → 0.24–0.26 |
| verity `Uint256.add_comm` | 691.3 (`SHARD VERIFIED` 9.6 s) | 1.35 / 1.28 / 1.26 | 5.04 | 1.49 | **PASS** — cold slow | warm 1.95–2.36 → 1.26–1.35 |
| analysis `Chapter2.Nat.add_comm` | 25.3 | 5.0–6.2 | 7.6 | 7.1 | **FAIL** (ownership, fail-closed) | same blocker class, new root |

- cedar warm `--json`: runs 2–3 **228 / 231 ms** (`setup` ~104 ms, `import_refresh` ~97 ms); run 1 1218 ms
  (`identity_probe` 792 ms, first hit after the other benches). The EXP-B03 cedar drift is gone.
- verity warm `--json`: **1188 / 1213 ms** (runs 2–3), `setup` 976 / 1013 ms (EXP-B03 1.6–1.8 s); run 1 2259 ms.
- **analysis**: every phase `Error: cannot resolve Lake output ownership for all active packages`; execve: only
  `turbo-lean` ran, 0 `verso` lines. Local diagnosis: verso, MD4Lean, UnicodeBasic, illuminate, leansqlite pass the
  default-output-dirs reader, but **`subverso`**'s lakefile runs `#eval show CommandElabM Unit from do …` nine times —
  arbitrary command elaboration at load, which can declare or alter a package — so its output directories are not
  knowable without running it. Refusing is correct; placing analysis needs a different design (Epoch 5).
- **verity cold** (Director-endorsed finding): `evmyul` dirties its own checkout (its targets runtime-clone `sha2/` and
  `keccak256/` into the package directory) and its `EvmYul.FFI.ffi` (`@[extern]`) / `EvmYul.PerformIO`
  (`unsafePerformIO`) modules are genuinely host-dependent, so refusing prebuilt reuse there is the only sound
  behaviour; the cold run stays on the owned-module Lake path (691 s; 9.6 s to `SHARD VERIFIED`). Out of scope for A/B.

Batteries `66e46918` clean-worktree restore with the executable cache (`TURBO_LEAN_JOBS=4`, fast-local; wall s):

| arm | cold | restores | modules cached / compiled | `link_exe` (cold → restores) | `exe_link` key / restore |
| --- | --- | --- | --- | --- | --- |
| default | 48.0 | **11.0 / 11.4 / 11.0** (EXP-B03 18.4–21.7) | 153 / 43 | 14.5 s → 0.64–0.79 s | 11 ms / 0.62–0.78 s |
| allowlisted | 38.4 | **5.18 / 4.98 / 4.87** (EXP-B03 6.2–6.7) | 191 / 5 | 13.0 s → 0.64–0.68 s | 11–12 ms / 0.63–0.67 s |

Lake afterwards `Replayed runLinter:exe` with 0 `Linking`/`Compiling` lines; restored `runLinter` sha256
`4728ca97…6718` (identical to EXP-B03's Lake link). The restore itself (~0.65 s: materialize + fresh-hash
validation of the binary and every object) is now the floor; < 0.2 s needs trusting CAS digests at materialization.

riemann-hypothesis `6825a872` after `lake exe cache get`, `check src/Lib/General/Algebra/IntegerPowerProducts.lean
--decl New.DiscreteSeries.zpow_sum_of_ne_zero`: **REFUSED** (cold 47.8 s, warm 23.1 / 18.8 s) — **139 refused: 9
root causes, 130 importers only**. Roots: `LeanSearchClient.{LoogleSyntax,Syntax}`, `Mathlib.Tactic.Says`,
`Plausible.Testable` (invocation-style, EXP-B05) and `ProofWidgets.Component.{Basic,FilterDetails,MakeEditLink,
OfRpcMethod,RefreshComponent}`. `Mathlib.Tactic.Linter.Header` and `Batteries.Linter.Frontend` no longer appear
(Mechanism B). The five ProofWidgets modules were not admitted by Mechanism A on this run; the run printed
"trusted Git unavailable for proofwidgets: Git 2.43 … `.git/config` contains `promisor`", and Mechanism A's pinned-blob
check needs trusted Git, so it fails closed there — to confirm with Git ≥ 2.46 (`TURBO_LEAN_GIT`) in Epoch 5.

## Local test receipt
Full suites this epoch at `b52e760a`, `0b37ae17`, `34147971`, `a45c68c2`: baseline-parity (6 environment/flaky
failures plus load-flaky tests that pass isolated); targeted policy/host-effects/pr_verify subsets at `bfaae6e4`
146 + 64 passed (2 baseline bwrap failures). Mutants killed for every review fix (≈ 40 this epoch); survivors are
documented defence-in-depth checks.

## Epoch 5 queue
1. **analysis**: a sound placement for a left-out package whose config executes code at load (subverso) — e.g. prove
   the root's own build tree holds no foreign outputs, or a reviewed digest-pinned config entry; never run it.
2. **riemann D9**: audited entries for `Says` (invocation token `says`: its CI-dependent proof term makes users'
   `.olean`s host-dependent), `LeanSearchClient.*` (full helper/namespace inventory ignoring import headers),
   `Plausible.Testable` + `Plausible.Tactic` (cross-module `plausible`/`#test`); confirm Mechanism A with Git ≥ 2.46.
3. **`H-B4'''`**: `link_exe` < 0.2 s by trusting CAS-verified digests at materialization (needs review).
4. **verity warm `setup`** ~1.0 s → profile the remainder; `identity_probe` first-hit outlier.
