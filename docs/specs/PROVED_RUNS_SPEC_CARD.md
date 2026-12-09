# Human Spec Card — `audit-spec --kernel --proved-runs`

## 1. Scope & Intent

`turbo-lean audit-spec --kernel --proved-runs` closes the **proved-vs-executed gap** in Lean 4 CI: proving a theorem about a pure specification `fooSpec` does not by itself guarantee that the compiled binary or C-ABI export actually runs verified code rather than an unverified `@[csimp]` replacement, `@[implemented_by]` override, `@[extern]` FFI binding, `unsafe` block, or disconnected `fooFast` / `fooLegacy` sibling implementation.

When `--proved-runs` is enabled, `turbo-lean` enforces four gates over fresh, tamper-checked `.olean` artifacts and **executes the formally verified Lean 4 decision procedure `TurboLean.ProvedRuns.verifyProvedRunsCertificate` in-process at runtime** (`certificate_verified: true` required for admission):
1. **Module-Wide Proof Soundness (`0 sorryAx` / `0 native_decide` / `0 trustCompiler`)**: Every declaration (public or `private`, `theorem` or `def`, reachable or unreachable from `main`) across all non-sysroot modules in the workspace import closure must be free of unwaiverable soundness bypasses (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `._native.{native_decide,bv_decide}.*`, `Lean.trustCompiler`), and any custom `axiom` declared or referenced by a theorem in an audited module requires a line-locked `TRUSTED.md` pin.
2. **In-Kernel Executable Reachability (`ZygoteWorker/ProvedRuns.lean` + `TurboLean.ProvedRuns`)**: Walks the compiled `.olean` `Environment` starting from executable and certificate entry roots (`main`, `@[export]`, and `certs/` modules; falling back to exported target module declarations for pure library targets) transitively across:
   - Kernel `ConstantInfo` `Expr` references (`type` and `value`), `_unsafe_rec` twins, and transitive `Lean.collectAxioms`,
   - Global and scoped `@[csimp]` replacement edges (`fromDecl -> toDecl` **and** equivalence theorem `thmDecl`, even when `fromDecl` is a toolchain constant hijacked into workspace code),
   - `@[implemented_by]` targets (exempting only Lean v4.36's structurally verified `ctorIdx._impl` derived pair), and
   - Compiled LCNF (`baseExt`, `monoExt`) and IR (`IR.declMapExt`, `IR.findEnvDecl`) call graphs (catching typeclass-dictionary and specialized `._at_.` calls).
3. **`twins` Anti-Legacy Lint (Universal Extensional Equivalence over Injective `provedRunsNodeId` Keys)**: Detects sibling implementation/legacy declarations (`*Legacy`, `*Fast`, `*Slow`, `*Impl`, `*Unverified`, `*V2`, `*_v2`, `*Old`, `*New`, `*Ref`, `*Spec`) in audited modules directly from the compiled `.olean` `Environment` (keyed by the prefix-free length-prefixed bijection `provedRunsNodeId : Name → String`, distinguishing `Name.num` vs `Name.str` and `A.B` vs `«A.B»`) that are not connected to their base counterpart by either an active `@[csimp]` rule or a pure standard-axiom (`0 sorryAx`, `0` custom axioms) universal extensional kernel equivalence theorem `∀ x₀ ... x_{k-1}, f x₀ ... x_{k-1} = g x₀ ... x_{k-1}` (or `Iff`), rejecting pointwise theorems (`f 0 = g 0`), vacuous/conditional hypotheses (`(h : False) → ...`, `(h : x = 0) → ...`), diagonalized arguments (`f x x = g x x`), and decoy namespace/`_private` shadows.
4. **Line-Locked `TRUSTED.md` Gate**: Rejects every reachable non-sysroot `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, or custom `axiom` boundary unless explicitly listed in `<project_root>/TRUSTED.md` (or `--trusted-manifest <path>`) with a non-shortened declaration identifier, positive 1-indexed `file:L<start>-L<end>` span covering the kernel's `declRangeExt` line (`declLine == 0` fails closed), and matching the live normalized line-slice BLAKE3 (or SHA-256) digest. Unwaiverable soundness bypasses (`sorryAx`, `native_decide`, `trustCompiler`, C symbol collisions, and user-forged `_private.*` declarations) are **never** admissible even if listed in `TRUSTED.md`.

---

## 2. Trusted Computing Base (TCB) & Verified Certificate Boundary

| Layer | Verified / Trusted Role | Checked / Unverified TCB Extraction |
| :--- | :--- | :--- |
| **Lean 4 `.olean` Closure & Extraction (TCB)** | Toolchain sysroot (`Init.*`, `Std.*`, `Lean.*`, verified by `realPath` inside `findSysroot/lib/lean`) | Rust verifies workspace `.trace`/`.hash` freshness, seals a `0o500` snapshot, parses `TRUSTED.md` + live disk slices, and `ZygoteWorker/ProvedRuns.lean` extracts `ProvedRunsEnv` + `reachableSet` from Lean's `Environment` extensions (replaying every non-sysroot module through `Kernel.Environment.replay`) |
| **Certificate Decision Gate (Formally Verified in Lean 4)** | `TurboLean.ProvedRuns.verifyProvedRunsCertificate` is compiled into `turbo-zygote` and **executed at runtime** on the extracted `(ProvedRunsEnv, List DiskSlice, List TrustedPin, reachableSet)` | Admission requires `certificate_verified == true` (`verifyProvedRunsCertificate = true`) AND zero Rust/Lean extraction or manifest parse errors |

---

## 3. Summit Formal Contract Surface (`lean/TurboLean/ProvedRuns.lean`)

All contract theorems are plain idiomatic Lean 4 (`0 sorryAx`, `0` custom axioms, `0 native_decide`, `0 trustCompiler`) audited in-kernel by `TurboLean.Proofs.AxiomAudit` (`39` theorems) and `audit-spec --policy strict-proofs`:

- **Inductive Reachability (`ExecReachable env c`)**: Least fixed point containing `env.entryRoots` and closed under `oneStepTargets env` (`csimpEdges ++ implByTarget ++ directDeps ++ lcnfIrDeps`).
- **Runtime Certificate Soundness (`verifyProvedRunsCertificate_sound`)**:
  $$\texttt{verifyProvedRunsCertificate}\;\mathit{env}\;\mathit{slices}\;\mathit{pins}\;\mathit{cert} = \texttt{true} \implies$$
  1. $\mathit{env}.\texttt{entryRoots} \neq []$,
  2. $\forall d \in \mathit{env}.\texttt{decls},\; d.\texttt{unwaiverable} = []$ (module-wide `0 sorryAx` / `0 native_decide` / `0 trustCompiler` across all declarations, reachable or unreachable),
  3. $\forall c,\; \texttt{ExecReachable}\;\mathit{env}\;c \implies \exists d,\; \texttt{lookupDecl}\;\mathit{env}.\texttt{decls}\;c = \texttt{some}\;d \land d.\texttt{unwaiverable} = [] \land (\forall k \in d.\texttt{trustBoundaries},\; \exists p \in \mathit{pins},\; \texttt{pinMatchesDecl}\;\mathit{slices}\;d\;k\;p = \texttt{true})$,
  4. $\forall p \in \mathit{pins},\; \texttt{pinFreshOnDisk}\;\mathit{slices}\;p = \texttt{true}$, and
  5. $\forall \mathit{tp} \in \mathit{env}.\texttt{twinPairs},\; \texttt{twinPairBridged}\;\mathit{env}\;\mathit{tp} = \texttt{true}$.
- **Line-Lock Drift Rejection (`pinMatchesDecl_rejects_line_or_hash_drift`)**: Any missing line (`0`), line shift outside `[pin.startLine, pin.endLine]`, or slice digest mutation forces `pinMatchesDecl = false`.

---

## 4. Two-Sided Mutant Kill Matrix

| Mutant | Injected Defect | Formal Kill Theorem (`ProvedRuns.lean`) | Rust E2E Integration Test (`tests/pillar2_proved_runs.rs`) |
| :--- | :--- | :--- | :--- |
| **M1 (`@[csimp]` hijack & unreachable `sorryAx`)** | Omitting `@[csimp]` edges or module-wide `unwaiverable` checks | `mutant_ignore_csimp_killed` | `proved_runs_rejects_direct_csimp_and_typeclass_impl_bypasses` |
| **M2 (LCNF / `@[implemented_by]` dictionary bypass)** | Omitting compiled LCNF/IR & `@[implemented_by]` edges | `mutant_ignore_lcnf_impl_killed` | `proved_runs_rejects_direct_csimp_and_typeclass_impl_bypasses` |
| **M3 (Unlocked `TRUSTED.md` waiver)** | Checking `(decl, kind, file)` without line range & slice BLAKE3 hash | `mutant_unlocked_pin_killed` | `proved_runs_trusted_md_enforces_line_lock_and_never_waives_sorry` |
| **M4 (Disconnected or pointwise/vacuous twin)** | Omitting `twinPairBridged` or accepting non-universal bridges | `mutant_ignore_twins_killed` | `proved_runs_twins_lint_rejects_disconnected_and_admits_bridged_pairs_cli_and_mcp` |

---

## 5. `TRUSTED.md` Table Schema

```markdown
| Decl | Kind | Location | Hash | Justification |
| :--- | :--- | :--- | :--- | :--- |
| `App.fastSha256` | `extern` | `App/FFI.lean:L12-L14` | `blake3:<64-hex>` | Constant-time C SHA-256 primitive |
```

- `Kind`: `extern` | `implemented_by` | `unsafe` | `partial` | `axiom`.
- `Location`: `<project-relative-posix-path>:L<start>-L<end>` (1-indexed inclusive; single-line `L<line>` is shorthand for `L<line>-L<line>`).
- `Hash`: `blake3:<64-hex>` (or `sha256:<64-hex>`) over the `\n`-joined lines `L<start>..=L<end>` (each line with `\r` stripped and a trailing `\n`).
