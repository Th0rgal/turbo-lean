# Human Spec Card — `audit-spec --kernel --proved-runs`

## 1. Scope & Intent

`turbo-lean audit-spec --kernel --proved-runs` closes the **proved-vs-executed gap** in Lean 4 CI: proving a theorem about a pure specification `fooSpec` does not by itself guarantee that the compiled binary or C-ABI export actually runs verified code rather than an unverified `@[csimp]` replacement, `@[implemented_by]` override, `@[extern]` FFI binding, `unsafe` block, or disconnected `fooFast` / `fooLegacy` sibling implementation.

When `--proved-runs` is enabled, `turbo-lean` enforces three orthogonal gates over fresh, tamper-checked `.olean` artifacts:
1. **In-Kernel Executable Reachability (`ProvedRuns.lean`)**: Walks the compiled `.olean` `Environment` starting from executable and certificate entry roots (`main`, `@[export]`, and `certs/` modules; falling back to exported target module declarations for pure library targets) transitively across:
   - Kernel `ConstantInfo` `Expr` references (`type` and `value`) and transitive `Lean.collectAxioms`,
   - Global and scoped `@[csimp]` replacement edges (`fromDecl -> toDecl` **and** equivalence theorem `thmDecl`, even when `fromDecl` is a toolchain constant hijacked into workspace code),
   - `@[implemented_by]` targets (exempting only Lean v4.36's structurally verified `ctorIdx._impl` derived pair), and
   - Compiled LCNF (`baseExt`, `monoExt`) and IR (`IR.declMapExt`) call graphs (catching typeclass-dictionary and specialized `._at_.` calls).
2. **`twins` Anti-Legacy Lint**: Detects sibling implementation/legacy declarations (`*Legacy`, `*Fast`, `*Slow`, `*Impl`, `*Unverified`, `*V2`, `*_v2`, `*Old`, `*New`, `*Ref`, `*Spec`) in audited modules that are not connected to their base counterpart by either an active `@[csimp]` rule or a `0 sorryAx` in-kernel `Eq` / `Iff` equivalence theorem.
3. **Line-Locked `TRUSTED.md` Gate**: Rejects every reachable non-sysroot `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, or custom `axiom` declaration unless explicitly listed in `<project_root>/TRUSTED.md` (or `--trusted-manifest <path>`) with an exact `file:L<start>-L<end>` span covering the kernel's `declRangeExt` line and matching the live normalized line-slice BLAKE3 (or SHA-256) digest. Unwaiverable soundness bypasses (`sorryAx`, `Lean.ofReduceBool`/`ofReduceNat`, `Lean.trustCompiler`, and C symbol collisions) are **never** admissible even if listed in `TRUSTED.md`.

---

## 2. Trusted Computing Base (TCB) & Trust Boundaries

| Boundary | Trusted / Verified | Untrusted / Checked Fail-Closed |
| :--- | :--- | :--- |
| **Lean 4 `.olean` Closure** | Toolchain sysroot (`Init.*`, `Std.*`, `Lean.*`, verified by resolved `realPath` inside `findSysroot/lib/lean`) | All workspace and non-sysroot package `.olean`s (checked for Lake `.trace`/`.hash` freshness, imported with `loadExts := false` inside a `0o500` sealed snapshot, and hydrated purely from persistent `.olean` data) |
| **Unwaiverable Soundness Axioms** | Standard mathematical axioms `{propext, Quot.sound, Classical.choice}` | `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `._native.{native_decide,bv_decide}.*`, and C `@[export]`/`@[extern]` symbol collisions (unconditionally rejected) |
| **Audited Runtime / FFI Surface** | Line-locked `TRUSTED.md` pins matching `(Decl, Kind, rel_path:L<start>-L<end>, blake3:<hex>)` | Unlisted `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, or custom `axiom` declarations; 1-line shifts; content edits; stale `TRUSTED.md` rows; path-traversal locations |

---

## 3. Summit Formal Contract Surface (`lean/TurboLean/ProvedRuns.lean`)

All contract theorems are plain idiomatic Lean 4 (`0 sorryAx`, `0` custom axioms, `0 native_decide`, `0 trustCompiler`) audited in-kernel by `TurboLean.Proofs.AxiomAudit` and `audit-spec --policy strict-proofs`:

- **Inductive Reachability (`ExecReachable env c`)**: Least fixed point containing `env.entryRoots` and closed under `oneStepTargets env` (`csimpEdges ++ implByTarget ++ directDeps ++ lcnfIrDeps`).
- **Certificate Soundness (`verifyProvedRunsCertificate_sound`)**:
  $$\texttt{verifyProvedRunsCertificate}\;\mathit{env}\;\mathit{slices}\;\mathit{pins}\;\mathit{cert} = \texttt{true} \implies$$
  1. $\mathit{env}.\texttt{entryRoots} \neq []$,
  2. $\forall c,\; \texttt{ExecReachable}\;\mathit{env}\;c \implies \exists d,\; \texttt{lookupDecl}\;\mathit{env}.\texttt{decls}\;c = \texttt{some}\;d \land d.\texttt{unwaiverable} = [] \land (\forall k,\; d.\texttt{trustBoundary} = \texttt{some}\;k \implies \exists p \in \mathit{pins},\; \texttt{pinMatchesDecl}\;\mathit{slices}\;d\;k\;p = \texttt{true})$,
  3. $\forall p \in \mathit{pins},\; \texttt{pinFreshOnDisk}\;\mathit{slices}\;p = \texttt{true}$, and
  4. $\forall \mathit{tp} \in \mathit{env}.\texttt{twinPairs},\; \texttt{twinPairBridged}\;\mathit{env}\;\mathit{tp} = \texttt{true}$.
- **Line-Lock Drift Rejection (`pinMatchesDecl_rejects_line_or_hash_drift`)**: Any line shift outside `[pin.startLine, pin.endLine]` or slice digest mutation forces `pinMatchesDecl = false`.

---

## 4. Two-Sided Mutant Kill Matrix

| Mutant | Injected Defect | Formal Kill Theorem (`ProvedRuns.lean`) | Rust E2E Integration Test (`tests/pillar2_proved_runs.rs`) |
| :--- | :--- | :--- | :--- |
| **M1 (`@[csimp]` hijack)** | Omitting `@[csimp]` replacement & proof edges from reachability | `mutant_ignore_csimp_killed` | `proved_runs_rejects_direct_csimp_and_typeclass_impl_bypasses` |
| **M2 (LCNF / `@[implemented_by]` dictionary bypass)** | Omitting compiled LCNF/IR & `@[implemented_by]` edges | `mutant_ignore_lcnf_impl_killed` | `proved_runs_rejects_direct_csimp_and_typeclass_impl_bypasses` |
| **M3 (Unlocked `TRUSTED.md` waiver)** | Checking `(decl, kind, file)` without line range & slice BLAKE3 hash | `mutant_unlocked_pin_killed` | `proved_runs_trusted_md_enforces_line_lock_and_never_waives_sorry` |
| **M4 (Disconnected legacy/fast twin)** | Omitting `twinPairBridged` equivalence check | `mutant_ignore_twins_killed` | `proved_runs_twins_lint_rejects_disconnected_and_admits_bridged_pairs` |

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
