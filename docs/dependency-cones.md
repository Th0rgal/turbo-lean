# Dependency cones

A dependency cone holds the `.olean`s of one pinned dependency package (Mathlib, Batteries,
ProofWidgets, ...) that a trusted build kernel-replayed. It is published on `cas.lean.ci` with
the rest of the build, and any later build, trusted or untrusted, takes those files by BLAKE3
instead of replaying or rebuilding the dependency.

Without cones, a fresh trusted job replays every dependency `.olean` it imports (thousands of
Mathlib files), and the result stays in its throwaway store. An untrusted (pull request) job
never reuses Lake's dependency outputs at all, and refuses packages whose Lake recipes it cannot
run, such as ProofWidgets' `widgetJsAll`.

## Trust model

- **Producer.** Only a trusted build publishes cones: `turbo-lean cache push` on the default
  branch, with `[cache] dep_cones = true` or `--dep-cones`. It publishes a dependency module only
  when its package is a clean git-pinned checkout that does not precompile, its store holds
  kernel-replay or audit authority for the exact bytes, and the module's whole import closure is
  published too. Lake recipes such as `widgetJsAll` only ever run on the producer, through Lake.
- **Key.** A cone is keyed by `DEP_CONE_KEY_SCHEMA`, the Lean toolchain hash, the replay version,
  the package's manifest name and pinned revision, its `lakefile.lean` / `lakefile.toml` bytes,
  its own `lake-manifest.json` bytes, `[host_effects] trust`, and, for every package that
  manifest lists, its name and key. Recipe inputs (JS sources, lockfiles) are files of the pinned
  revision. Producer and consumer compute the key the same way in both trust domains.
- **Wire format.** Cone files are bundled per cone key into deterministic ~32 MiB (`TLCP` v1) zstd
  pack shards (`module = "DepConePack.s<idx>"`, `action_key = dep_cone_pack_entry_key(key, idx)`,
  `output_manifest_hash = key`, `rel_path = "thm:dep_cone_pack_v1/<idx>"`). Each shard carries the
  modules' `lib/lean/<Module>.{olean,ilean,olean.server,olean.private,ir,ir.sig,trace}` files and
  their Lake `.hash` sidecars, their `@[csimp]` observations, and their import-closure environment
  digests, reducing multi-thousand-module cone transfers from 40k+ HTTP requests to tens of parallel
  shard fetches. Consumers still accept legacy per-module cone manifest entries for backward
  compatibility. No server change is needed.
- **Consumer.** `cache pull` (or `[cache] auto_pull`) installs the cones whose key matches one of
  the project's packages into the store, after checking every file's BLAKE3. It records
  kernel-replay authority for a module only when its closure resolves entirely to cone files and
  has exactly the producer's environment digest; otherwise a build replays the module.
- **Provenance.** Cones pulled from a source the pull request cannot choose (`[cache]` read at a
  pinned `--base` revision, or `--dep-cones --repo --url`, and `--branch` when the working tree
  sets one) go to `<TURBO_LEAN_HOME>/dep-cones/pinned/`. A trusted pull configured by the working
  tree installs into `dep-cones/local/` and records no replay authority (a trusted build replays
  those modules once and records its own). Untrusted builds use only `pinned` cones; an untrusted
  pull never installs from the working tree's configuration. Cones are neither installed nor
  used while `TURBO_LEAN_PACK_TRUSTED_PUBKEY` requires signed trusted imports.
- **Use.** When a module DAG reaches a module an included cone holds, it copies the cone's files
  into the dependency's build directory unless they are already byte-identical there, checks that
  Lean's search path resolves the module to exactly that file, and takes the module as an
  external `.olean`. It never writes through a symlink inside the workspace. A cone module is
  never compiled, and is taken from Lake's build directory only with the cone's exact bytes (when
  an importer needs native code, which cones do not carry). A cone with a damaged file, or whose
  required cones are missing, is not used at all.

`TURBO_LEAN_NO_DEP_CONES=1` disables cones for a run. Keys bind `[host_effects] trust`, so the
pull and the build must read `turbo-lean.toml` from the same revision (`cache pull --base` and
`pr-verify --base` with the same `--base`); `ci-verify` without `--base` reads no policy and
therefore uses no cone.

## Setting up a project

`turbo-lean.toml`:

```toml
[cache]
repo = "OWNER/REPO"
url = "https://cas.lean.ci"
dep_cones = true
```

Trusted CI (default-branch pushes), after the trusted build in the same job and store:

```bash
turbo-lean --json cache push --project-dir .      # needs `permissions: id-token: write`
```

`cache push --scope` (a separate publishing job) publishes no cones: push from the build job.

Untrusted CI (pull requests), before the build, with a fresh `TURBO_LEAN_HOME`:

```bash
turbo-lean --json cache pull --project-dir . --trust-domain untrusted --base "$BASE_SHA"
turbo-lean --json pr-verify --base "$BASE_SHA" --project-dir . --mode untrusted
```

The pull reuses dependency files already present with the right bytes, so jobs that still run
`lake exe cache get` download less. Do not run code from the pull request (its `lakefile`,
`lake exe ...`) in the same job before turbo-lean, or start turbo-lean from a fresh store after
it: the store is what an untrusted run trusts.

## Signed replay-authority bundles

A cone carries files; a store that already has the dependency files (for example from
`lake exe cache get`) can instead take another store's kernel-replay authority for them:

```bash
# On a store that replayed the dependencies (signing key: 32-byte hex Ed25519 seed)
TURBO_LEAN_PACK_SIGNING_KEY=<hex> turbo-lean authority export --out auth.json --project-dir .
# On a fresh store (trust root: the matching 32-byte hex Ed25519 public key)
TURBO_LEAN_PACK_TRUSTED_PUBKEY=<hex> turbo-lean --json authority import auth.json --project-dir .
```

The bundle holds the replay rows and per-module audit rows whose local MAC verifies, as
`(module, replay digest, environment digest[, audit policy digest])` under a header binding the
Lean githash, the replay version and the verifier digest: embedded `ZygoteWorker` sources, replay /
scanner / authority-semantics versions and the Lean githash, so turbo-lean builds that differ only
in other Rust code share authority (local rows too). Export refuses to run without a
signing key; import refuses without a trust root, on any signature, canonical-form or header
mismatch. An entry becomes a local authority row only when the module resolves along the
project's Lean search path to an `.olean` with exactly that replay digest and its locally
recomputed transitive environment digest is the entry's; an audit entry also needs the module's
local audit policy digest (kernel policy plus pinned FFI allowances) to be the entry's. The rest
are counted (`digest_mismatch`, `env_mismatch`, `policy_mismatch`, `unresolved`) and replayed or
audited by the next build as usual.
