#!/usr/bin/env bash
set -euo pipefail

src=$(cd "$GITHUB_ACTION_PATH/../../.." && pwd)
repo=lfglabs-dev/turbo-lean
tmp=$(mktemp -d "$RUNNER_TEMP/install-cache-client.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$OUTPUT_DIR"
rm -f "$OUTPUT_DIR/turbo-lean" "$OUTPUT_DIR/digest"
cd "$tmp"

# Only accept a successful main-push build of the action's exact immutable revision.
# Short-lived artifacts may expire; the pinned action includes the same source.
artifact=""
if [[ "$RUNNER_OS/$RUNNER_ARCH" == Linux/X64 ]]; then
  run=$(gh api "repos/$repo/actions/workflows/ci.yml/runs?event=push&branch=main&head_sha=$REVISION&status=success&per_page=1" \
    --jq '.workflow_runs[0].id // empty' 2>/dev/null || true)
  if [[ -n "$run" ]]; then
    artifact=$(gh api "repos/$repo/actions/runs/$run/artifacts?name=build-core-x86_64" \
      --jq '.artifacts[] | select(.name == "build-core-x86_64" and (.expired | not)) | [.id,.digest] | @tsv' 2>/dev/null || true)
  fi
fi
if [[ -n "$artifact" ]]; then
  read -r artifact_id digest <<< "$artifact"
  [[ "$artifact_id" =~ ^[0-9]+$ && "$digest" =~ ^sha256:[0-9a-f]{64}$ ]]
  if gh api "repos/$repo/actions/artifacts/$artifact_id/zip" > build.zip; then
    echo "${digest#sha256:}  build.zip" | sha256sum -c -
    python3 - <<'PY'
import os, shutil, zipfile
from pathlib import Path
with zipfile.ZipFile("build.zip") as archive, archive.open("turbo-lean") as source:
    binary = Path(os.environ["OUTPUT_DIR"]) / "turbo-lean"
    with binary.open("wb") as target:
        shutil.copyfileobj(source, target)
    binary.chmod(0o755)
PY
    # Older Linux runners may have a different dynamic loader from the producer.
    if ! "$OUTPUT_DIR/turbo-lean" --version >/dev/null; then rm -f "$OUTPUT_DIR/turbo-lean"; fi
  fi
fi
unset GH_TOKEN
if [[ ! -x "$OUTPUT_DIR/turbo-lean" ]]; then
  export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
  export ELAN_TOOLCHAIN
  ELAN_TOOLCHAIN=$(tr -d '[:space:]' < "$src/lean/lean-toolchain")
  version=${ELAN_TOOLCHAIN#leanprover/lean4:v}
  [[ "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+([.-][A-Za-z0-9.-]+)?$ ]]
  # Consumer workflows may give TURBO_LEAN_BIN the path of their verifier,
  # whereas this revision's Rust build script interprets it as the Lean compiler.
  unset TURBO_LEAN_BIN LEAN_PATH LEAN_SYSROOT
  compiler=$(elan which lean 2>/dev/null || true)
  if [[ ! -x "$compiler" ]] && command -v lake >/dev/null && lean --version 2>/dev/null | grep -Fq "version $version,"; then
    prefix=$(lean --print-prefix)
    compiler="$prefix/bin/lean"
  fi
  if [[ ! -x "$compiler" ]]; then
    if command -v elan >/dev/null; then
      elan toolchain install "$ELAN_TOOLCHAIN"
      compiler=$(elan which lean)
    else
      case "$RUNNER_OS/$RUNNER_ARCH" in
        Linux/X64) platform=linux ;;
        Linux/ARM64) platform=linux_aarch64 ;;
        macOS/X64) platform=darwin ;;
        macOS/ARM64) platform=darwin_aarch64 ;;
        *) echo "Unsupported Lean cache client platform: $RUNNER_OS/$RUNNER_ARCH" >&2; exit 1 ;;
      esac
      asset="lean-$version-$platform.tar.zst"
      release="https://github.com/leanprover/lean4/releases/download/v$version"
      digest=$(curl -fsSL --retry 3 "https://api.github.com/repos/leanprover/lean4/releases/tags/v$version" |
        jq -er --arg asset "$asset" '.assets[] | select(.name == $asset) | .digest')
      [[ "$digest" =~ ^sha256:[0-9a-f]{64}$ ]]
      curl -fsSL --retry 3 "$release/$asset" -o toolchain.tar.zst
      if command -v sha256sum >/dev/null; then checksum=(sha256sum); else checksum=(shasum -a 256); fi
      echo "${digest#sha256:}  toolchain.tar.zst" | "${checksum[@]}" -c -
      mkdir toolchain
      tar xf toolchain.tar.zst --strip-components=1 -C toolchain
      compiler="$tmp/toolchain/bin/lean"
    fi
  fi
  export TURBO_LEAN_BIN="$compiler"
  export PATH="$(dirname "$compiler"):$PATH"
  "$compiler" --version | grep -F "version $version,"
  (cd "$src/lean" && LEAN_NUM_THREADS=2 lake build LeanSys)
  if ! command -v cargo >/dev/null; then
    case "$RUNNER_OS/$RUNNER_ARCH" in
      Linux/X64) host=x86_64-unknown-linux-gnu; digest=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c ;;
      Linux/ARM64) host=aarch64-unknown-linux-gnu; digest=e3853c5a252fca15252d07cb23a1bdd9377a8c6f3efa01531109281ae47f841c ;;
      macOS/X64) host=x86_64-apple-darwin; digest=9c331076f62b4d0edeae63d9d1c9442d5fe39b37b05025ec8d41c5ed35486496 ;;
      macOS/ARM64) host=aarch64-apple-darwin; digest=20ef5516c31b1ac2290084199ba77dbbcaa1406c45c1d978ca68558ef5964ef5 ;;
      *) echo "Unsupported Rust cache client platform: $RUNNER_OS/$RUNNER_ARCH" >&2; exit 1 ;;
    esac
    curl -fsSL --retry 3 "https://static.rust-lang.org/rustup/archive/1.28.2/$host/rustup-init" -o rustup-init
    if command -v sha256sum >/dev/null; then checksum=(sha256sum); else checksum=(shasum -a 256); fi
    echo "$digest  rustup-init" | "${checksum[@]}" -c -
    chmod +x rustup-init
    export CARGO_HOME="$tmp/cargo" RUSTUP_HOME="$tmp/rustup"
    ./rustup-init -y --no-modify-path --default-toolchain 1.94.1 --profile minimal
    export PATH="$CARGO_HOME/bin:$PATH"
  fi
  export CARGO_TARGET_DIR="$tmp/target"
  (cd "$src" && cargo build --release --locked --jobs 2 --bin turbo-lean)
  install -m 755 "$CARGO_TARGET_DIR/release/turbo-lean" "$OUTPUT_DIR/turbo-lean"
fi
cd "$OUTPUT_DIR"
if command -v sha256sum >/dev/null; then sha256sum turbo-lean > digest; else shasum -a 256 turbo-lean > digest; fi
