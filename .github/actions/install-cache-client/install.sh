#!/usr/bin/env bash
set -euo pipefail

src=$(cd "$GITHUB_ACTION_PATH/../../.." && pwd)
repo=Th0rgal/turbo-lean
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
  elan toolchain install "$ELAN_TOOLCHAIN"
  (cd "$src/lean" && LEAN_NUM_THREADS=2 lake build LeanSys)
  export CARGO_TARGET_DIR="$tmp/target"
  (cd "$src" && cargo build --release --locked --jobs 2 --bin turbo-lean)
  install -m 755 "$CARGO_TARGET_DIR/release/turbo-lean" "$OUTPUT_DIR/turbo-lean"
fi
cd "$OUTPUT_DIR"
if command -v sha256sum >/dev/null; then sha256sum turbo-lean > digest; else shasum -a 256 turbo-lean > digest; fi
