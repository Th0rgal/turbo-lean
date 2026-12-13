#!/usr/bin/env bash
# Package and publish the prebuilt turbo-lean CLI (consumed by the root install.sh).
#   release_binary.sh package <binary> <arch> <os> <outdir>  -> turbo-lean-<arch>-<os>.tar.gz{,.sha256} + .commit
#   release_binary.sh gate <binary> <os>                      -> Linux compatibility gate (what PRs run)
#   release_binary.sh publish <tag> <dir>                    -> rolling pre-release, never moves the tag backwards
# Env: GLIBC_MAX (default 2.34), COMMIT (default git HEAD), GH_TOKEN/GITHUB_REPOSITORY (publish).
set -euo pipefail

# macOS ships bsdtar and no sha256sum; the reproducible-archive flags below are GNU tar's (`gtar`, preinstalled on GitHub's macOS runners).
tar=tar; command -v gtar >/dev/null 2>&1 && tar=gtar
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

# Verify the release archive itself before executing elan-init.
install_elan() {
  local target digest
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) target=x86_64-unknown-linux-gnu; digest=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
    Linux-aarch64) target=aarch64-unknown-linux-gnu; digest=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
    Darwin-arm64) target=aarch64-apple-darwin; digest=168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6 ;;
    *) echo "unsupported elan host" >&2; return 1 ;;
  esac
  stage=$(mktemp -d)
  trap 'rm -rf "$stage"' EXIT
  cd "$stage"
  curl --retry 5 --retry-all-errors -fsSL "https://github.com/leanprover/elan/releases/download/v4.5.0/elan-$target.tar.gz" -o elan.tar.gz
  echo "$digest  elan.tar.gz" | sha256 -c -
  "$tar" -xzf elan.tar.gz elan-init
  ELAN_HOME="$HOME/.elan" ./elan-init -y --default-toolchain none --no-modify-path
}

# glibc gate (linux only). The loader refuses a binary whose (non-weak) GLIBC_ version requirement is
# missing, and a requirement is only weak if the linker flagged it (vna_flags 0x2), which LLD does not
# do even for weak references, so read the version requirements, not the symbol table. Also fails on
# non-numeric requirements (GLIBC_ABI_DT_RELR needs 2.36; GLIBC_PRIVATE is tolerated) and on shared
# libraries outside the libc family.
gate() {
  local bin=$1 os=$2 max=${GLIBC_MAX:-2.34} bad v
  [[ "$os" == linux ]] || return 0
  bad=$(nm -D --defined-only "$bin" | awk '$NF ~ /^pidfd_(spawnp|getpid)(@|$)/ { print $NF }')
  [[ -z "$bad" ]] || { echo "unexpected dynamic export: $bad" >&2; return 1; }
  bad=$(objdump -p "$bin" | awk '
    $1 == "NEEDED" && $2 !~ /^(libgcc_s\.so\.1|libm\.so\.6|libc\.so\.6|ld-linux[^ ]*\.so\.[0-9]+)$/ { print "unexpected library " $2 }
    $4 ~ /^GLIBC_/ && $4 != "GLIBC_PRIVATE" && $4 !~ /^GLIBC_[0-9.]+$/ { print "non-numeric " $4 }
    $4 ~ /^GLIBC_[0-9.]+$/ && $2 != "0x02" { sub(/GLIBC_/, "", $4); print "version " $4 }' |
    while read -r kind v; do
      [[ "$kind" != version ]] && { echo "$kind $v"; continue; }
      [[ "$(printf '%s\n%s\n' "$max" "$v" | sort -V | tail -1)" == "$max" ]] || echo "GLIBC_$v newer than GLIBC_$max"
    done)
  [[ -z "$bad" ]] || { echo "glibc gate: binary will not load on older distros:" >&2; echo "$bad" >&2; return 1; }
}

package() {
  local bin=$1 arch=$2 os=$3 out=$4 name
  name="turbo-lean-$arch-$os"
  gate "$bin" "$os"
  [[ "$tar" == gtar || "$(uname -s)" != Darwin ]] || { echo "release_binary.sh: macOS bsdtar lacks --owner/--mtime; install GNU tar (brew install gnu-tar)" >&2; return 1; }
  mkdir -p "$out"
  stage=$(mktemp -d)
  trap 'rm -rf "${stage:-}"' EXIT
  install -m 755 "$bin" "$stage/turbo-lean"
  "$tar" --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - -C "$stage" turbo-lean | gzip -9n > "$out/$name.tar.gz"
  (cd "$out" && sha256 "$name.tar.gz" > "$name.tar.gz.sha256")
  echo "${COMMIT:-$(git rev-parse HEAD)}" > "$out/$name.commit"
  ls -l "$out/$name".*
}

publish() {
  local tag=$1 dir=$2 repo=${GITHUB_REPOSITORY:?} f name published status response release asset candidate
  # Only an explicit HTTP 404 permits creating the release. Re-read after a create race.
  if ! response=$(gh api --include "repos/$repo/releases/tags/$tag"); then
    [[ "$response" =~ ^HTTP/[^[:space:]]+[[:space:]]404([[:space:]]|$) ]] || return 1
    gh release create "$tag" --repo "$repo" --prerelease ${GITHUB_SHA:+--target "$GITHUB_SHA"} --title "turbo-lean prebuilt binaries" \
      --notes "Rolling prebuilt binaries from green main (install: install.sh at the repository root)." ||
      gh release view "$tag" --repo "$repo" >/dev/null
  fi
  release=$(gh api "repos/$repo/releases/tags/$tag")
  for f in "$dir"/turbo-lean-*.commit; do
    name=$(basename "$f" .commit)
    candidate=$(<"$f")
    [[ "$candidate" =~ ^[0-9a-f]{40}$ ]] || { echo "invalid commit for $name" >&2; return 1; }
    # A successful listing can establish absence. Once listed, even a download 404 is fatal.
    asset=$(jq -er --arg name "$name.commit" '
      .assets | if type != "array" then error("missing asset list") else
        map(select(.name == $name)) | if length == 0 then "absent" else .[0].id end end' <<<"$release")
    if [[ "$asset" != absent ]]; then
      [[ "$asset" =~ ^[0-9]+$ ]] || return 1
      published=$(gh api -H 'Accept: application/octet-stream' "repos/$repo/releases/assets/$asset")
      [[ "$published" =~ ^[0-9a-f]{40}$ ]] || { echo "invalid published commit for $name" >&2; return 1; }
      status=$(gh api "repos/$repo/compare/$published...$candidate" --jq .status)
      case "$status" in
        ahead) ;;
        identical|behind) echo "skip $name: candidate is $status"; continue ;;
        *) echo "refusing to publish $name: comparison ${status:-unknown}" >&2; return 1 ;;
      esac
    fi
    # Tarball first, checksum last: a mid-upload reader fails the checksum rather than trusting a stale one.
    gh release upload "$tag" --repo "$repo" --clobber "$dir/$name.tar.gz" "$dir/$name.commit"
    gh release upload "$tag" --repo "$repo" --clobber "$dir/$name.tar.gz.sha256"
  done
}

case "${1:-}" in
  install-elan) install_elan ;;
  gate) shift; gate "$@" ;;
  package) shift; package "$@" ;;
  publish) shift; publish "$@" ;;
  *) echo "usage: $0 install-elan | gate <binary> <os> | package <binary> <arch> <os> <outdir> | publish <tag> <dir>" >&2; exit 2 ;;
esac
