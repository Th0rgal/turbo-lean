#!/usr/bin/env bash
# Package and publish the prebuilt turbo-lean CLI (consumed by the root install.sh).
#   release_binary.sh package <binary> <arch> <os> <outdir>  -> turbo-lean-<arch>-<os>.tar.gz{,.sha256} + .commit
#   release_binary.sh gate <binary> <os>                      -> glibc gate only (what PRs run)
#   release_binary.sh publish <tag> <dir>                    -> rolling pre-release, never moves the tag backwards
# Env: GLIBC_MAX (default 2.34), COMMIT (default git HEAD), GH_TOKEN/GITHUB_REPOSITORY (publish).
set -euo pipefail

# macOS ships bsdtar and no sha256sum; the reproducible-archive flags below are GNU tar's (`gtar`, preinstalled on GitHub's macOS runners).
tar=tar; command -v gtar >/dev/null 2>&1 && tar=gtar
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

# glibc gate (linux only). The loader refuses a binary whose (non-weak) GLIBC_ version requirement is
# missing, and a requirement is only weak if the linker flagged it (vna_flags 0x2), which LLD does not
# do even for weak references, so read the version requirements, not the symbol table. Also fails on
# non-numeric requirements (GLIBC_ABI_DT_RELR needs 2.36; GLIBC_PRIVATE is tolerated) and on shared
# libraries outside the libc family.
gate() {
  local bin=$1 os=$2 max=${GLIBC_MAX:-2.34} bad v
  [[ "$os" == linux ]] || return 0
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
  local tag=$1 dir=$2 repo=${GITHUB_REPOSITORY:?} f name published status
  for f in "$dir"/turbo-lean-*.commit; do
    name=$(basename "$f" .commit)
    # Out-of-order main runs: keep the newest commit, so a slow older run cannot roll the asset back.
    published=$(gh release download "$tag" --repo "$repo" --pattern "$name.commit" --output - 2>/dev/null || true)
    if [[ "$published" =~ ^[0-9a-f]{40}$ ]]; then
      status=$(gh api "repos/$repo/compare/$published...$(<"$f")" --jq .status 2>/dev/null || echo unknown)
      if [[ "$status" == behind ]]; then echo "skip $name: release already has newer commit $published"; continue; fi
    fi
    gh release view "$tag" --repo "$repo" >/dev/null 2>&1 ||
      gh release create "$tag" --repo "$repo" --prerelease ${GITHUB_SHA:+--target "$GITHUB_SHA"} --title "turbo-lean prebuilt binaries" \
        --notes "Rolling prebuilt binaries from green main (install: install.sh at the repository root)." ||
      gh release view "$tag" --repo "$repo" >/dev/null # lost a create race
    # Tarball first, checksum last: a mid-upload reader fails the checksum rather than trusting a stale one.
    gh release upload "$tag" --repo "$repo" --clobber "$dir/$name.tar.gz" "$dir/$name.commit"
    gh release upload "$tag" --repo "$repo" --clobber "$dir/$name.tar.gz.sha256"
  done
}

case "${1:-}" in
  gate) shift; gate "$@" ;;
  package) shift; package "$@" ;;
  publish) shift; publish "$@" ;;
  *) echo "usage: $0 gate <binary> <os> | package <binary> <arch> <os> <outdir> | publish <tag> <dir>" >&2; exit 2 ;;
esac
