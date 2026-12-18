#!/usr/bin/env bash
# Verify and unpack the archive tarballs into this repository, then check every Lean source.
#   scripts/unpack_archive.sh DIR     (DIR holds the downloaded *.tar.zst files and SHA256SUMS)
# Needs zstd and GNU tar. Uses about 37 GB of disk (35.4 GB of Lean, 1.3 GB of generator inputs).
# The certificates tarball is skipped: it holds the paper's certificate data for its Python checkers.
set -euo pipefail
dir=$(cd "$1" && pwd)
repo=$(cd "$(dirname "$0")/.." && pwd)
(cd "$dir" && sha256sum -c --ignore-missing SHA256SUMS)
for t in "$dir"/kuramoto-mu0-lean-*.tar.zst; do
  case "$t" in *-certificates.tar.zst) continue ;; esac   # paper data, not needed for the Lean build
  echo "unpacking $(basename "$t")"
  zstd -d --long=27 -q -c "$t" | tar -x -C "$repo"
done
cd "$repo"
sha256sum --quiet -c manifest/SHA256SUMS
echo "all $(wc -l < manifest/SHA256SUMS) Lean sources present and identical to the manifest"
