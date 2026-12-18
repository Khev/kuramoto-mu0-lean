#!/usr/bin/env bash
# Full check: sources match the manifest, no sorry / native_decide / axiom declarations,
# build, axioms of both theorems, kernel replay of Final and FinalB with leanchecker.
# Needs the generated modules in place (see BUILD.md) and ~180 GB of RAM for the last steps.
# JOBS=8 ./check.sh uses 8 parallel compiles (default 4). FULL_REPLAY=1 also replays the whole
# closure from an empty environment with `leanchecker --fresh` (very slow).
# `leanchecker M` replays the declarations of M (and of every module whose name starts with M)
# against M's imports; do not pass a folder name such as Kuramoto, which starts one replay per module at once.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. sources match manifest/SHA256SUMS"
sha256sum --quiet -c manifest/SHA256SUMS
echo "all $(wc -l < manifest/SHA256SUMS) Lean sources match"

echo "== 2. forbidden keywords"
if grep -rlE --include='*.lean' '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]|implemented_by|@\[extern' \
     Kuramoto LeanBench LeanFar HighFar LowFar Assembly.lean Final.lean FinalB.lean; then
  echo "FAIL: forbidden keyword in the files above"; exit 1
fi
echo "none found"

echo "== 3. build"
python3 scripts/build.py -j "${JOBS:-4}" Final FinalB

echo "== 4. statements and axioms"
out=$(lake env lean Axioms.lean); echo "$out"
n=$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' || true)
m=$(grep -c '^#print axioms' Axioms.lean)
[ "$n" = "$m" ] || { echo "FAIL: unexpected axioms"; exit 1; }

echo "== 5. kernel replay"
for mod in Final FinalB; do
  lake env leanchecker "$mod" || { echo "FAIL: leanchecker $mod"; exit 1; }
  echo "leanchecker $mod: ok"
done
if [ "${FULL_REPLAY:-0}" = 1 ]; then
  # Replays every constant of the closure (Mathlib included) into an empty environment.
  # Not run by the authors on this project; expect many hours.
  lake env leanchecker --fresh FinalB || { echo "FAIL: leanchecker --fresh FinalB"; exit 1; }
  echo "leanchecker --fresh FinalB: ok"
fi
echo "ALL CHECKS PASSED"
