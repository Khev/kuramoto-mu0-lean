#!/usr/bin/env python3
"""Compare regenerated Lean files with the released ones, by SHA-256.

    python3 scripts/compare_regenerated.py OUT

OUT is the output folder of a generator driver; its Lean files sit at their module
paths (OUT/LowFar/B00L03/P000Data.lean, ...).  Every such file is looked up in
manifest/SHA256SUMS.  Exit status 0 means every file was found and identical.
"""
import hashlib, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
pins = {}
for line in (root / "manifest" / "SHA256SUMS").read_text().splitlines():
    h, name = line.split(maxsplit=1)
    pins[name] = h
out = Path(sys.argv[1])
same, diff, unknown = 0, [], []
for p in sorted(out.rglob("*.lean")):
    rel = p.relative_to(out).as_posix()
    if rel not in pins:
        unknown.append(rel)
    elif hashlib.sha256(p.read_bytes()).hexdigest() == pins[rel]:
        same += 1
    else:
        diff.append(rel)
for r in diff:
    print("DIFFERENT", r)
for r in unknown:
    print("NOT IN MANIFEST", r)
print(f"{same} identical, {len(diff)} different, {len(unknown)} not in the manifest")
sys.exit(0 if not diff and not unknown and same else 1)
