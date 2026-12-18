#!/usr/bin/env python3
"""Compile the project module by module with `lean -o`, in import order.

Why not `lake build`?  It works, but for each of the ~119,000 modules Lake also
writes a C file and a `.setup.json` file (together about 14 MB per module, so
well over 1 TB).  This script writes only `.olean` and `.ilean` files, into the
same place Lake would (`.lake/build/lib/lean`), so `lake env lean Axioms.lean`
and `lake env leanchecker` work afterwards.

Usage (from the repository root, after `lake exe cache get`):

    python3 scripts/build.py                  # builds Final and FinalB
    python3 scripts/build.py -j 8 Kuramoto.Mu0  # any modules, 8 parallel jobs

A module is recompiled when its `.olean` is missing or when the SHA-256 of its
source or of any project dependency changed (recorded in .lake/build/stamps).
Modules whose import closure is large (default: more than 20,000 project
modules) are compiled alone, because importing them takes a lot of memory:
about 180 GB for Final and FinalB.  Each compile is logged, with wall time and
peak memory, to .lake/build/receipts.jsonl.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ROOTS = ["Kuramoto", "LeanBench", "LeanFar", "HighFar", "LowFar"]
SINGLE = ["Assembly", "Final", "FinalB"]
PROJECT = set(ROOTS + SINGLE)  # first name component of every project module
DEFAULT_FLAGS = "-DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3"
LAKEFILE_FLAGS = ("-Dpp.unicode.fun=true -DrelaxedAutoImplicit=false "
                  "-Dweak.linter.mathlibStandardSet=false -DmaxSynthPendingDepth=3")


def load_flags():
    """Lean options each module was compiled with in our build (manifest/modules.tsv)."""
    flags = {}
    tsv = ROOT / "manifest" / "modules.tsv"
    if tsv.exists():
        with open(tsv, encoding="utf-8") as f:
            next(f)
            for line in f:
                cols = line.rstrip("\n").split("\t")
                flags[cols[0]] = cols[6]
    return flags
OUT = ROOT / ".lake" / "build" / "lib" / "lean"
STAMPS = ROOT / ".lake" / "build" / "stamps"
LOGS = ROOT / ".lake" / "build" / "logs"
IMPORT = re.compile(r"^\s*import\s+(.+)$")


def module_path(m):
    return ROOT / (m.replace(".", "/") + ".lean")


def imports_of(path):
    """Imports of a Lean file: the `import` lines before the first command."""
    out, in_comment = [], 0
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if in_comment:
                in_comment += s.count("/-") - s.count("-/")
                continue
            if not s or s.startswith("--"):
                continue
            if s.startswith("/-"):
                in_comment = s.count("/-") - s.count("-/")
                continue
            mm = IMPORT.match(line)
            if not mm:
                break
            out += mm.group(1).split()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("targets", nargs="*", default=["Final", "FinalB"])
    ap.add_argument("-j", "--jobs", type=int, default=4)
    ap.add_argument("--heavy", type=int, default=20000,
                    help="compile modules with a closure above this many project modules alone")
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()

    # Import graph of the project modules needed for the targets.
    deps, todo = {}, list(a.targets)
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        p = module_path(m)
        if not p.exists():
            sys.exit(f"missing source for {m}: {p} (did you extract the archive?)")
        ds = [d for d in imports_of(p) if d.split(".")[0] in PROJECT]
        deps[m] = ds
        todo += ds
    order, seen = [], set()
    for m in deps:  # iterative post-order DFS
        stack = [(m, iter(deps[m]))]
        if m in seen:
            continue
        seen.add(m)
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                order.append(node); stack.pop()
            elif nxt not in seen:
                seen.add(nxt); stack.append((nxt, iter(deps[nxt])))
    closure = {}
    for m in order:
        c = set(deps[m])
        for d in deps[m]:
            c |= closure[d]
        closure[m] = c
    # Stamp = hash of own source and dependency stamps.
    stamp = {}
    for m in order:
        h = hashlib.sha256(module_path(m).read_bytes())
        for d in sorted(deps[m]):
            h.update(stamp[d].encode())
        stamp[m] = h.hexdigest()
    need = [m for m in order
            if not (OUT / (m.replace(".", "/") + ".olean")).exists()
            or not (STAMPS / m).exists() or (STAMPS / m).read_text() != stamp[m]]
    print(f"{len(order)} modules in closure, {len(need)} to compile", flush=True)
    if a.dry_run or not need:
        return
    env = dict(os.environ)
    if not env.get("LEAN_PATH"):  # normally empty: ask Lake for the package search path
        env["LEAN_PATH"] = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                          capture_output=True, text=True, check=True).stdout.strip()
    STAMPS.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    receipts = open(ROOT / ".lake" / "build" / "receipts.jsonl", "a")
    pending, done, running = set(need), set(order) - set(need), {}
    attempt, retried = {}, set()
    t0 = time.time()
    while pending or running:
        heavy_running = any(len(closure[m]) > a.heavy for m in running.values())
        ready = sorted((m for m in pending if all(d in done for d in deps[m])), key=order.index)
        for m in ready:
            if len(running) >= a.jobs or heavy_running:
                break
            is_heavy = len(closure[m]) > a.heavy
            if is_heavy and running:
                break
            olean = OUT / (m.replace(".", "/") + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            fl = attempt.get(m, FLAGS.get(m, DEFAULT_FLAGS))
            attempt[m] = fl
            cmd = ["lean", *fl.split(), str(module_path(m).relative_to(ROOT)), "-o", str(olean),
                   "-i", str(olean.with_suffix(".ilean"))]
            logf = LOGS / (m + ".log")
            with open(logf, "w") as lf:
                proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=lf, stderr=subprocess.STDOUT)
            running[proc.pid] = m
            running_procs[proc.pid] = (proc, time.time())
            pending.discard(m)
            heavy_running = is_heavy
        pid, status, ru = os.wait4(-1, 0)
        if pid not in running:
            continue
        m = running.pop(pid)
        proc, start = running_procs.pop(pid)
        log = (LOGS / (m + ".log")).read_text(errors="replace")
        rc = os.waitstatus_to_exitcode(status)
        rec = {"module": m, "rc": rc, "flags": attempt[m], "wall_s": round(time.time() - start, 1),
               "max_rss_gib": round(ru.ru_maxrss / 2**20, 2)}
        receipts.write(json.dumps(rec) + "\n"); receipts.flush()
        if "declaration uses 'sorry'" in log:
            print(log)
            sys.exit(f"FAILED {m}: uses sorry")
        if rc != 0:
            alt = LAKEFILE_FLAGS if attempt[m] == "" else ""
            if m not in retried:
                # The worker builds used different option sets; try the other one once.
                print(f"retrying {m} with options '{alt}'", flush=True)
                retried.add(m); attempt[m] = alt; pending.add(m)
                continue
            print(log)
            sys.exit(f"FAILED {m} (rc {rc})")
        (STAMPS / m).write_text(stamp[m])
        done.add(m)
        n = len(done) - (len(order) - len(need))
        if n % 500 == 0 or len(closure[m]) > a.heavy:
            print(f"[{n}/{len(need)}] {m} {rec['wall_s']} s, {rec['max_rss_gib']} GiB, "
                  f"elapsed {time.time() - t0:.0f} s", flush=True)
    print("all modules compiled", flush=True)


running_procs = {}
FLAGS = load_flags()

if __name__ == "__main__":
    main()
