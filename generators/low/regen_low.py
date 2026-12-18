"""Regenerate LowFar.* certificate modules into a fresh output directory.

Thin driver around the unchanged original generators in this directory, which
use cwd-relative paths (inputs/, results/, lean/). For each leaf it builds a
private working directory, runs

  prepare_leaf.py -> generate_leaf.py -> generate_adapters.py -> generate_decomposition.py

exactly as the original per-band regeneration check did, then moves the emitted
Lean files to OUT/LowFar/... . `--cover` additionally runs generate_cover.py.

Usage:
  python regen_low.py --inputs DIR --out OUT [--work TMP] [--leaves B00L00 B04L03 ...] [--cover]
                      [--support-lean LEANROOT]

DIR is the archive folder holding historical17/ ... historical268/ (record.json,
raw_leaf*.json.gz, leaf*.rays.json). LEANROOT (optional) is a Lean source root
containing LeanBench/Sound.lean, LeanBench/SortedSound.lean,
Kuramoto/Far/Moments.lean, LeanFar/Cone.lean; generate_adapters.py only hashes
these files into its informational adapters-manifest.json and never copies
them into generated output. Without LEANROOT empty placeholders are used.
"""
from pathlib import Path
import argparse, json, os, shutil, subprocess, sys

H = Path(__file__).resolve().parent
SUPPORT = ['LeanBench/Sound.lean', 'LeanBench/SortedSound.lean',
           'Kuramoto/Far/Moments.lean', 'LeanFar/Cone.lean']


def run(script, *args, cwd):
    env = dict(os.environ, DECOMP_BATCH_SIZE='64', OPENBLAS_NUM_THREADS='1',
               OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    r = subprocess.run([sys.executable, '-B', str(H / script), *map(str, args)],
                       cwd=cwd, env=env, capture_output=True, text=True)
    if r.returncode:
        print(r.stdout[-4000:] + r.stderr[-4000:], flush=True)
        raise RuntimeError((script, r.returncode))
    return r.stdout


def workspace(W, inputs, selection, support):
    if W.exists():
        shutil.rmtree(W)
    for d in ['results', 'inputs', 'lean/LowFar']:
        (W / d).mkdir(parents=True, exist_ok=True)
    shutil.copy2(H / 'inputs/exact_audit.py', W / 'inputs/exact_audit.py')
    for b in selection['bands']:
        (W / 'inputs' / b['name']).symlink_to(Path(inputs).resolve() / b['name'], target_is_directory=True)
    for rel in SUPPORT:
        dest = W / 'lean' / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if support:
            shutil.copy2(Path(support) / rel, dest)
        else:
            dest.write_bytes(b'')


def harvest(W, out):
    n = 0
    for p in (W / 'lean/LowFar').rglob('*.lean'):
        dest = out / p.relative_to(W / 'lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(p), dest)
        n += 1
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--inputs', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--work', default=None)
    ap.add_argument('--leaves', nargs='*', default=None)
    ap.add_argument('--cover', action='store_true')
    ap.add_argument('--support-lean', default=None)
    a = ap.parse_args()
    S = json.loads((H / 'selection.json').read_text())
    out = Path(a.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    work = Path(a.work).resolve() if a.work else out.parent / (out.name + '-work')
    every = {l['id']: (b, l) for b in S['bands'] for l in b['leaves']}
    leaves = a.leaves if a.leaves is not None else list(every)
    if a.cover:
        W = work / 'cover'
        workspace(W, a.inputs, S, a.support_lean)
        (W / 'results/selection.json').write_text(json.dumps(S) + '\n')
        run('generate_cover.py', cwd=W)
        print('cover', harvest(W, out), 'modules', flush=True)
        shutil.rmtree(W)
    for ID in leaves:
        b, leaf = every[ID]
        one = dict(S, bands=[dict(b, leaves=[leaf])])
        W = work / ID
        workspace(W, a.inputs, one, a.support_lean)
        (W / 'results/selection.json').write_text(json.dumps(one) + '\n')
        R = W / 'results' / ID
        run('prepare_leaf.py', Path('inputs') / b['name'], leaf['record_index'], Path('results') / ID, cwd=W)
        run('generate_leaf.py', ID, cwd=W)
        run('generate_adapters.py', cwd=W)
        run('generate_decomposition.py', ID, cwd=W)
        print(ID, harvest(W, out), 'modules', flush=True)
        shutil.rmtree(W)


if __name__ == '__main__':
    main()
