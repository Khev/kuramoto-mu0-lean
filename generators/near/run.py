"""Run one staged generator in a disposable run tree.

The original worker scripts write to paths relative to their working directory
(`lean/Kuramoto/...`) and read sibling inputs as `../<worker>/...`.  This wrapper
recreates that layout under OUT/run/ with symlinks to the staged scripts and
inputs, so the scripts run unchanged and every file they write lands under OUT.

usage: python run.py --out OUT --worker cx_leannear [--lean-src DIR]
                     [--lean-input MOD1,MOD2,...] [--frozen DIR] -- script.py [args...]

  --lean-src     a Lean source tree (e.g. the assembled tree) from which the
                 modules given with --lean-input are copied into the run tree
                 before the script starts (some emitters read existing Lean).
  --frozen       directory holding the hash-pinned frozen packets
                 (ax_g1b/frozen, ax_nearpert/frozen, ...); default ./frozen next
                 to this file.  Passed to ax_g1b/unified/core.py as UNIFIED_ROOT.
Generated Lean files end up in OUT/run/<worker>/lean/.
"""
import argparse, os, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def link_tree(src: Path, dst: Path):
    """Real directories, symlinked .py files, copied input files; a 'lean' subdirectory stays real and empty."""
    dst.mkdir(parents=True, exist_ok=True)
    for p in src.iterdir():
        q = dst / p.name
        if p.name in ('__pycache__',) or q.exists() or q.is_symlink():
            continue
        if p.is_dir():
            link_tree(p, q)
        elif p.suffix == '.py':
            q.symlink_to(p)
        else:  # inputs are copied, so a script that rewrites one cannot touch the staged copy
            shutil.copyfile(p, q)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--worker', required=True)
    ap.add_argument('--lean-src')
    ap.add_argument('--lean-input', default='', help='comma-separated module names')
    ap.add_argument('--frozen', default=str(HERE / 'frozen'))
    ap.add_argument('cmd', nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == '--' else a.cmd
    run = Path(a.out).resolve() / 'run'
    for w in HERE.iterdir():
        if w.is_dir() and not w.name.startswith(('.', '__')):
            link_tree(w, run / w.name)
    cwd = run / a.worker
    for sub in ('Near', 'Middle', 'Envelope'):
        (cwd / 'lean' / 'Kuramoto' / sub).mkdir(parents=True, exist_ok=True)
    for m in filter(None, a.lean_input.split(',')):
        rel = Path(*m.split('.')).with_suffix('.lean')
        dst = cwd / 'lean' / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if not dst.exists():
            shutil.copyfile(Path(a.lean_src) / rel, dst)
    env = dict(os.environ, UNIFIED_ROOT=str(Path(a.frozen).resolve()), PYTHONDONTWRITEBYTECODE='1',
               OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
    return subprocess.call([sys.executable, '-B', *cmd], cwd=cwd, env=env)


if __name__ == '__main__':
    sys.exit(main())
