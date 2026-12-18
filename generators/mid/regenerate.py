"""Release driver: regenerate the generated Lean modules of the M6 middle trees.

All generator scripts in scripts/ are the original worker scripts, run unchanged
(see README.md for the single edited line). They use paths relative to the
current directory, so this driver copies the small inputs into the output
directory, changes into it and runs the scripts there, in the same order and
with the same arguments as the worker's own reproduction drivers
(m6_reproduce_round4.py, edge13_reproduce_round4.py, emit_m6_rational.py).

Usage (from anywhere):
  python -B regenerate.py --out OUTDIR                      # everything (core1 alone is ~10 GB of Lean)
  python -B regenerate.py --out OUTDIR --rational           # M6RationalBases + M6RationalBank only
  python -B regenerate.py --out OUTDIR --part core1 --cells 0,17   # geometry, F-primitives, root and MergedC0/MergedC17
  python -B regenerate.py --out OUTDIR --edge13 --sources --roots
"""
import argparse, os, runpy, shutil, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE / 'scripts'
UNIFIED = HERE / 'vendor' / 'ax_g1b' / 'unified'   # vendored exact-arithmetic library (pins -> vendor/ax_heavyW2/frozen/M6)
INPUTS = HERE / 'inputs'


def run(name, args):
    path = SCRIPTS / name
    if not path.exists():
        sys.exit(f'{name} is not part of this bundle')
    sys.argv = [name] + list(args)
    t = time.monotonic()
    runpy.run_path(str(path), run_name='__main__')
    print(f'[regenerate] {name} {" ".join(args)} done in {time.monotonic()-t:.1f}s', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True, help='work/output directory (created); Lean files land in OUT/lean/Kuramoto/Middle')
    ap.add_argument('--rational', action='store_true', help='emit the full M6 rational raw bank')
    ap.add_argument('--part', action='append', choices=['core1', 'core2', 'edge12'], default=[],
                    help='emit geometry, primitives, cells and root of an M6 fragment (repeatable)')
    ap.add_argument('--cells', default='all', help="comma-separated cell indices for --part, or 'all'")
    ap.add_argument('--edge13', action='store_true', help='emit the M6Edge13 (edge1C) fragment')
    ap.add_argument('--sources', action='store_true', help='emit M6Sources.F*')
    ap.add_argument('--roots', action='store_true', help='emit M6Complete and M6Primary')
    a = ap.parse_args()
    everything = not (a.rational or a.part or a.edge13 or a.sources or a.roots)
    if everything:
        a.rational = a.edge13 = a.sources = a.roots = True
        a.part = ['core2', 'edge12', 'core1']

    sys.dont_write_bytecode = True
    sys.set_int_max_str_digits(0)
    out = Path(a.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if INPUTS.exists():
        shutil.copytree(INPUTS, out, dirs_exist_ok=True)
    (out / 'lean/Kuramoto/Middle').mkdir(parents=True, exist_ok=True)
    os.chdir(out)
    # The scripts insert '../ax_g1b/unified' (relative to the worker directory) into sys.path;
    # here the vendored copy is put on the path instead and the scripts' own entry is inert.
    sys.path[:0] = [str(UNIFIED), str(SCRIPTS)]

    bank = Path('lean/Kuramoto/Middle/M6RationalBank.lean')
    if a.rational or ((a.part or a.edge13) and not bank.exists()):
        # Cell emission reads the emitted M6RationalBases/B*Data.lean; edge13 reads m6-rational-stats.json.
        run('emit_m6_rational.py', [])
    if a.edge13:
        for script, args in [('emit_m6_fragment_round4.py', ['edge13', '--width']),
                             ('split_fragment_proxies_round4.py', ['edge13']),
                             ('emit_fragment_geometry_round4.py', ['edge13']),
                             ('merge_fragment_cells_round4.py', ['edge13'])]:
            run(script, args)
    for part in a.part:
        cells = ['--all'] if a.cells == 'all' else [c for c in a.cells.split(',') if c]
        run('prepare_core_geometry_round4.py', [part])
        run('emit_core_geometry_round4.py', [part])
        run('prepare_core_low_round4.py', [part])
        run('emit_low_core_cells_round4.py', [part, '--primitives'] + cells)
        run('merge_low_cells_round4.py', [part] + ([] if a.cells == 'all' else cells))
        run('emit_low_root_round4.py', [part])
    if a.sources:
        run('make_m6_sources.py', [])
    if a.roots:
        run('complete_m6_roots_round4.py', [])
        run('emit_m6_primary_round4.py', [])


if __name__ == '__main__':
    main()
