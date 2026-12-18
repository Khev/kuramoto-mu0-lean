"""Regenerate generated modules of the `physical` tree into a fresh output directory.

The original generators locate their inputs relative to their own directory, in
the worker layout  <root>/cx_leanfar2/physical/{*.py,results,lean}  and
<root>/cx_leanfar2/low/{results,inputs}.  This driver rebuilds that layout in a
private work directory for every job, copies the staged scripts and recorded
state files into it, runs the original generator chain, and moves the emitted
Lean files to OUT/.  Nothing outside --work/--out is written.

Jobs
  --leaves LowB04L01 ...   frozen LOW physical lifts (LeanFar.Frozen.LowBxxLyy.*,
                           LeanFar.Frozen.LowProofs.PackedSymCache.*)
  --caps PL00C00S00 ...    cap projection packets (HighFar.Caps.PLxx*, LeanFar.Frozen.PLxx*)
  --assembly               LeanFar.Low.*, LeanFar.LowConcrete.*, LeanFar.LowFrozenCaps.*
  --certgen NAME ...       Kuramoto.Far certificates (see certgen/README section)

Inputs
  --low-inputs DIR    archive folder with historical17 ... historical268 (shared with generators/low)
  --cap-inputs DIR    archive folder with the five cap records 17_100_24_125 ... 67_250_3_10
  --lean-root DIR     released Lean source root (read only): supplies the shared exterior-form
                      cache modules, LeanFar/ScaledTransport.lean and the frozen seed raw-catalog
                      modules referenced by state/local-raw-plan.json
  --extra-lean DIR    small extra Lean sources not in the release (RawSeedAll seeds)
"""
from pathlib import Path
import argparse, json, os, re, shutil, subprocess, sys

H = Path(__file__).resolve().parent
LOWGEN = H.parent / 'low'
PY = sys.executable


def run(cwd, script, *args, env=None):
    e = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
             MKL_NUM_THREADS='1', LEAN_NUM_THREADS='1', REGEN_SOURCE_ONLY='1')
    e.update(env or {})
    r = subprocess.run([PY, '-B', script, *map(str, args)], cwd=cwd, env=e, capture_output=True, text=True)
    if r.returncode:
        print(r.stdout[-3000:] + r.stderr[-3000:], flush=True)
        raise RuntimeError((script, args, r.returncode))
    return r.stdout


def copy_lean(root, modules, dest, extra=None):
    for m in modules:
        rel = m.replace('.', '/') + '.lean'
        src = Path(root) / rel
        if not src.exists() and extra:
            src = Path(extra) / rel
        d = dest / rel
        if d.exists() or d.is_symlink():
            continue
        d.parent.mkdir(parents=True, exist_ok=True)
        d.symlink_to(src.resolve())


class Sandbox:
    def __init__(self, base, a):
        if base.exists():
            shutil.rmtree(base)
        self.a = a
        self.P = base / 'cx_leanfar2' / 'physical'
        self.L = base / 'cx_leanfar2' / 'low'
        for d in [self.P / 'results', self.P / 'inputs', self.P / 'lean' / 'LeanFar', self.L / 'results', self.L / 'inputs',
                  self.L / 'lean' / 'LeanFar']:
            d.mkdir(parents=True, exist_ok=True)
        for p in H.glob('*.py'):
            if p.name != Path(__file__).name:
                shutil.copy2(p, self.P / p.name)
        shutil.copy2(H / 'inputs/exact_audit.py', self.P / 'inputs/exact_audit.py')
        shutil.copytree(H / 'state', self.P / 'results', dirs_exist_ok=True)
        for p in LOWGEN.glob('*.py'):
            shutil.copy2(p, self.L / p.name)
        shutil.copy2(LOWGEN / 'inputs/exact_audit.py', self.L / 'inputs/exact_audit.py')
        S = json.loads((LOWGEN / 'selection.json').read_text())
        lowin = Path(a.low_inputs).resolve()
        for b in S['bands']:
            b['source'] = str(lowin / b['name'])
            (self.L / 'inputs' / b['name']).symlink_to(lowin / b['name'], target_is_directory=True)
        (self.L / 'results/selection.json').write_text(json.dumps(S, indent=2) + '\n')
        self.S = S
        reg = json.loads((H / 'templates/low-registry.json').read_text())
        for k, v in reg['leaves'].items():
            v['record'] = str(lowin / v['record'])
            v['prepared'] = str(self.L / 'results' / k[3:] / 'prepared.pkl')
        (self.P / 'results/low-registry.json').write_text(json.dumps(reg, indent=2) + '\n')
        preg = json.loads((H / 'templates/low-projection-registry.json').read_text())
        if a.cap_inputs:
            for v in preg['projections'].values():
                v['record'] = str(Path(a.cap_inputs).resolve() / v['record'])
        (self.P / 'results/low-projection-registry.json').write_text(json.dumps(preg, indent=2) + '\n')
        # Shared, already accepted exterior-form caches (sources only) and the scaled-transport helper.
        adoption = json.loads((self.P / 'results/exterior-shared-adoption.json').read_text())
        copy_lean(a.lean_root, [r['module'] for r in adoption['audited_rows']] + ['LeanFar.ScaledTransport', 'LeanFar.RawGramReuse'], self.P / 'lean')

    def prepare_low(self, ID):
        b, l = next((b, l) for b in self.S['bands'] for l in b['leaves'] if l['id'] == ID)
        run(self.L, 'prepare_leaf.py', Path('inputs') / b['name'], l['record_index'], Path('results') / ID)

    def hide(self, *names):
        for n in names:
            p = self.P / 'results' / n
            if p.exists():
                p.rename(p.with_name(n + '.hidden'))

    def unhide(self):
        for p in (self.P / 'results').glob('*.hidden'):
            p.rename(p.with_name(p.name[:-len('.hidden')]))

    def exterior(self, prelit):
        run(self.P, 'scan_exterior.py')
        scan = json.loads((self.P / 'results/exterior-local-scan.json').read_text())
        ready = json.loads((self.P / 'results/exterior-shared-registry.json').read_text())['entries']
        if prelit:
            # Original first application (2026-12-12 10:06, adopt_exterior.py): registry of
            # the then-present sources, pre-literal postprocessor; then the literal pass.
            reg = dict(label='CERTIFIED', entries=ready, occurrences=[r for r in scan['occurrences'] if r['cache'] in ready],
                       missing=scan['missing'])
            (self.P / 'results/exterior-cache-registry.json').write_text(json.dumps(reg, indent=2) + '\n')
            run(self.P, 'apply_exterior_caches_prelit.py', '--low')
        run(self.P, 'apply_low_exterior.py')

    def seeds(self):
        plan = json.loads((self.P / 'results/local-raw-plan.json').read_text())
        mods = sorted(set(plan['source_inputs']) | {c['import_module'] for c in plan['classes'].values()})
        copy_lean(self.a.lean_root, mods, self.P / 'lean', self.a.extra_lean)

    def harvest(self, out, subdirs):
        n = 0
        for sub in subdirs:
            d = self.P / 'lean' / sub
            if not d.exists():
                continue
            for p in d.rglob('*.lean'):
                if p.is_symlink():
                    continue
                dest = out / p.relative_to(self.P / 'lean')
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(str(p), dest)
                n += 1
        return n


def low_leaf(a, ID, out, work):
    sb = Sandbox(work / ID, a)
    sb.prepare_low(ID[3:])
    (sb.P / 'results' / ID).mkdir()
    for s in ['inventory_low.py', 'generate_physical_coordinates.py', 'generate_low_cache.py']:
        run(sb.P, s, ID)
    # Original dispatcher; later postprocessors are applied below in their historical order.
    sb.hide('exterior-shared-adoption.json', 'local-raw-adoption.json', 'round6-reuse-decision.json')
    run(sb.P, 'generate_low_physical.py', ID, env=dict(PHYSICAL_CACHES_FROM='0'))
    sb.unhide()
    sb.exterior(prelit=ID.startswith('LowB04'))
    sb.seeds()
    run(sb.P, 'apply_local_raw.py', ID, env=dict(REGEN_LOCAL_RAW_RECORDS=str(sb.P / 'results/local-raw-application-initial.json')))
    if ID.startswith(('LowB00', 'LowB01')):
        # The split reads the leaf's arithmetic P*Data targets (LowFar tree, regenerable by ../low).
        d = sb.P / 'lean' / 'LowFar'
        d.mkdir(exist_ok=True)
        (d / ID[3:]).symlink_to((Path(a.lean_root) / 'LowFar' / ID[3:]).resolve(), target_is_directory=True)
        run(sb.P, 'split_physical_grams.py', ID)
    n = sb.harvest(out, ['LeanFar/Frozen/' + ID, 'LeanFar/Frozen/LowProofs/PackedSymCache'])
    shutil.rmtree(work / ID)
    return n


def caps(a, out, work):
    """All 30 cap projection packets in one sandbox (the cap raw alias pass reads all of them)."""
    sb = Sandbox(work / 'caps', a)
    registry = json.loads((sb.P / 'results/low-projection-registry.json').read_text())['projections']
    env = dict(PHYSICAL_CACHES_FROM='0')
    for ID, z in registry.items():
        run(sb.P, 'prepare_projection.py', Path(z['record']).parent, z['index'], Path('results') / ID)
        for s in ['inventory_low_projection.py', 'generate_projection_arithmetic.py', 'generate_projection_adapter.py',
                  'generate_projection_decomposition.py', 'generate_low_projection_coordinates.py',
                  'generate_low_projection_cache.py', 'generate_low_projection_physical.py',
                  'generate_projection_objective.py', 'generate_low_dual_projection.py']:
            run(sb.P, s, ID, env=env)
    # Historical order of the proof-only postprocessors: scaled transport (2026-12-12 09:46,
    # prepare_scaled_caps.py, bands 0-3), exterior caches (10:06 pre-literal, 10:23 literal),
    # cast normalization (10:59; already folded into generate_low_dual_projection.py), cap raw aliases (14:51).
    for ID, z in registry.items():
        if z['band'] != 4:
            run(sb.P, 'apply_scaled_transport.py', ID)
    sb.exterior(prelit=True)
    rows = json.loads((sb.P / 'results/cap-raw-anchor-inputs.json').read_text())['regional_rows']
    copy_lean(a.lean_root, [r['module'] for r in rows], sb.P / 'lean', a.extra_lean)
    run(sb.P, 'apply_cap_raw.py')
    n = sb.harvest(out, ['HighFar/Caps'] + ['LeanFar/Frozen/' + ID for ID in registry])
    shutil.rmtree(work / 'caps')
    return n


def assembly(a, out, work):
    """LeanFar.Low.*, LeanFar.LowFrozenCaps.*, LeanFar.LowConcrete.*"""
    sb = Sandbox(work / 'assembly', a)
    run(sb.L, 'generate_physical_adapters.py')
    dest = sb.P / 'lean/LeanFar/Low'
    dest.mkdir(parents=True, exist_ok=True)
    for p in (sb.L / 'lean/LeanFar/Low').glob('*.lean'):
        shutil.copy2(p, dest / p.name)           # setup_low.py copy into the physical project
    for b in [0, 1]:                              # adopt_structural.py: helper import for B00/B01 only
        path = dest / f'B{b:02d}.lean'
        text = path.read_text()
        assert 'import LeanFar.FastBinding' not in text
        path.write_text('import LeanFar.FastBinding\n' + text)
    ob = json.loads((H / 'templates/low-cap-obligations.json').read_text())
    for band in ob['bands']:
        for c in band['component_chains']:
            c['record'] = str(Path(a.cap_inputs).resolve() / c['record'])
    (sb.P / 'results/low-cap-obligations.json').write_text(json.dumps(ob, indent=2) + '\n')
    run(sb.P, 'generate_low_cap_programs.py')
    run(sb.P, 'generate_low_assembly.py')
    n = sb.harvest(out, ['LeanFar/Low', 'LeanFar/LowFrozenCaps', 'LeanFar/LowConcrete'])
    shutil.rmtree(work / 'assembly')
    return n


HISTORICAL_NO_HEARTBEATS = {'LeafA', 'LeafB', 'CapR1Cert'}


def certgen(a, names, out, work):
    """Kuramoto.Far certificates from the cached SDP solutions certgen/runs/*.pkl (no SDP solve).

    certgen/commands.txt holds the exact original command lines (also printed in each file header).
    CapR1Cert is the LeafB2 output with its namespace renamed LeafB2 -> CapR1Cert.
    """
    C = H / 'certgen'
    cmds = {l.split()[0]: l.split() for l in (C / 'commands.txt').read_text().splitlines() if l.strip()}
    W = work / 'certgen'
    if W.exists():
        shutil.rmtree(W)
    W.mkdir(parents=True)
    for f in ['certgen.py', 'fsdp.py']:
        shutil.copy2(C / f, W / f)
    (W / 'runs').mkdir()
    for p in (C / 'runs').glob('*.pkl'):
        shutil.copy2(p, W / 'runs' / p.name)
    env = dict(FAR_CHECKER_LEAN=str(Path(a.lean_root).resolve() / 'Kuramoto/Far/Checker.lean'))
    dest = out / 'Kuramoto/Far'
    dest.mkdir(parents=True, exist_ok=True)
    n = 0
    for name in names:
        source = 'LeafB2' if name == 'CapR1Cert' else name
        run(W, 'certgen.py', *cmds[source], env=env)
        for p in (W / 'lean_out').glob('*.lean'):
            text = p.read_text()
            target = p.name
            if name == 'CapR1Cert':
                text = text.replace('Kuramoto.Far.LeafB2', 'Kuramoto.Far.CapR1Cert')
                target = 'CapR1Cert.lean'
            if name in HISTORICAL_NO_HEARTBEATS:
                # These three were written (2026-12-10) before certgen.py added this header line.
                text = text.replace('set_option maxHeartbeats 4000000\n', '', 1)
            (dest / target).write_text(text)
            p.unlink()
            n += 1
    shutil.rmtree(W)
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--low-inputs', required=True)
    ap.add_argument('--cap-inputs', default=str(H / 'inputs/caps'))
    ap.add_argument('--lean-root', required=True)
    ap.add_argument('--extra-lean', default=str(H / 'extra_lean'))
    ap.add_argument('--out', required=True)
    ap.add_argument('--work')
    ap.add_argument('--leaves', nargs='*', default=[])
    ap.add_argument('--caps', action='store_true')
    ap.add_argument('--assembly', action='store_true')
    ap.add_argument('--certgen', nargs='*', default=[])
    a = ap.parse_args()
    out = Path(a.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    work = Path(a.work).resolve() if a.work else out.parent / (out.name + '-work')
    if a.certgen:
        print('certgen', certgen(a, a.certgen, out, work), 'modules', flush=True)
    if a.assembly:
        print('assembly', assembly(a, out, work), 'modules', flush=True)
    if a.caps:
        print('caps', caps(a, out, work), 'modules', flush=True)
    for ID in a.leaves:
        print(ID, low_leaf(a, ID, out, work), 'modules', flush=True)


if __name__ == '__main__':
    main()
