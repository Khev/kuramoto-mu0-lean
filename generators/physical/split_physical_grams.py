"""CERTIFIED original full predicates via exact shared source-row symmetry.

Only use after the same-data split pilot has passed every acceptance gate.
The old batch remains as a re-export, preserving all public constant names.
"""
from pathlib import Path
import hashlib, json, re, sys
from split_scaled_balanced import transform
from make_packed_symmetry_cache import ensure_cache

H = Path(__file__).resolve().parent
R = H / 'lean'
ID = sys.argv[1]
assert ID.startswith(('LowB01', 'LowB00')), 'Only future LOW bands are in scope'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
dry = '--dry-run' in sys.argv
mp = H / 'results' / ID / 'physical-lift-manifest.json'
M = json.loads(mp.read_text())
if not dry:
    decision = json.loads((H / 'results/round6-reuse-decision.json').read_text())
    assert decision['accepted'] and decision['queue_wait_output'] == '0'
    assert decision['exact_checks_preserved']
    assert decision['row_helper_sha256'] == sha(H / 'split_scaled_balanced.py')
    assert decision['cache_generator_sha256'] == sha(H / 'make_packed_symmetry_cache.py')
if M.get('round6_split'):
    assert M['round6_split']['method'] == 'packed-symmetry-balanced-upper'
    assert M['round6_split']['pilot_decision_sha256'] == sha(H / 'results/round6-reuse-decision.json')
    for r in M['modules']:
        assert sha(R / (r['module'].replace('.', '/') + '.lean')) == r['sha256']
    print('CERTIFIED retained split source proposal', ID)
    raise SystemExit

changes = []
added = []
row_proofs = []
namespace = 'Kuramoto.Mu0.LeanFar.Frozen.' + ID
targets = {}
arithmetic = 'LowFar.' + ID.removeprefix('Low')
for p in (R / arithmetic.replace('.', '/')).glob('P*Data.lean'):
    for name in re.findall(r'^noncomputable def (G\d+H\d+)\b', p.read_text(), re.M):
        assert name not in targets
        targets[name] = arithmetic + '.' + p.stem
raw_plan = json.loads((H / 'results/local-raw-plan.json').read_text())
raw_modules = {}
for c in raw_plan['classes'].values():
    raw_modules.setdefault(c['import_module'], []).extend(c[k] for k in ['recipe_ref', 'data_ref', 'raw_ref'])

def narrow_imports(header, chunk):
    """Import the existing target definitions directly, without unused proofs.

    The H constants themselves retain their original names and bodies.
    """
    selected = set()
    for name in set(re.findall(re.escape(arithmetic) + r'\.(G\d+H\d+)\b', chunk)):
        selected.add(targets[name])
    assert selected, 'No exact arithmetic target definitions found'
    removed = []
    for m in re.findall(r'^import\s+(\S+)', header, re.M):
        if re.fullmatch(re.escape(arithmetic) + r'\.DecompBatch\d+', m):
            removed.append(m)
        elif m in raw_modules and not any(ref in chunk for ref in raw_modules[m]):
            removed.append(m)
    narrowed = header
    for m in removed:
        narrowed = narrowed.replace('import ' + m + '\n', '')
    narrowed = ''.join('import ' + m + '\n' for m in sorted(selected)) + narrowed
    return narrowed
for row in M['modules']:
    m = row['module']
    if not m.split('.')[-1].startswith('PhysicalGramBatch'):
        continue
    p = R / (m.replace('.', '/') + '.lean')
    before = p.read_text()
    assert sha(p) == row['sha256']
    receipt = H / 'results/production' / ('build-' + m + '.json')
    assert not receipt.exists(), ('Refusing to modify attempted module', m)
    header, body = before.split('-- CERTIFIED frozen family:', 1)
    ending = '\nend ' + namespace + '\n'
    assert body.endswith(ending)
    body = ('-- CERTIFIED frozen family:' + body).removesuffix(ending)
    chunks = re.split(r'(?=-- CERTIFIED frozen family:)', body)[1:]
    assert ''.join(chunks) == body
    heavy = []
    for chunk in chunks:
        n = re.search(r'FrozenGram\.(?:of_reused_check\s+\S+|of_cached_reader) rawTable box (\d+) ', chunk)
        if n and int(n[1]) >= 64:
            g = re.search(r'^noncomputable def (gram\d+) :', chunk, re.M)[1]
            heavy.append((g, chunk, int(n[1])))
    if not heavy:
        continue
    rest = body
    imports = []
    for g, chunk, dimension in heavy:
        part = 'LeanFar.Frozen.' + ID + '.PhysicalGramPart' + g.removeprefix('gram')
        target = R / (part.replace('.', '/') + '.lean')
        if dry:
            source_ref = re.search(r'FrozenGram.of_reused_check (\S+) rawTable box (\d+) ', chunk)
            assert source_ref and int(source_ref[2]) == dimension
            source_ref = source_ref[1].removeprefix('_root_.')
            key = 'K' + hashlib.sha256(source_ref.encode()).hexdigest()[:20]
            cache = dict(module='LeanFar.Frozen.LowProofs.PackedSymCache.' + key)
            symmetry_ref = 'Kuramoto.Mu0.' + cache['module'] + '.symmetric'
        else:
            symmetry_ref, cache = ensure_cache(H, chunk)
        rewritten, proof_info = transform(chunk, dimension, symmetry_ref)
        source = 'import ' + cache['module'] + '\n' + narrow_imports(header, chunk) + rewritten + ending
        row_proofs.append(proof_info)
        assert not target.exists() or target.read_text() == source
        newrow = dict(module=part, imports=re.findall(r'^import\s+(\S+)', source, re.M), kind='original-full-predicate-via-exact-raw-symmetry',
                      sha256=hashlib.sha256(source.encode()).hexdigest(), bytes=len(source.encode()))
        added.append((target, source, newrow))
        imports.append(part)
        assert rest.count(chunk) == 1
        rest = rest.replace(chunk, '')
    # Check a structural inverse: every original chunk survives byte-for-byte.
    originals = {g: c for g, c, _ in heavy}
    reconstructed = ''.join(originals.get(re.search(r'^noncomputable def (gram\d+) :', c, re.M)[1], c)
                            for c in chunks)
    assert reconstructed == body
    after = ''.join('import ' + n + '\n' for n in imports) + header + rest + ending
    changes.append((p, before, after, row))

if not dry:
    for p, before, after, row in changes:
        archive = H / 'results' / ID / 'before-round6-split' / p.name
        archive.parent.mkdir(exist_ok=True)
        assert not archive.exists() or archive.read_text() == before
        archive.write_text(before)
        p.write_text(after)
        row.update(imports=re.findall(r'^import\s+(\S+)', after, re.M), sha256=sha(p), bytes=p.stat().st_size)
    for p, source, row in added:
        p.write_text(source)
    M['modules'] = [r for _, _, r in added] + M['modules']
    M['round6_split'] = dict(label='CERTIFIED', scope='original full coefficient predicate; full band replay/audit required',
                            method='packed-symmetry-balanced-upper',
                            batches=len(changes), new_modules=len(added),
                            pilot_decision_sha256=sha(H / 'results/round6-reuse-decision.json'),
                            row_proof_helper_sha256=sha(H / 'split_scaled_balanced.py'),
                            cache_generator_sha256=sha(H / 'make_packed_symmetry_cache.py'),
                            row_proofs=row_proofs, exact_chunk_reconstruction=True)
    mp.write_text(json.dumps(M, indent=2) + '\n')
    prep = H / 'results' / ID / 'own-preparation.json'
    assert not prep.exists(), 'Split must run during initial future source preparation'
print('CERTIFIED', 'dry run' if dry else 'source-only split', ID,
      len(changes), 'batches;', len(added), 'independent Gram modules; original checks preserved')
