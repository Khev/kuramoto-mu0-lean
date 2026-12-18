"""CERTIFIED proof-only Int/Nat cast normalization; no numerical changes."""
from pathlib import Path
import json, hashlib, re, time

H = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
before = '  identity := by\n    intro v\n    calc\n'
after = '  identity := by\n    intro v\n    norm_num only [Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat]\n    calc\n'
registry = json.loads((H/'results/low-projection-registry.json').read_text())['projections']
archive = H/'results/pre-cast-normalization'
archive.mkdir(exist_ok=True)
changed = {}
records = []
for ID in registry:
    module = 'LeanFar.Frozen.'+ID+'.DualProjection'
    p = H/'lean'/(module.replace('.','/')+'.lean')
    old = p.read_text()
    if after in old:
        continue
    assert old.count(before) == 1, ID
    # No previous accepted LOW projection is rewritten.
    assert not (H/'lean/.lake/build/lib/lean'/(module.replace('.','/')+'.olean')).exists(), ID
    new = old.replace(before, after)
    assert new.replace(after, before) == old
    (archive/(ID+'.lean')).write_text(old)
    p.write_text(new)
    row = dict(module=module, imports=re.findall(r'^import\s+(\S+)',new,re.M),
               sha256=sha(new.encode()), bytes=len(new.encode()))
    changed[module] = row
    records.append(dict(module=module, old_sha256=sha(old.encode()), new_sha256=row['sha256'],
                        nonproof_source_byte_identical=True))
generator = H/'generate_low_dual_projection.py'
text = generator.read_text()
if after not in text:
    assert text.count(before) == 1
    (archive/'generate_low_dual_projection.py').write_text(text)
    generator.write_text(text.replace(before, after))
updated = []
for p in (H/'results').rglob('*.json'):
    if any(x in p.parts for x in ['pre-cast-normalization','pre-exterior-cache-proposals','superseded-proposals']):
        continue
    try:
        data = json.loads(p.read_text())
    except (ValueError,OSError):
        continue
    if not isinstance(data,dict) or not isinstance(data.get('modules'),list):
        continue
    if any(isinstance(r,dict) and 'phase' in r for r in data['modules']):
        continue
    hit = False
    for row in data['modules']:
        if isinstance(row,dict) and row.get('module') in changed:
            row.update(changed[row['module']]); hit = True
    if hit:
        data['cast_normalization_script_sha256'] = sha(Path(__file__).read_bytes())
        p.write_text(json.dumps(data,indent=2)+'\n')
        updated.append(str(p.relative_to(H)))
receipt = dict(label='CERTIFIED', scope='proof-only proposals; build/replay still required',
               time=time.strftime('%F %T'), rows=records, updated_manifests=updated,
               generator_sha256=sha(generator.read_bytes()))
(H/'results/cast-normalization.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('CERTIFIED',len(records),'proof-only source changes;',len(updated),'manifests updated')
