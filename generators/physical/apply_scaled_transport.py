"""CERTIFIED proof-only postprocessor; never edits the active B04 source closure."""
from pathlib import Path
import json, re, hashlib, subprocess, sys, pickle, time
H=Path(__file__).resolve().parent
ID=sys.argv[1]
assert not ID.startswith(('LowB04','PL04')), 'Current B04 closure is immutable'
R=H/'results'/ID
M=json.loads((R/'physical-lift-manifest.json').read_text())
if M.get('scaled_transport'):
    for r in M['modules']:
        assert hashlib.sha256((H/'lean'/(r['module'].replace('.','/')+'.lean')).read_bytes()).hexdigest()==r['sha256']
    print('CERTIFIED retained scaled transport proposal',ID,flush=True)
    raise SystemExit
assert M['cached_from']==0,'Scaled transport uses the existing exact transport cache'
D=pickle.loads((R/'prepared.pkl').read_bytes()) if (R/'prepared.pkl').exists() else None
if D is None:
    from low_inputs import load
    D=load(ID)[3]
subprocess.run([sys.executable,'-B',str(H/'generate_scaled_cache.py'),ID],cwd=H,check=True)
NS='LeanFar.Frozen.'+ID
needle=f'CompiledGram.of_cached_transport (forwardTable coordinates.bindings) cachedTransport transport_eq_cache ({D["D"]}:ℚ)'
replacement=f'ScaledTransport.compiledGram (forwardTable coordinates.bindings) cachedTransport scaledCache transport_eq_cache ({D["D"]}:ℚ) scaled_cache_eq'
changed={};total=0
for r in M['modules']:
    if not r['module'].split('.')[-1].startswith('PhysicalGramBatch'):continue
    p=H/'lean'/(r['module'].replace('.','/')+'.lean');before=p.read_text()
    assert hashlib.sha256(p.read_bytes()).hexdigest()==r['sha256']
    count=before.count(needle);assert count>0,r['module']
    after='import '+NS+'.ScaledTransport\n'+before.replace(needle,replacement)
    # Removing only the extra import and alternative constructor recovers every
    # old recipe, data entry, target and all other proof text exactly.
    assert after.removeprefix('import '+NS+'.ScaledTransport\n').replace(replacement,needle)==before
    history=R/'unscaled-source-proposals';history.mkdir(exist_ok=True)
    old=history/(r['sha256']+'-'+p.name+'.txt')
    if not old.exists():old.write_text(before)
    p.write_text(after)
    r.update(imports=re.findall(r'^import\s+(\S+)',after,re.M),sha256=hashlib.sha256(after.encode()).hexdigest(),bytes=len(after.encode()))
    changed[r['module']]=r;total+=count
assert total==M['grams'],(ID,total,M['grams'])
frame=json.loads((R/'scaled-transport-manifest.json').read_text())['modules']
M['modules']=frame+M['modules'];M['scaled_transport']=dict(label='CERTIFIED',scope='proof-only source proposal; not accepted before full build/replay',grams=total,helper_sha256=hashlib.sha256((H/'lean/LeanFar/ScaledTransport.lean').read_bytes()).hexdigest())
(R/'physical-lift-manifest.json').write_text(json.dumps(M,indent=2)+'\n')
marker=R/'snapshot.json'
if marker.exists():
    snapshot=json.loads(marker.read_text())
    snapshot['modules']=frame+[changed.get(r['module'],r) for r in snapshot['modules']]
    snapshot['scaled_transport']=M['scaled_transport']
    tmp=marker.with_suffix('.tmp');tmp.write_text(json.dumps(snapshot,indent=2)+'\n');tmp.replace(marker)
print('CERTIFIED scaled transport proof-only proposals',ID,total,flush=True)
