"""CERTIFIED future-only unchanged finite transport predicates in proof blocks."""
from pathlib import Path
import hashlib,json,sys
from split_transport_checks import transform
H=Path(__file__).resolve().parent;ID=sys.argv[1];assert ID.startswith(('LowB01','LowB00'))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();D=H/'results/round6-transport-decision.json';d=json.loads(D.read_text())
assert d['accepted'] and d['queue_wait_exit']==0 and d['queue_wait_output']=='0'
assert d['postprocessor_sha256']==sha(H/'split_transport_checks.py')
p=H/'results'/ID/'transport-cache-manifest.json';M=json.loads(p.read_text());assert len(M['modules'])==1
row=M['modules'][0];source=H/'lean'/(row['module'].replace('.','/')+'.lean');assert sha(source)==row['sha256']
if M.get('round6_transport'):
 assert M['round6_transport']['pilot_decision_sha256']==sha(D)
 print('CERTIFIED retained exact future blocked transport source',ID,flush=True)
 raise SystemExit
assert not (H/'results/production'/('build-'+row['module']+'.json')).exists(), 'Refusing to alter attempted transport cache'
before=source.read_text();after,metadata=transform(before)
archive=H/'results'/ID/'before-round6-transport.lean.txt';assert not archive.exists() or archive.read_text()==before
archive.write_text(before);source.write_text(after);row.update(sha256=sha(source),bytes=source.stat().st_size)
M['round6_transport']=dict(label='CERTIFIED',scope='source proposal only; complete kernel/replay/audit still required',pilot_decision_sha256=sha(D),**metadata)
p.write_text(json.dumps(M,indent=2)+'\n')
prep=H/'results'/ID/'own-preparation.json'
if prep.exists():
 z=json.loads(prep.read_text());old=[r for r in z['modules'] if r['module']==row['module']];assert len(old)==1
 assert old[0]['sha256']==hashlib.sha256(before.encode()).hexdigest();old[0].update(row)
 prep.write_text(json.dumps(z,indent=2)+'\n')
print('CERTIFIED source-only exact transport check blocking',ID,metadata,flush=True)
