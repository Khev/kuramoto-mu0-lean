"""Reproduce generated proof proposals in a private second output tree."""
import os,subprocess,json,hashlib,time,sys
from pathlib import Path
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
sys.dont_write_bytecode=True
st=time.monotonic();dest=Path('round4-regenerated/Kuramoto/Middle');dest.mkdir(parents=True,exist_ok=True)
os.environ['W14_GENERATED_ROOT']=str(dest);os.environ['W14_REUSE_ROOT']=str(dest)
import w14_exact_emit as raw
raw.out=dest/'W14RawBases';raw.out.mkdir(exist_ok=True)
for r in json.load(open('w14-exact-index.json')):raw.emit(r['name'],r['index'])
for script in ['w14_apply_reuse.py','w14_hom_emit.py','w14_members.py','make_w14_root.py','make_ready_w14.py']:
 subprocess.run([sys.executable,'-B',script],check=True)
if Path('lean/Kuramoto/Middle/ReadyCAPS.lean').exists():subprocess.run([sys.executable,'-B','make_ready_caps.py'],check=True)
import w14_polygon_emit as poly
poly.out=dest/'W14Polygons';poly.out.mkdir(exist_ok=True)
for i in range(16,38):poly.emit(i)
rows=[];bad=[]
for p in sorted(dest.rglob('*.lean')):
 q=Path('lean/Kuramoto/Middle')/p.relative_to(dest)
 good=q.exists() and q.read_bytes()==p.read_bytes()
 r=dict(path=str(q),regenerated=str(p),equal=good,sha256=hashlib.sha256(p.read_bytes()).hexdigest());rows.append(r)
 if not good:bad.append(r)
report=dict(status=0 if not bad else 1,seconds=time.monotonic()-st,files=len(rows),mismatches=bad,records=rows)
Path('round4-regeneration.json').write_text(json.dumps(report,indent=1)+'\n')
print('CERTIFIED exact regeneration',json.dumps({k:v for k,v in report.items() if k!='records'}),flush=True)
assert not bad
