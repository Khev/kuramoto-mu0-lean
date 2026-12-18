"""CERTIFIED queued untrusted generation of all42 frozen HIGH physical instances."""
from pathlib import Path
import json,hashlib,subprocess,sys,time,concurrent.futures,os
import farpaths;H=farpaths.WORK;P=farpaths.WORK;O=H/'results';start=time.monotonic();env=os.environ.copy();env.update(PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1');workers=int(sys.argv[1]) if len(sys.argv)>1 else 2;S=json.loads((P/'results/selection.json').read_text())['bands'];ids=[l['id'] for b in S for l in b['leaves']];assert len(ids)==42
sig={f:hashlib.sha256((farpaths.CODE/f).read_bytes()).hexdigest() for f in ['generate_physical_coordinates.py','generate_physical_leaf.py','generate_transport_cache.py','physical_recipe_export.py']}
def run(args):
 r=subprocess.run([sys.executable,str(farpaths.CODE/args[0]),*args[1:]],cwd=H,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if r.returncode:raise RuntimeError(' '.join(args)+'\n'+r.stdout[-8000:])
 return r.stdout.strip()
def coord(ID):return ID,run(['generate_physical_coordinates.py',ID])
coords=O/'high-coordinate-manifest.json'
if not coords.exists():
 with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
  for ID,result in pool.map(coord,ids):print(result,flush=True)
 rows=[]
 for ID in ids:rows+=json.loads((O/ID/'physical-coordinate-manifest.json').read_text())['modules']
 coords.write_text(json.dumps(dict(label='CERTIFIED',scope='all42 HIGH typed coordinate proposals; no LOW duplication',generator_sha256=sig['generate_physical_coordinates.py'],modules=rows),indent=2)+'\n')
else:
 M=json.loads(coords.read_text());assert M['generator_sha256']==sig['generate_physical_coordinates.py']
 for r in M['modules']:assert hashlib.sha256((H/'lean'/(r['module'].replace('.','/')+'.lean')).read_bytes()).hexdigest()==r['sha256']
print('CERTIFIED all42 coordinate source manifest ready',flush=True)
(O/'preparation-state.json').write_text(json.dumps(dict(label='CERTIFIED',coordinate_sources_ready=True,leaf_sources_ready=False,elapsed=time.monotonic()-start),indent=2)+'\n')
I=json.loads((O/'round4-high-recipes.json').read_text())
guard=dict(leaves=len(I['leaves']),failures=sum(len(l['failures']) for l in I['leaves']),recorded_exporter=I['recipe_exporter_sha256'],current_exporter=sig['physical_recipe_export.py'])
print('CERTIFIED inventory guard',json.dumps(guard),flush=True)
assert guard['leaves']==42 and guard['failures']==0 and guard['recorded_exporter']==guard['current_exporter'],guard
def leaf(ID):
 a=run(['generate_transport_cache.py',ID]);e=env.copy();e['PHYSICAL_CACHES_FROM']='0';r=subprocess.run([sys.executable,str(farpaths.CODE/'generate_physical_leaf.py'),ID],cwd=H,env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if r.returncode:raise RuntimeError(ID+'\n'+r.stdout[-8000:])
 return ID,r.stdout.strip()
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
 for ID,result in pool.map(leaf,ids):print(result,flush=True)
rows=[]
for ID in ids:
 for fn in ['transport-cache-manifest.json','physical-lift-manifest.json']:rows+=json.loads((O/ID/fn).read_text())['modules']
(O/'high-lift-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='all42 frozen HIGH PhysicalLift proposals; cap programs remain distinct',generator_sha256=sig,modules=rows),indent=2)+'\n')
for f,h in sig.items():assert hashlib.sha256((farpaths.CODE/f).read_bytes()).hexdigest()==h,('Generator changed during production',f)
(O/'preparation-state.json').write_text(json.dumps(dict(label='CERTIFIED',coordinate_sources_ready=True,leaf_sources_ready=True,elapsed=time.monotonic()-start,coordinates=len(json.loads(coords.read_text())['modules']),leaf_modules=len(rows)),indent=2)+'\n')
print('CERTIFIED all42 physical source manifest ready',len(rows),flush=True)
