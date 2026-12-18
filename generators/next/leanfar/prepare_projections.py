"""CERTIFIED queued generation of the108 frozen affine-projection proposals."""
from pathlib import Path
import sys,os,json,subprocess,concurrent.futures,time
import farpaths;H=farpaths.WORK;zs=json.loads((H/'results/projection-registry.json').read_text())['projections'];workers=int(sys.argv[1]) if len(sys.argv)>1 else 2;ids=sys.argv[2:] or list(zs)
env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PHYSICAL_CACHES_FROM='0');O=H/'results/projection-preparation';O.mkdir(exist_ok=True)
def run(ID):
 z=zs[ID];R=H/'results'/ID;R.mkdir(exist_ok=True);log=O/(ID+'.log');start=time.monotonic()
 commands=[['prepare_projection.py',str(farpaths.archive(z['record']).parent),str(z['index']),str(R)],['inventory_projection.py',ID],['generate_projection_arithmetic.py',ID],['generate_projection_adapter.py',ID],['generate_projection_decomposition.py',ID],['generate_projection_coordinates.py',ID],['generate_projection_cache.py',ID],['generate_projection_physical.py',ID],['generate_projection_objective.py',ID],['generate_dual_projection.py',ID]]
 with log.open('w') as f:
  for args in commands:
   r=subprocess.run([sys.executable,str(farpaths.CODE/args[0]),*args[1:]],cwd=H,env=env,stdout=f,stderr=subprocess.STDOUT)
   if r.returncode:print(ID,args[0],'FAILED',r.returncode,flush=True);return dict(id=ID,rc=r.returncode,stage=args[0])
 print(ID,'prepared',time.monotonic()-start,flush=True);return dict(id=ID,rc=0,wall=time.monotonic()-start)
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:rows=list(pool.map(run,ids))
(O/'summary.json').write_text(json.dumps(dict(label='CERTIFIED',scope='source proposals only; no Lean acceptance',rows=rows),indent=2)+'\n')
if any(z['rc'] for z in rows):sys.exit(1)
modules=[]
for ID in ids:
 for file in ['generation.json','adapter-manifest.json','decomposition-manifest.json','physical-coordinate-manifest.json','transport-cache-manifest.json','physical-lift-manifest.json','objective-manifest.json','dual-projection-manifest.json']:modules+=json.loads((H/'results'/ID/file).read_text())['modules']
(H/'results/projection-preparation-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='generated actual frozen affine packets and physical lift proposals',projections=ids,modules=modules),indent=2)+'\n');print(len(ids),len(modules),'modules',flush=True)
