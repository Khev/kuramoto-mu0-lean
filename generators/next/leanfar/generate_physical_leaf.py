"""CERTIFIED untrusted frozen PhysicalLift exporter. All acceptance is in Lean.
Source provenance, selected row maps, raw readers and compiler clearings are explicit.
"""
from pathlib import Path
import shutil
import json,gzip,pickle,hashlib,sys,os
sys.dont_write_bytecode=True
from physical_recipe_export import *
import farpaths;H=farpaths.WORK;P=farpaths.WORK;ID=sys.argv[1] if len(sys.argv)>1 else 'B11L00';limit=int(sys.argv[2]) if len(sys.argv)>2 else None
b,l=next((b,l) for b in json.loads((P/'results/selection.json').read_text())['bands'] for l in b['leaves'] if l['id']==ID);folder=farpaths.archive(b['source']);record=json.loads((folder/'record.json').read_text());assert hashlib.sha256((folder/'record.json').read_bytes()).hexdigest()==b['record_sha256'];leaf=record['leaves'][l['record_index']];blob=gzip.decompress((folder/leaf['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==leaf['raw_sha256'];raw=json.loads(blob);D=pickle.loads((P/'results'/ID/'prepared.pkl').read_bytes());inventory=next(x for x in json.loads((H/'results/round4-inventory.json').read_text())['leaves'] if x['id']==ID)
CACHE_FROM=int(os.environ.get('PHYSICAL_CACHES_FROM','1000000'));USE_CACHE=CACHE_FROM<1000000;GRAM_BATCH=int(os.environ.get('PHYSICAL_GRAM_BATCH','8'));SCALAR_BATCH=int(os.environ.get('PHYSICAL_SCALAR_BATCH','128'))
E=Export(raw,leaf['box'],leaf['branch']);NS='LeanFar.Frozen.'+ID;QUAL='Kuramoto.Mu0.LeanFar.Frozen.'+ID;A='HighFar.'+ID;O=H/'lean'/NS.replace('.','/');O.mkdir(parents=True,exist_ok=True);manifest=[]
def emit(name,imports,B):
 imports=list(dict.fromkeys(imports));t=''.join('import '+i+'\n' for i in imports)+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+QUAL+'\nopen _root_.LeanFar LeanBench LeanBench.Sound\n'+B+'\nend '+QUAL+'\n';(O/(name+'.lean')).write_text(t);manifest.append(dict(module=NS+'.'+name,imports=imports,kind='frozen-physical-lift',sha256=hashlib.sha256(t.encode()).hexdigest(),bytes=len(t.encode())))
def row(e):return '['+','.join('('+rat(Q(z))+','+str(2 if i==-1 else i+3)+')' for i,z in e)+']'
def readrow(form,e):
 index=E.binding(form,e);return '⟨'+row(e)+',['+','.join('('+rc(c)+','+str(key)+')' for c,key in index.items())+']⟩'
def module_origin(g):return A+f'.DecompBatch{g//64:03d}'
# Preserve superseded proposal sources; selected builds must be stopped before regeneration.
archive=H/'results'/'superseded-proposals'/ID;archive.mkdir(parents=True,exist_ok=True)
for old in O.glob('Physical*.lean'):
 digest=hashlib.sha256(old.read_bytes()).hexdigest()[:16];dest=archive/(digest+'-'+old.name+'.txt')
 if not dest.exists():shutil.copy2(old,dest)
 old.unlink()
# All finite physical Gram recipes are checked against actual raw coefficients.
gnames=[];group_bodies=[];group_imports=[];group_count=min(limit,len(D['groups'])) if limit is not None else len(D['groups'])
for t,z in enumerate(D['groups']):
 if limit is not None and t>=limit:break
 rawg,label,active=inventory['gram_origins'][t];assert z['g']>=0
 M=raw['psd'][rawg][1];ids=[active[i] for i in z['ids']];g=E.basegram(label).restrict(ids).collapsed();n=len(ids)
 data='['+','.join('['+','.join(readrow(g.form(i,j),M[ri][rj]) for j,rj in enumerate(ids))+']' for i,ri in enumerate(ids))+']'
 pre=f'gram{t:03d}';B=f'-- CERTIFIED frozen family: {label}\n'
 B+=f'def {pre}Recipe : PhysicalGram := {g.expr}\n'
 B+=f'def {pre}Data : List (List ReadRow) := {data}\n'
 B+=f'def {pre}Raw : FrozenGram rawTable box where\n  dimension := {n}\n  recipe := {pre}Recipe\n  valid := by decide +kernel\n  data := {pre}Data\n  checked := by decide +kernel\n'
 hs='['+','.join(f'{A}.G{t:03d}H{i}' for i in range(n))+']'
 if t>=CACHE_FROM:
  a=B.index(f'def {pre}Raw :');B=B[:a]+f'def {pre}Raw : FrozenGram rawTable box :=\n  FrozenGram.of_cached_reader rawTable box {n} {pre}Recipe (by decide +kernel) {pre}Data cachedRawLookup raw_eq_cache (by decide +kernel)\n'
 B+=f'noncomputable def {pre} : CompiledGram rawTable box (forwardTable coordinates.bindings) ({D["D"]}:ℚ) :=\n  CompiledGram.of_checks (forwardTable coordinates.bindings) ({D["D"]}:ℚ) {pre}Raw {hs}\n    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
 B+=f'#print axioms {pre}\n'
 if t>=CACHE_FROM:B=B.replace('CompiledGram.of_checks (forwardTable coordinates.bindings)','CompiledGram.of_cached_transport (forwardTable coordinates.bindings) cachedTransport transport_eq_cache')
 group_bodies.append(B);group_imports+=['LeanFar.PhysicalTriangular',NS+'.Coordinates',module_origin(t)]+(['LeanFar.CachedPackets',NS+'.TransportCache'] if t>=CACHE_FROM else [])
 if (t+1)%GRAM_BATCH==0 or t+1==group_count:
  name=f'PhysicalGramBatch{t//GRAM_BATCH:03d}';emit(name,group_imports,''.join(group_bodies));gnames.append(name);group_bodies=[];group_imports=[]
# Scalar packets preserve exact generated target rows, including normalized box bounds.
snames=[]
for start in range(0,len(D['scalars']),SCALAR_BATCH):
 inds=list(range(start,min(start+SCALAR_BATCH,len(D['scalars']))));B='';imports=[]
 for t in inds:
  typ,i,label=inventory['scalar_origins'][t];target=f'({A}.Scalar{t//300:03d}Forms.getD {t%300} (0,[])).2';imports.append(A+f'.Scalar{t//300:03d}')
  if typ=='bound':
   sg=int(label.split()[-1]);kind=('.lower ' if sg==1 else '.upper ')+str(i+3)
  else:
   e=raw['ineq'][i][1];s=E.scalar(label,e);pre=f'scalar{t:03d}';B+=f'-- CERTIFIED frozen scalar: {label}\ndef {pre}Recipe : PhysicalScalar := {s.expr}\n'
   B+=f'def {pre}Raw : FrozenScalar rawTable box where\n  recipe := {pre}Recipe\n  valid := by decide +kernel\n  data := {readrow(s.form,e)}\n  checked := by decide +kernel\n';kind='.source '+pre+'Raw'
  if USE_CACHE and typ!='bound':
   a=B.index(f'def {pre}Raw :');B=B[:a]+f'def {pre}Raw : FrozenScalar rawTable box :=\n  FrozenScalar.of_cached_reader rawTable box {pre}Recipe (by decide +kernel) {readrow(s.form,e)} cachedRawLookup raw_eq_cache (by decide +kernel)\n'
  B+=f'noncomputable def scalar{t:03d} : CompiledScalar rawTable box (forwardTable coordinates.bindings) ({D["D"]}:ℚ) where\n  kind := {kind}\n  target := {target}\n  checked := by decide +kernel\n'
 if USE_CACHE:
  B=B.replace('  checked := by decide +kernel','  checked := by rw [transport_eq_cache]; decide +kernel')
 name=f'PhysicalScalars{start//SCALAR_BATCH:03d}';emit(name,['LeanFar.PhysicalTriangular',NS+'.Coordinates',*imports]+(['LeanFar.CachedPackets',NS+'.TransportCache'] if USE_CACHE else []),B);snames.append(name)
# All selected equations are multiples of actual unrestricted marked torque rows.
enames=[]
for start in range(0,len(D['equations']),16):
 inds=list(range(start,min(start+16,len(D['equations']))));B='';imports=[]
 for t in inds:
  _,rawi,label=inventory['equation_origins'][t];e=raw['eq'][rawi][1]
  found=None
  for idx,weight in e:
   c=coord(*raw['names'][idx]);
   for ms in [list(c[2]),[-m for m in c[2]]]:
    for k in range(-100,101):
     for sign in [Q(1),Q(-1)]:
      f=[(sign,N(k+1,-1,*ms)),(-sign,N(k-1,1,*ms))]
      try:
       if E.check(f,e):found=k,ms,sign,f;break
      except KeyError:pass
     if found:break
    if found:break
   if found:break
  assert found,label
  k,ms,sign,f=found;recipe=f'.torque {integer(k)} {il(ms)}'
  if sign!=1:recipe=f'.scale {rat(sign)} ({recipe})'
  pre=f'equation{t:03d}';B+=f'def {pre}Raw : FrozenEquation rawTable where\n  recipe := {recipe}\n  data := {readrow(f,e)}\n  checked := by decide +kernel\n'
  if USE_CACHE:
   a=B.index(f'def {pre}Raw :');B=B[:a]+f'def {pre}Raw : FrozenEquation rawTable :=\n  FrozenEquation.of_cached_reader rawTable ({recipe}) {readrow(f,e)} cachedRawLookup raw_eq_cache (by decide +kernel)\n'
  target=f'({A}.Equation{t//300:03d}Forms.getD {t%300} (0,[])).2';imports.append(A+f'.Equation{t//300:03d}');B+=f'noncomputable def {pre} : CompiledEquation rawTable (forwardTable coordinates.bindings) ({D["D"]}:ℚ) where\n  raw := {pre}Raw\n  target := {target}\n  checked := by decide +kernel\n'
 if USE_CACHE:B=B.replace('  checked := by decide +kernel','  checked := by rw [transport_eq_cache]; decide +kernel')
 name=f'PhysicalEquations{start//16:03d}';emit(name,['LeanFar.PhysicalTriangular',NS+'.Coordinates',*imports]+(['LeanFar.CachedPackets',NS+'.TransportCache'] if USE_CACHE else []),B);enames.append(name)
if limit is None:
 B=f'noncomputable def compiled : FrozenCompiled box where\n  coordinates := coordinates\n  scale := ({D["D"]}:ℚ)\n  positive := by decide +kernel\n'
 # Proved equality of raw tables transports finite witnesses to the actual coordinate-table type.
 B+='  equations := by\n    rw [rawTable_eq]\n    exact ['+','.join(f'equation{t:03d}' for t in range(len(D['equations'])))+']\n'
 B+='  scalars := by\n    rw [rawTable_eq]\n    exact ['+','.join(f'scalar{t:03d}' for t in range(len(D['scalars'])))+']\n'
 B+='  grams := by\n    rw [rawTable_eq]\n    exact ['+','.join(f'gram{t:03d}' for t in range(len(D['groups'])))+']\n'
 B+=f'theorem target_eq : compiled.target = {A}.Semantic.packet.finiteModel := by rfl\n'
 B+=f'noncomputable def lift : PhysicalLift box {A}.Semantic.packet.finiteModel.toModel := by\n  rw [← target_eq]\n  exact compiled.lift\n#print axioms lift\n'
 emit('PhysicalLift',[*map(lambda n:NS+'.'+n,gnames+snames+enames),A+'.Semantic'],B)
(H/'results'/ID/'physical-lift-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='generated frozen lift; no acceptance inferred until build/replay',raw_sha256=leaf['raw_sha256'],grams=group_count,gram_modules=len(gnames),gram_batch=GRAM_BATCH,scalar_batch=SCALAR_BATCH,scalar_rows=len(D['scalars']),equations=len(D['equations']),partial_gram_limit=limit,cached_from=CACHE_FROM if USE_CACHE else None,modules=manifest),indent=2)+'\n');print('CERTIFIED generated',ID,len(manifest),'frozen lift modules; compilation pending')
