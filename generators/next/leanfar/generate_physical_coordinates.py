"""CERTIFIED untrusted frozen-coordinate exporter; all obligations checked by Lean.
Supports HIGH and frozen LOW selection formats; no physical feasibility is assumed.
"""
from pathlib import Path
import json,gzip,sys,hashlib,itertools
sys.dont_write_bytecode=True
import farpaths;H=farpaths.WORK;P=farpaths.WORK;sys.path.insert(0,str(farpaths.CODE/'inputs'))
from exact_audit import canon,sqrt_up,compile_model
from gmpy2 import mpq as Q
ID=sys.argv[1] if len(sys.argv)>1 else 'B11L00'
SP=P/'low' if ID.startswith('Low') else P;SID=ID[3:] if ID.startswith('Low') else ID
S=json.loads((SP/'results/selection.json').read_text())['bands'];b,l=next((b,l) for b in S for l in b['leaves'] if l['id']==SID)
p=farpaths.archive(b['source']);assert hashlib.sha256((p/'record.json').read_bytes()).hexdigest()==b['record_sha256'];record=json.loads((p/'record.json').read_text());leaf=record['leaves'][l['record_index']];blob=gzip.decompress((p/leaf['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==leaf['raw_sha256'];raw=json.loads(blob)
box=tuple(tuple(map(Q,x)) for x in leaf['box']);amps=[Q(1),sqrt_up(box[0][1]),sqrt_up(box[1][1])];err=sqrt_up(1-box[2][0]);_,_,_,trans=compile_model(raw,box)
def descriptor(kind,ms):
 lead=ms[:2] if kind=='n' else [];free=list(ms[2:] if kind=='n' else ms);axes=[]
 for h in [1,2,4]:
  n=min(free.count(h),free.count(-h));axes += [h]*n
  for _ in range(n):free.remove(h);free.remove(-h)
 kind,cm=canon(kind,lead+free);free=list(cm[2:] if kind=='n' else cm);scale=Q(1)
 for k in free:scale*=min([Q(1)]+[amps[abs(a)]+abs((k-a)//4)*err for a in range(-2,3) if (k-a)%4==0])
 assert scale>0
 return kind,tuple(cm),scale,tuple(axes)
keys=[descriptor(k,m) for k,m in raw['names']];lookup={k:i+3 for i,k in enumerate(keys)};assert len(lookup)==len(keys);lookup['x',(),Q(1),()]=2
NS='LeanFar.Frozen.'+ID;O=H/'lean'/NS.replace('.','/');O.mkdir(parents=True,exist_ok=True);manifest=[]
def emit(n,imports,B):
 t=''.join('import '+i+'\n' for i in dict.fromkeys(imports))+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace Kuramoto.Mu0.LeanFar.Frozen.'+ID+'\nopen _root_.LeanFar\n'+B+'\nend Kuramoto.Mu0.LeanFar.Frozen.'+ID+'\n';(O/(n+'.lean')).write_text(t);manifest.append(dict(module=NS+'.'+n,imports=list(dict.fromkeys(imports)),kind='frozen-physical-coordinates',sha256=hashlib.sha256(t.encode()).hexdigest(),bytes=len(t.encode())))
def integer(x):return str(x) if x>=0 else '('+str(x)+')'
def rat(q):return f'({q.numerator}/{q.denominator}:ℚ)' if q.denominator!=1 else f'({integer(int(q))}:ℚ)'
def il(xs):return '['+','.join(integer(x) for x in xs)+']'
def rc(kind,ms):return '.vertex '+il(ms) if kind=='x' else '.edge '+integer(ms[0])+' '+integer(ms[1])+' '+il(ms[2:])
def fk(k):return '⟨'+rc(k[0],k[1])+','+rat(k[2])+',['+','.join('axis'+str(h) for h in k[3])+']⟩'
def qlin(d):return '['+','.join(f'({rat(c)},{2 if i==-1 else i+3})' for i,c in sorted(d.items()) if c)+']'
B=''
for h,(a,z) in zip([1,2,4],box):B+=f'def axis{h} : FiberAxis := ⟨{h},{rat(a)},{rat(z)}⟩\n'
fullbox={h:bd for h,bd in zip([1,2,4],box)};fullbox.update({int(k):(Q(a),Q(z)) for k,a,z in leaf['branch']})
B+='def box : MomentBox := fun k => '+''.join(f'if k = {h} then ({rat(a)},{rat(z)}) else ' for h,(a,z) in fullbox.items())+'(0,1)\n'
B+=f'def plan : AmplitudePlan := ⟨{rat(amps[1])},{rat(amps[2])},{rat(err)}⟩\n'
B+='theorem plan_valid : plan.Valid box := by decide +kernel\n'
for i,k in enumerate(keys):B+=f'def K{i:04d} : FiberKey := {fk(k)}\n'
B+='def fibers : List FiberKey := ['+','.join(f'K{i:04d}' for i in range(len(keys)))+']\n'
B+='def rawTable : List RawCoord := ['+','.join(rc(k,m) for k,m in raw['names'])+']\n'
freqs=sorted({m for k,ms,sc,ax in keys for m in (ms[2:] if k=='n' else ms)})
choices={}
for m in freqs:
 opts=[(Q(1),None,None)]+[(amps[abs(a)]+abs((m-a)//4)*err,a,(m-a)//4) for a in range(-2,3) if (m-a)%4==0];choices[m]=min(opts,key=lambda z:z[0])
expr='.unit m'
for m,(cap,a,t) in reversed(list(choices.items())):expr=f'if m = {integer(m)} then '+(f'.unit {integer(m)}' if a is None else f'.anchor {integer(a)} {integer(t)}')+' else '+expr
B+='def caps (m : Int) : FrequencyCap := '+expr+'\n'
emit('CoordinateData',['LeanFar.PhysicalCoordinates'],B)
batches=[]
for start in range(0,len(keys),24):
 inds=list(range(start,min(start+24,len(keys))));B=''
 for i in inds:
  key=keys[i];root=f'K{i:04d}';idx=f'index{i:04d}';row=f'row{i:04d}';subs=[]
  for cs in itertools.product([0,1],repeat=len(key[3])):
   ss=tuple(a for a,keep in zip(key[3],cs) if keep)
   if ss not in subs:subs.append(ss)
  expr='0'
  for ss in reversed(subs):expr=f'if child.axes = ['+','.join('axis'+str(h) for h in ss)+f'] then {lookup[(*key[:3],ss)]} else '+expr
  B+=f'def {idx} (child : FiberKey) : Nat := {expr}\n'
  B+=f'def {row} : QLin := {qlin(trans[i])}\n'
  B+=f'def fiberCert{i:04d} : FiberCertificate plan box {root} where\n  caps := caps\n  frequency := by decide +kernel\n  valid := by decide +kernel\n  product := by decide +kernel\n  positive := by decide +kernel\n  axes := by decide +kernel\n'
  B+=f'def forwardCert{i:04d} : ForwardCertificate fibers box ({rc(*raw["names"][i])}) {row} where\n  key := {root}\n  index := {idx}\n  positive := by decide +kernel\n  axes := by decide +kernel\n  binding := by decide +kernel\n  coefficients := by decide +kernel\n  rawBinding := by decide +kernel\n'
 t=len(batches);B+=f'def batchKeys{t} : List FiberKey := ['+','.join(f'K{i:04d}' for i in inds)+']\n'
 B+=f'def batchBindings{t} : List (RawCoord × QLin) := ['+','.join(f'({rc(*raw["names"][i])},row{i:04d})' for i in inds)+']\n'
 for name,typ,vals,prf in [('fiber','k ∈ batchKeys'+str(t),'k','fiberCert'),('forward','x ∈ batchBindings'+str(t),'x','forwardCert')]:
  var=vals;witness='FiberCertificate plan box k' if name=='fiber' else 'ForwardCertificate fibers box x.1 x.2'
  # Producing a Type-valued certificate requires matching list data, not eliminating a Prop.
  # Use a dependent recursive list of witnesses through helper membership selection.
 B+='def batchFiberCerts'+str(t)+' : (k : FiberKey) → k ∈ batchKeys'+str(t)+' → FiberCertificate plan box k := by\n  intro k hk\n'
 # Membership elimination into Type is not legal; use decidable equality branches and subst.
 for i in inds:B+=f'  by_cases h{i} : k = K{i:04d}\n  · subst k; exact fiberCert{i:04d}\n'
 B+='  simp only [batchKeys'+str(t)+',List.mem_cons,List.not_mem_nil,or_false] at hk\n  exact False.elim (('+(' or '.join([]) if False else 'by simpa only ['+','.join('h'+str(i) for i in inds)+',or_self] using hk')+'))\n'
 B+='def batchForwardCerts'+str(t)+' : (x : RawCoord × QLin) → x ∈ batchBindings'+str(t)+' → ForwardCertificate fibers box x.1 x.2 := by\n  intro x hx\n'
 for i in inds:
  pair=f'({rc(*raw["names"][i])},row{i:04d})';B+=f'  by_cases h{i} : x = {pair}\n  · subst x; exact forwardCert{i:04d}\n'
 B+='  simp only [batchBindings'+str(t)+',List.mem_cons,List.not_mem_nil,or_false] at hx\n  exact False.elim ((by simpa only ['+','.join('h'+str(i) for i in inds)+',or_self] using hx))\n'
 name=f'CoordinateBatch{t:03d}';emit(name,[NS+'.CoordinateData'],B);batches.append(name)
# Root witness selection uses decidable membership in each batch to remain Type-valued.
B='def bindings : List (RawCoord × QLin) := ['+','.join(f'batchBindings{t}' for t in range(len(batches)))+'].flatten\n'
B+='def coordinates : PhysicalCoordinates box where\n  plan := plan\n  planValid := plan_valid\n  fibers := fibers\n  fiberCertificates := by\n    intro k hk\n'
for t in range(len(batches)):B+=f'    by_cases h{t} : k ∈ batchKeys{t}\n    · exact batchFiberCerts{t} k h{t}\n'
B+='    have he : fibers = ['+','.join(f'batchKeys{t}' for t in range(len(batches)))+'].flatten := rfl\n    rw [he,List.mem_flatten] at hk\n    apply False.elim\n    obtain ⟨xs,hxs,hk⟩ := hk\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxs\n    rcases hxs with '+' | '.join('rfl' for _ in batches)+'\n'
for t in range(len(batches)):B+=f'    · exact False.elim (h{t} hk)\n'
B+='  bindings := bindings\n  forwardCertificates := by\n    intro x hx\n'
for t in range(len(batches)):B+=f'    by_cases h{t} : x ∈ batchBindings{t}\n    · exact batchForwardCerts{t} x h{t}\n'
B+='    apply False.elim\n    obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hx\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxs\n    rcases hxs with '+' | '.join('rfl' for _ in batches)+'\n'
for t in range(len(batches)):B+=f'    · exact False.elim (h{t} hx)\n'
B+='theorem rawTable_eq : coordinates.bindings.map Prod.fst = rawTable := rfl\n'
B+='theorem physical_binding {V : Type} [Fintype V] [Nonempty V] (s : Far.St V) (hb : BoxHolds s box) (i : Nat) :\n    qev (fiberTableValue s coordinates.fibers) (forwardTable coordinates.bindings i) = rawTableValue s rawTable i := by\n  rw [← rawTable_eq]\n  exact coordinates.binding s box hb i\n#print axioms physical_binding\n#print axioms coordinates\n'
emit('Coordinates',[NS+'.'+x for x in batches],B)
R=H/'results'/ID;R.mkdir(exist_ok=True);(R/'physical-coordinate-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='generated typed certificates; acceptance recorded separately',raw_sha256=leaf['raw_sha256'],coordinates=len(keys),modules=manifest),indent=2)+'\n');print('CERTIFIED generated',ID,len(keys),'coordinates /',len(manifest),'modules',flush=True)
