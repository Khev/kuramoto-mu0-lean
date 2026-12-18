"""Untrusted M1 full-field certificate emitter; Lean acceptance remains separate."""
from m1_pair_proposal import *
import json,time
from m1_grouped import emit_groups

def bodies(d,p,q):
 _,_,_,l,_,_=make(d,p);_,_,_,_,_,r=make(d,q)
 tri=bool(raw[d][p].x(0)==raw[d][q].x(0)==0)
 arith='';counts=[]
 for n in [15,33]:
  A=matrix(l,r,n)
  for rev in range(2 if tri else 1):
   tr,leaves,dep=propose(A.transpose() if rev else A,tri)
   ll,rr=(r,l) if rev else (l,r)
   w=width(ll,rr,n,leaves,tri)
   nm=f'pair{d}_{p}_{q}_{n}_{rev}'
   L=f'(Factors{d}_{q}.right.getD · [])' if rev else f'(Factors{d}_{p}.left.getD · [])'
   R=f'(Factors{d}_{p}.left.getD · [])' if rev else f'(Factors{d}_{q}.right.getD · [])'
   arith+=f'theorem {nm} : Bilinear.'+('triCheck' if tri else 'rectCheck')+f' {w} {n} {L} {R} {lean_tree(tr)} = true := by decide +kernel\n'
   counts.append(dict(n=n,transpose=rev,leaves=len(leaves),depth=dep,width=w))
 sem=f'theorem packet_pair{d}_{p}_{q} (u v : ℝ) (hu : u ∈ UnitI) (hv : v ∈ UnitI) :\n    0 ≤ localCap {d} {p} {q} u v ∧ localKernel {d} {p} {q} u v+14/10000*localOpp {p} {q} ≤ localCap {d} {p} {q} u v := by\n'
 sem+=f'  apply Factors{d}_{p}.certificate.pair_sound Factors{d}_{q}.certificate\n'
 for n in [15,33]:
  if tri:sem+=f'  · exact Bilinear.triangle_cover (Bilinear.triangle pair{d}_{p}_{q}_{n}_0) (Bilinear.triangle pair{d}_{p}_{q}_{n}_1) u hu v hv\n'
  else:sem+=f'  · exact Bilinear.rectangle pair{d}_{p}_{q}_{n}_0 u hu v hv\n'
 return arith,sem,counts

def generate(d,size=24):
 t=time.monotonic()
 grouped=d!=0
 if grouped:
  groups=emit_groups(d)
  intmods=[x[0] for x in groups];matchmods=[x[1] for x in groups]
 else:
  for p in range(42):emit(d,p)
  intmods=[f'M1FactorInts{d}_{p}' for p in range(42)]
  matchmods=[f'M1FactorData{d}_{p}' for p in range(42)]
 pairs=[(p,q) for p in range(42) for q in range(p,42)]
 manifests=[]
 for chunk,offset in enumerate(range(0,len(pairs),size)):
  ps=pairs[offset:offset+size];used=sorted({i for pq in ps for i in pq})
  ig=sorted({i//6 for i in used}) if grouped else used
  a=''.join(f'import Kuramoto.Near.{intmods[i]}\n' for i in ig)+head
  b=''.join(f'import Kuramoto.Near.{matchmods[i]}\n' for i in ig)+f'import Kuramoto.Near.M1Pairs{d}_{chunk}\n'+head
  cm=[]
  for p,q in ps:
   aa,bb,counts=bodies(d,p,q);a+=aa;b+=bb;cm.append(dict(p=p,q=q,tests=counts))
  (out/f'M1Pairs{d}_{chunk}.lean').write_text(a+end)
  (out/f'M1PairsValid{d}_{chunk}.lean').write_text(b+end)
  manifests.append(dict(chunk=chunk,pairs=cm))
  print('CERTIFIED generated proposed pair chunk',d,chunk,len(ps),flush=True)
 s=''.join(f'import Kuramoto.Near.M1PairsValid{d}_{c}\n' for c in range(len(manifests)))+head
 s+=f'theorem field_pairs{d} (p r : Fin 42) (u v : ℝ) (hu : u ∈ UnitI) (hv : v ∈ UnitI) :\n    0 ≤ localCap {d} p r u v ∧ localKernel {d} p r u v+14/10000*localOpp p r ≤ localCap {d} p r u v := by\n  fin_cases p <;> fin_cases r\n'
 for p in range(42):
  for r in range(42):
   s+=f'  · exact packet_pair{d}_{p}_{r} u v hu hv\n' if p<=r else f'  · exact swap_pair (packet_pair{d}_{r}_{p} v u hv hu)\n'
 (out/f'M1PairsAll{d}.lean').write_text(s+end)
 manifest=dict(field=d,name=D['names'][d],chunks=manifests,integer_modules=intmods,matching_modules=matchmods,grouped=grouped,wall=time.monotonic()-t)
 Path(f'm1-pairs-{d}.json').write_text(json.dumps(manifest,indent=1)+'\n')
 print('NUMERICAL generated whole field',d,manifest['wall'],flush=True)
if __name__=='__main__':
 for d in map(int,sys.argv[1:]):generate(d)
