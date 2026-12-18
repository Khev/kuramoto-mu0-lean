"""Untrusted proposals using the partner's unchanged quartic/23-coordinate interface."""
import sys,time,json
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
import w6_projection
from signed_helpers import patch,rowstr,tree,univ,pairtree
from scalar_inventory import *
from collections import Counter
from field_reuse import reuse_root,record_reuse
out=Path('lean/Kuramoto/Middle/W6Bases')
head='''namespace Kuramoto.Middle.W6Bases
open Kuramoto.Near Kuramoto.Near.Tree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
'''
def bases_for(key,names):
 W=[w for *_,ws in target_prisms(key,names) for w in ws]
 return sorted(basekeys(key,W))
def emit(key,name,idx):
 d=signed(key,name);P=[patch(d,i,s,j) for i in range(len(d.K)-1) for s in [1,-1] for j in range(4)]
 n=len(P);st=time.monotonic();stats=Counter()
 ns=f'namespace B{idx}\n';end=f'end B{idx}\nend Kuramoto.Middle.W6Bases\n'
 text='import Kuramoto.Middle.Base\n'+head+ns
 for i,p in enumerate(P):text+=f'def p{i} : Patch := ⟨{p.j},{p.lo},{p.hi},\n{rowstr(p.row)}⟩\n'
 text+=f'def xs{n} : List Patch := []\n'
 for i in reversed(range(n)):text+=f'def xs{i} : List Patch := p{i} :: xs{i+1}\n'
 (out/f'B{idx}Data.lean').write_text(text+end)
 parts=[]
 for start in range(0,n,4):
  pn=f'B{idx}C{start}';parts.append(pn)
  text=f'import Kuramoto.Middle.W6Bases.B{idx}Data\n'+head+ns
  for i in range(start,min(start+4,n)):
   a=tree([univ(P[i].row[0])]);stats['beta']+=1;stats['beta_leaves']+=a.count('tip');ts=[]
   for q in P[i:]:
    t=pairtree(P[i],q);stats['pairs']+=1;stats['pair_leaves']+=t.count('tip');ts.append(t)
   text+=f'def ts{i} : List Tree := [\n'+',\n'.join(ts)+']\n'
   text+=f'theorem row{i} : (∃ t ts, test (fun x _ => bCheck 300 x p{i}) t = true ∧ pairSweep p{i} (p{i}::xs{i+1}) ts = true) := by\n  refine ⟨{a},ts{i},?_,?_⟩ <;> decide +kernel\n'
  (out/(pn+'.lean')).write_text(text+end)
 text=''.join(f'import Kuramoto.Middle.W6Bases.{pn}\n' for pn in parts)+head+ns
 text+='theorem verified : BaseVerified xs0 :=\n  '+''.join(f'⟨row{i},' for i in range(n))+'True.intro'+'⟩'*n+'\n'
 ks=[int(x*1000) for x in d.K[1:]]
 assert all(Q(v,1000)==x for v,x in zip(ks,d.K[1:]))
 text+='theorem posCover : spans xs0 1 0 '+str(ks)+' = true := by decide +kernel\n'
 text+='theorem negCover : spans xs0 (-1) 0 '+str(ks)+' = true := by decide +kernel\n'
 text+='theorem rows {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}\n'
 text+='    (hd : Mu0.DegreeGE s m) (P : Mu0.FullSheets s.θ) (i : Fin 4) :\n'
 text+='    ∃ f : V → Atom, Represents P i f ∧\n'
 text+='      (∀ v, ∃ p ∈ xs0, ∃ x ∈ UnitI, f v = p.pt x) ∧\n'
 text+='      Mu0.avg (fun v => price P i (f v)) ≤ 0 :=\n'
 text+='  verified.row posCover negCover hd P i\n'
 text,reused=reuse_root('W6Bases',idx,text+end)
 if reused:record_reuse('W6',reused)
 (out/f'B{idx}.lean').write_text(text)
 stats.update(patches=n)
 print('CERTIFIED proposed',idx,key,name,dict(stats),'NUMERICAL',time.monotonic()-st,flush=True)
 return dict(index=idx,key=key,name=name,**stats)
if __name__=='__main__':
 out.mkdir(parents=True,exist_ok=True)
 key=sys.argv[1];names=sys.argv[2:];bases=bases_for(key,names)
 Path('w6-signed-index.json').write_text(json.dumps([dict(index=i,key=key,name=f) for i,f in enumerate(bases)],indent=2)+'\n')
 stats=[]
 for i,f in enumerate(bases):
  stats.append(emit(key,f,i))
  Path('w6-signed-stats.json').write_text(json.dumps(stats,indent=2)+'\n')
 Path('lean/Kuramoto/Middle/SignedW6.lean').write_text(''.join(f'import Kuramoto.Middle.W6Bases.B{i}\n' for i in range(len(bases))))
