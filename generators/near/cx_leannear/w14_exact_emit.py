"""Untrusted exact-knot/full-product W14 field proposals."""
import sys,time,json
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
from w14_exact_helpers import *
from cells import rectangular
from collections import Counter
out=Path('lean/Kuramoto/Middle/W14RawBases');out.mkdir(exist_ok=True)
head='namespace Kuramoto.Middle.W14RawBases\nopen Kuramoto.Near Kuramoto.Near.Tree PolygonAssembly\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'

def emit(name,idx):
 d=signed('W14',name);P=[patch(d,i,s,j) for i in range(len(d.K)-1) for s in [1,-1] for j in range(4)]
 n=len(P);N=P[0].endpointDen;st=time.monotonic();stats=Counter()
 ns=f'namespace B{idx}\n';end=f'end B{idx}\nend Kuramoto.Middle.W14RawBases\n'
 text='import Kuramoto.Middle.RationalRaw\n'+head+ns+f'def N : ℕ := {N}\n'
 for i,p in enumerate(P):text+=f'def p{i} : Patch := ⟨{p.j},{p.lo},{p.hi},\n{rowstr(p.row)}⟩\n'
 text+=f'def xs{n} : List Patch := []\n'
 for i in reversed(range(n)):text+=f'def xs{i} : List Patch := p{i} :: xs{i+1}\n'
 (out/f'B{idx}Data.lean').write_text(text+end)
 parts=[]
 for start in range(0,n,4):
  pn=f'B{idx}C{start}';parts.append(pn)
  text=f'import Kuramoto.Middle.W14RawBases.B{idx}Data\n'+head+ns
  for i in range(start,min(start+4,n)):
   a=tree([univ(P[i].row[0])]);stats['beta']+=1;stats['beta_leaves']+=a.count('tip');ts=[]
   for q in P[i:]:
    t=pairtree(P[i],q);stats['pairs']+=1;stats['pair_leaves']+=t.count('tip');ts.append(t)
   text+=f'def ts{i} : List Tree := [\n'+',\n'.join(ts)+']\n'
   text+=f'theorem row{i} : (∃ t ts, test (fun x _ => bCheck 300 x p{i}) t=true ∧ RationalRaw.sweep 24 N p{i} (p{i}::xs{i+1}) ts=true) := by\n  refine ⟨{a},ts{i},?_,?_⟩ <;> decide +kernel\n'
  (out/(pn+'.lean')).write_text(text+end)
 text=''.join(f'import Kuramoto.Middle.W14RawBases.{pn}\n' for pn in parts)+head+ns
 text+='theorem verified : RationalRaw.Verified 24 N xs0 :=\n  '+''.join(f'⟨row{i},' for i in range(n))+'True.intro'+'⟩'*n+'\n'
 text+='theorem priced : PriceVerified xs0 N := RationalRaw.Verified.priceVerified (by decide) verified\n'
 (out/f'B{idx}.lean').write_text(text+end)
 stats.update(patches=n,denom=N)
 print('CERTIFIED exact-knot proposed',idx,name,dict(stats),'NUMERICAL',time.monotonic()-st,flush=True)
 return dict(index=idx,key='W14',name=name,**stats)
if __name__=='__main__':
 bases=sorted(f for f in basekeys('W14',[w for V,j,L,H,ws in rectangular('W14') for w in ws]) if not f.startswith(('test/','r3/f/')))
 Path('w14-exact-index.json').write_text(json.dumps([dict(index=i,key='W14',name=f) for i,f in enumerate(bases)],indent=2)+'\n')
 stats=[]
 for i,f in enumerate(bases):
  stats.append(emit(f,i));Path('w14-exact-stats.json').write_text(json.dumps(stats,indent=2)+'\n')
 Path('lean/Kuramoto/Middle/SignedW14Raw.lean').write_text(''.join(f'import Kuramoto.Middle.W14RawBases.B{i}\n' for i in range(len(bases))))
