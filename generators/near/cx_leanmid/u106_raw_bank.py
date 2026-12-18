import mixed_stable_write
"""Untrusted exact original-knot/full-product signed field proposals for U106."""
import sys,time,json,subprocess,os
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
from pathlib import Path
from collections import Counter
# Local copy of the accepted exact-rational full-product proposal functions.
from mixed_raw_helpers import *
from u106_guard import require_claim
require_claim()
key='U106';out=Path('lean/Kuramoto/Middle/LowU106Raw');out.mkdir(exist_ok=True)
head='namespace Kuramoto.Middle.LowU106Raw\nopen Kuramoto.Near Kuramoto.Near.Tree ProductRows\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
reuse=json.load(open('u106-raw-index.json'))
def emit(i,row):
 name=row['name'];cand=row['candidates']
 if cand:
  # Retain the entire already checked object and exact endpoint convention.
  c=cand[0];old=f'{c["namespace"]}.B{c["index"]}';root=f'Kuramoto.Middle.{old}'
  assert Path('lean').joinpath(*root.split('.')).with_suffix('.lean').is_file(), ('missing pinned source',root)
  d=signed(key,name)
  N=c.get('denominator') or (lcm(*(int(z.denominator) for z in d.K)) if c['namespace']!='W14RawBases' else lcm(1000,*(int(z.denominator) for z in d.K)))
  # The old W11 BaseVerified root predates the PriceVerified/product API.
  support=('import Kuramoto.Middle.ProductRows\nimport Kuramoto.Middle.PriceLayout\n'
           if c['namespace']=='SignedBases' else '')
  s='import '+root+'\n'+support+head+f'namespace B{i}\n'
  for pi in range((len(d.K)-1)*8):s+=f'abbrev p{pi} := {old}.p{pi}\n'
  s+=f'abbrev xs0 := {old}.xs0\ndef N : ℕ := {N}\n'
  proof=(f'PolygonAssembly.priceVerified_of_base {old}.verified' if c['namespace']=='SignedBases' else old+'.'+('priced' if c['namespace']=='W14RawBases' else 'prices'))
  s+=f'theorem prices : PolygonAssembly.PriceVerified xs0 N := {proof}\n'
  s+=f'end B{i}\nend Kuramoto.Middle.LowU106Raw\n'
  (out/f'B{i}Data.lean').write_text(s)
  (out/f'B{i}.lean').write_text(f'import Kuramoto.Middle.LowU106Raw.B{i}Data\n')
  return dict(index=i,name=name,reuse=c,denominator=N,patches=(len(d.K)-1)*8)
 d=signed(key,name);ps=[patch(d,k,e,j) for k in range(len(d.K)-1) for e in [1,-1] for j in range(4)];n=len(ps);N=ps[0].N;ns=f'namespace B{i}\n';end=f'end B{i}\nend Kuramoto.Middle.LowU106Raw\n'
 s='import Kuramoto.Middle.RationalRaw\n'+head+ns+f'def N : ℕ := {N}\n'
 for pi,p in enumerate(ps):s+=f'def p{pi} : Patch := ⟨{p.j},{p.lo},{p.hi},\n{rowstr(p.row)}⟩\n'
 s+=f'def xs{n} : List Patch := []\n'
 for pi in reversed(range(n)):s+=f'def xs{pi} : List Patch := p{pi}::xs{pi+1}\n'
 (out/f'B{i}Data.lean').write_text(s+end)
 parts=[];counts=Counter()
 for start in range(0,n,4):
  part=f'B{i}C{start}';parts.append(part);s=f'import Kuramoto.Middle.LowU106Raw.B{i}Data\n'+head+ns
  for pi in range(start,min(start+4,n)):
   beta=tree([univ(ps[pi].row[0])]);ts=[pairtree(ps[pi],q) for q in ps[pi:]];counts['pairs']+=len(ts);counts['leaves']+=sum(t.count('tip') for t in ts)
   s+=f'def ts{pi} : List Tree := ['+','.join(ts)+']\n'
   s+=f'theorem row{pi} : (∃ t ts,test (fun x _ => bCheck 300 x p{pi}) t=true ∧ RationalRaw.sweep 24 N p{pi} (p{pi}::xs{pi+1}) ts=true) := by\n  refine ⟨{beta},ts{pi},?_,?_⟩ <;> decide +kernel\n'
  (out/(part+'.lean')).write_text(s+end)
 s=''.join('import Kuramoto.Middle.LowU106Raw.'+p+'\n' for p in parts)+head+ns
 s+='theorem verified : RationalRaw.Verified 24 N xs0 := '+''.join(f'⟨row{pi},' for pi in range(n))+'True.intro'+'⟩'*n+'\n'
 s+='theorem prices : PolygonAssembly.PriceVerified xs0 N := verified.priceVerified (by decide)\n'
 (out/f'B{i}.lean').write_text(s+end)
 return dict(index=i,name=name,denominator=N,patches=n,**counts)
if __name__=='__main__':
 st=time.monotonic();rows=[]
 for i,row in enumerate(reuse):
  rows.append(emit(i,row));Path('u106-raw-results.json').write_text(json.dumps(rows,indent=2)+'\n');print('CERTIFIED proposed',rows[-1],flush=True)
 Path('lean/Kuramoto/Middle/LowU106Raw.lean').write_text(''.join(f'import Kuramoto.Middle.LowU106Raw.B{i}\n' for i in range(len(rows))))
 print('NUMERICAL generation seconds',time.monotonic()-st,flush=True)
