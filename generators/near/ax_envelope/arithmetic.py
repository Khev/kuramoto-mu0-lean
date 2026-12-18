"""Emit untrusted closed subdivision trees. Shared width on each block."""
from emit import *

def arg(z):return str(z) if z>=0 else '('+str(z)+')'
def tree(t):
 if t[0]=='leaf':return '(.leaf '+' '.join(map(arg,t[1:]))+')'
 return f'(.{t[0]} {tree(t[1])} {tree(t[2])})'
def plan(ps,w):
 if len(ps)==1:
  assert not ps[0]['tri']
  return f"(.box {w} {tree(ps[0]['t'])})"
 assert len(ps)==2 and all(p['tri'] for p in ps) and [p['rev'] for p in ps]==[0,1]
 return f"(.radial {w} {tree(ps[0]['t'])} {tree(ps[1]['t'])})"
def data(t):
 d=load(t)
 opt=Path(f'optimized/{t}.json')
 if opt.exists():
  alt=json.loads(opt.read_text())
  assert alt['rows']==d['rows']
  d=alt
 checks=d['checks']
 k=len(d['rows'])
 m=checks[0][0]['n']
 n=checks[0][-1]['n']
 return k,m,n,checks
def emit(t, *, clean=True):
 k,m,n,checks=data(t)
 s='import Kuramoto.Envelope.Cache\n'+dep(t,'Data')+start(t)+'open Kuramoto.Envelope\n'
 for side in ['left','right']:
  s+=f"def {side}Bank : Bank := fun i j => (["+",".join(f"{side}{i}" for i in range(k))+"].getD i []).getD j []\n"
 write(out/t/'Banks.lean',s+end(t))
 blocks=[];block=[];cost=0
 for ps in checks:
  weight=sum(p['count']*(2 if p['tri'] else 1) for p in ps)
  if cost+weight>280 and block:
   blocks.append(block);block=[];cost=0
  block.append(ps);cost+=weight
 if block:blocks.append(block)
 for i,block in enumerate(blocks):
  s=dep(t,'Banks')+start(t)+'open Kuramoto.Envelope\n'
  rows=[]
  w=max(p['w'] for ps in block for p in ps if p['count']==1) if any(p['count']==1 for ps in block for p in ps) else 0
  for ps in block:
   a,b=ps[0]['i'],ps[0]['j']
   actions=[plan(z,max([w]+[p['w'] for p in z])) for z in [[p for p in ps if p['n']==m],[p for p in ps if p['n']==n]]]
   rows.append(f"⟨{a},{b},{actions[0]},{actions[1]}⟩")
  s+=f'def jobs{i} : List Job := [\n'+',\n'.join(rows)+']\n'
  s+=f'theorem accepted{i} : Accepted {m} {n} leftBank rightBank jobs{i} := by\n  apply Kuramoto.Envelope.Cache.accept {k} {w}\n  decide +kernel\n'
  write(out/t/f'Part{i}.lean',s+end(t))
 s='import Kuramoto.Envelope.Assembly\n'+dep(t,'Matches')+''.join(dep(t,f'Part{i}') for i in range(len(blocks)))
 s+=start(t)+'open Kuramoto.Envelope Kuramoto.Middle.Homogeneous\n'
 s+=f'theorem numPieces : packet.pieces.length = {k} := by decide +kernel\n'
 for side,den in [('left','dl'),('right','dr')]:
  s+=f'theorem {side}Ok : ∀ i : Fin {k}, CoeffOK {n} (Dense.{side} packet (atIndex packet numPieces i)) ({side}Bank i) := by\n  intro i\n  fin_cases i\n'
  for i in range(k):
   s+=f'  · exact ⟨{den}{i},{side}_match{i}⟩\n'
 joins=' ++ '.join('jobs'+str(i) for i in range(len(blocks)))
 proof='accepted0'
 for i in range(1,len(blocks)):proof=f'({proof}.join accepted{i})'
 s+=f"""def jobs := {joins}
theorem accept : Accepted {m} {n} leftBank rightBank jobs := {proof}
theorem keys : jobs.map Job.key = indices {k} := by decide +kernel
"""
 s+=end(t)+f"""namespace Kuramoto.Middle.Fields.{t}
open Kuramoto.Middle.Homogeneous
theorem packetSigns : PacketSigns packet :=
  packetSigns_of_jobs checked Signs.numPieces Signs.leftOk Signs.rightOk Signs.accept Signs.keys
end Kuramoto.Middle.Fields.{t}
"""
 write(out/t/'Complete.lean',s)
 if clean:
  for stale in (out/t).glob('Part*.lean'):
   if int(stale.stem[4:])>=len(blocks):stale.unlink()
 return len(blocks)

if __name__=='__main__':
 manifest={t:emit(t) for t in tags}
 Path('blocks.json').write_text(json.dumps(manifest,indent=1)+'\n')
 import h25root
 h25root.emit();h25root.audit()
 print('CERTIFIED generated jobs',manifest)
