"""Untrusted exact M1 scalar data/source emitter; acceptance is in Lean."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
import central as c
from generate import tree
from pathlib import Path
from flint import fmpq as Q,fmpq_poly as P
from fractions import Fraction
from itertools import product
out=Path('lean/Kuramoto/Near')
D=c.data('M1','cover.json')
fields=[list(c.patchset(k)) for k in D['names']]
assert all(len(f)==42 for f in fields)

def qr(x):
 x=Q(x)
 return str(int(x.p)) if x.q==1 else f'({int(x.p)}/{int(x.q)})'
def poly(p):return '['+','.join(qr(x) for x in p)+']'
def cost(t):
 delta=t.x*t.d
 A=[u-delta*t.H0**2 for u in t.h]
 return (c.m*t.b-c.dot(A,c.X0),A[1]+A[3]-2*A[0],A[0]-A[2],A[3]-A[1],delta)
C=[[cost(t) for t in f] for f in fields]
head='''namespace Kuramoto.Near.Central.Certificate
open RPoly Kuramoto.Near.Tree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
'''
end='end Kuramoto.Near.Central.Certificate\n'

def data():
 for d,cs in enumerate(C):
  s='import Kuramoto.Near.M1Scalar\n'+head
  s+=f'def costs{d} : List Cost := [\n'+',\n'.join('⟨'+','.join(map(poly,t))+'⟩' for t in cs)+']\n'
  (out/f'M1Data{d}.lean').write_text(s+end)
 s=''.join(f'import Kuramoto.Near.M1Data{d}\n' for d in range(15))+head
 s+='def radii : List P := ['+','.join(poly(t.x) for t in fields[0])+']\n'
 s+='def packet (i : ℕ) : Packet := ⟨radii.getD i [],['+','.join(f'costs{d}.getD i default' for d in range(15))+']⟩\n'
 (out/'M1Data.lean').write_text(s+end)

def pt(V):
 _,a,b,dd=V
 return c.a-(a+dd)/2,b-c.a,(a-dd)/2
V={k:pt(v) for k,v in c.tiling().items()}

def redcost(cs,v,z):
 ba,a,b,dd,de=cs
 return ba+a*v[0]+b*v[1]+dd*v[2]-de*z

def item(f,row,i,j,z):
 t=fields[0][f];x=t.x
 if row['tile'][i]==row['tile'][j]=='O' and row['lo']==0:
  T=sum((w*(cs[0]-cs[4]*z+Q(1,10**12)-Q(16,1000)*x) for w,cs in zip(row['w'][i],(cf[f] for cf in C))),P([]))
  T+=sum((w*(cs[0]-cs[4]*z+Q(1,10**12)-Q(16,1000)*x) for w,cs in zip(row['w'][j],(cf[f] for cf in C))),P([]))
  return T,'pairExceptional'
 def pp(k,v):
  return sum((w*(redcost(cs,v,z)-Q(23,100)*z*(cs[1]-cs[2])-Q(4,1000)*x*x-(Q(2,10**12)+Q(5,10**8)))
      for w,cs in zip(row['w'][k],(cf[f] for cf in C))),P([]))
 T=pp(i,V[row['tile'][j]])+pp(j,V[row['tile'][i]])
 kk=Q(row['k'][i*(i+1)//2+j],10000)
 if kk:T=x*x*t.O*T-kk*(t.q-z*t.O)
 return T,'ordinaryFull' if kk else 'pairReduced'

def cert(p):return tree([c.integer(c.bern(max(0,p.degree()+1))*c.matrix([p],max(0,p.degree()+1)))])

def emit(f,pilot=False):
 s='import Kuramoto.Near.M1Data\n'+head
 n=leaves=0
 for r,row in enumerate(D['rows']):
  for ep in dict.fromkeys((row['lo'],row['hi'])):
   z=Q(ep,10000)**2
   for i in range(4):
    for j in range(i+1):
     if pilot and not (r==0 and i<=1 and ep==0):continue
     p,fn=item(f,row,i,j,z)
     tr=cert(p);leaves+=tr.count('tip');n+=1
     args=f'(packet {f}) card{r} ⟨{i},by decide⟩ ⟨{j},by decide⟩'
     args+=' '+qr(z)
     if fn=='ordinaryFull':args+=' '+qr(Q(row['k'][i*(i+1)//2+j],10000))
     name=f'{f}_{r}_{ep}_{i}_{j}'
     s+=f'theorem scalar{name} : check ({fn} {args}) {tr} = true := by decide +kernel\n'
 s+=end
 (out/(f'M1Signs{f}.lean' if not pilot else 'M1Pilot.lean')).write_text(s)
 print('CERTIFIED generated',f,n,leaves,flush=True)
 return n,leaves
if __name__=='__main__':
 if sys.argv[1]=='data':data()
 elif sys.argv[1]=='pilot':emit(0,True)
 else:
  for f in map(int,sys.argv[1:]):emit(f)
