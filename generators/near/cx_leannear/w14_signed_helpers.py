"""Untrusted exact-rational W9 raw star emitter; Lean rechecks every tree."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from stars import *
from collections import Counter
from math import isqrt
import time
out=Path('lean/Kuramoto/Middle')
D=10**24
def intval(x):return int((x*D+Q(1,2)).floor())
def qp(p):
 assert p.degree()<=4
 return P([Q(intval(p[i]),D) for i in range(5)])
def polystr(p):return '⟨'+','.join(str(intval(p[i])) for i in range(5))+'⟩'
def rs(q):return 'fun i => (['+','.join(map(polystr,q))+'] : List Poly4).getD i default'
def rowstr(a):
 b,t,A,p,d,v,u=a
 return '⟨'+',\n'.join([polystr(b),polystr(t),'!['+','.join(map(polystr,A))+']',polystr(p),polystr(d),rs(v),rs(u)])+'⟩'
def proposed_knots(d):
 return tuple(Q(int((x*1000+Q(1,2)).floor()),1000) for x in d.K)
def patch(d,k,e,j):
 KK=proposed_knots(d)
 x=e*P([KK[k],KK[k+1]-KK[k]])
 u=(x/e-d.K[k])/(d.K[k+1]-d.K[k])
 b,t,L,p,q,c=interp(d,j,e,k)
 b,t,p,q,c=[f(u) for f in (b,t,p,q,c)];L=[f(u) for f in L]
 b,t,extra,fee=direct(d.D,j,x,b,t-x)
 # Rational approximation is proposed as a NEW exact field; Lean checks it.
 rt=Q(isqrt(int((fee*D*D).floor())),D)
 a=[qp(c+dot(L,d.X)+(q+d.res)*d.h**2-u)-getattr(d,"price_bias",Q(0)) for u in L]
 R=d.D; vec=freevec if R.get('free') else vectors
 kw={'hinge':(R,e,k)} if 'features' in R or 'vect' in R else {}
 v=list(map(qp,vec(j,x,R['cv'],True,R['factors'][:2],R['scale'],**kw)+[rt*u for u in extra]))
 u=list(map(qp,vec(j,x,R['cs'],False,R['factors'][2:],R['scale'],**kw)))
 assert len(v)<=23 and len(u)<=12
 v+= [P([])]*(23-len(v));u+=[P([])]*(12-len(u))
 b,t,p,q=map(qp,(b,t,p,q-d.res))
 f=chart(j,x);O=f.O
 F=[(m*b-i)*O for i in a]+[p*O,q*O]
 J=[int(j==i)*O for i in range(4)]+[f.p,f.q]
 y=factors(f,16,'strict',b,t,v,v,F,J,[z*O for z in u],[z*O for z in u])
 y.row=(b,t,a,p,q,v,u)
 y.lo=int(x[0]*1000);y.hi=int(x(1)*1000)
 assert Q(y.lo,1000)==x[0] and Q(y.hi,1000)==x(1)
 return y
def massprice(f,g,k,z):
 a=f.row[2]
 return 100*k*sum(a)-(400*k-10**8)*a[(f.j-g.j)%4]-f.row[4]*z
def tree(ms,d=0):
 bad=[a for a in ms if any(x<0 for x in a)]
 if not bad:return 'tip'
 assert d<38 and all(min(a[i,j] for i in (0,a.nrows()-1) for j in (0,a.ncols()-1))>=0 for a in bad),(d,[(min(a),a.nrows(),a.ncols()) for a in bad])
 right=bad[0].ncols()>1 and d%2==1
 ch=[tree([a*L.transpose() if right else L*a for a in bad],d+1) for L in halves((bad[0].ncols() if right else bad[0].nrows())-1)]
 return '('+('right' if right else 'left')+' '+' '.join(ch)+')'
def univ(p):return integer(bern(4)*matrix([p],4))
def inputs(id):
 name,soft,l,h,k=slabs('W9')[id-1];assert not soft
 d=signed('W9',name)
 p=[patch(d,i,s,j) for i in range(len(d.K)-1) for s in [1,-1] for j in range(4)]
 return name,d,p,int(k*10**6),int(l*10**4),int(h*10**4)
head='''namespace Kuramoto.Middle
open Kuramoto.Near Kuramoto.Near.Tree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
'''
def datafile(id,P):
 O='import Kuramoto.Middle.Table\n'+head+f'namespace S{id}\n'
 for i,p in enumerate(P):O+=f'def p{i} : Patch := ⟨{p.j},{p.lo},{p.hi},\n{rowstr(p.row)}⟩\n'
 (out/f'Data{id}.lean').write_text(O+f'end S{id}\nend Kuramoto.Middle\n')
def pairtree(x,y):return tree([x.left*y.right,x.full*y.other])
def scalar(x,y,k,z):return tree([univ(massprice(x,y,k,z)+massprice(y,x,k,z)-Q(1,D))])
def emit(id):
 name,d,P,k,l,h=inputs(id);datafile(id,P)
 n=len(P);st=time.monotonic();stats=Counter();typ=f'{k} {l} {h}'
 ns=f'namespace S{id}\n';end=f'end S{id}\nend Kuramoto.Middle\n'
 s=f'import Kuramoto.Middle.Data{id}\n'+head+ns
 s+=f'def xs{n} : List Patch := []\n'
 for i in reversed(range(n)):s+=f'def xs{i} : List Patch := p{i} :: xs{i+1}\n'
 (out/f'List{id}.lean').write_text(s+end)
 parts=[]
 for start in range(0,n,4):
  pn=f'Chunk{id}_{start}';parts.append(pn)
  s=f'import Kuramoto.Middle.List{id}\n'+head+ns
  for i in range(start,min(start+4,n)):
   p=P[i];a=tree([univ(p.row[0])]);stats['b']+=1;stats['b_leaves']+=a.count('tip');ts=[]
   for q in P[i:]:
    t=pairtree(p,q);stats['pairs']+=1;stats['leaves']+=t.count('tip');lo=hi='tip'
    if p.lo==q.lo and p.hi==q.hi:
     lo=scalar(p,q,k,l*l);hi=scalar(p,q,k,h*h);stats['polar']+=2;stats['polar_leaves']+=(lo+hi).count('tip')
    ts.append('⟨'+','.join([t,lo,hi])+'⟩')
   s+=f'def ts{i} : List Tests := [\n'+',\n'.join(ts)+']\n'
   s+=f'theorem row{i} : rowOK {typ} p{i} xs{i+1} := by\n  refine ⟨{a},ts{i},?_,?_⟩ <;> decide +kernel\n'
  (out/f'{pn}.lean').write_text(s+end)
 s=''.join(f'import Kuramoto.Middle.{pn}\n' for pn in parts)+head+ns
 s+=f'theorem verified : Verified {typ} xs0 :=\n  '+''.join(f'⟨row{i},' for i in range(n))+'True.intro'+'⟩'*n+'\n'
 (out/f'Root{id}.lean').write_text(s+end)
 ks=[int(x*1000) for x in d.K[1:]]
 assert all(Q(v,1000)==x for v,x in zip(ks,d.K[1:]))
 stats.update(patches=n)
 print('CERTIFIED generated',id,name,dict(stats),'NUMERICAL seconds',time.monotonic()-st,flush=True)
 Path(f'stats{id}.json').write_text(json.dumps(dict(stats),indent=1)+'\n')
 return ks,k,l,h
if __name__=='__main__':
 for arg in sys.argv[1:]:emit(int(arg))
