"""Untrusted homogeneous factor and sign proposals. Run with python -B."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
import fields as c
from math import lcm
from pathlib import Path
import json
from functools import cache
out=Path('lean/Kuramoto/Envelope')
als=json.load(open('../cx_leanmid/field-aliases.json'))
def packet(tag,key='H106'):
 return c.hom(key,next(f for f,t in als[key].items() if t==tag))

def clear(polys):
 d=lcm(*(int(q.q) for f in polys for q in f))
 assert max(f.degree() for f in polys)<=16
 return d,[[int(q*d) for q in f] for f in polys]

def make(D,i):
 k=i%(len(D.K)-1);j,b=divmod(i//(len(D.K)-1),2);s=1-2*b
 z=s*c.P([D.K[k],D.K[k+1]-D.K[k]])
 t=c.chart(j,z);O=t.O
 beta,tau,A,p,q=c.interp(D,j,s,k)
 beta*=z*z;tau=-z+z*z*tau
 v,gv,u,su=c.features(j,z,D.G,D.S)
 E=[int(i==j)*O for i in range(4)]
 F=[O*z*z*l for l in A]+[O*z*p,O*z*z*q]
 J=E+[t.p,t.q-D.H**2*O]
 L=F+J+[-O*x for x in su]
 R=J+F+[O*x for x in u]
 m=len(L)
 g=c.dot(v,gv)
 L += [beta*O,O,tau*t.c,tau*t.s,t.c,t.s,g*t.c,g*t.s,t.c,t.s]
 R += [-O,-beta*O,-t.s,t.c,tau*t.s,-tau*t.c,-t.c,-t.s,-g*t.c,-g*t.s]
 for h in [t.c,t.s]:
  L += [2*x*h for x in v];R += [x*h for x in gv]
 L += [-(D.om+2*D.fee)*E[(i+2)%4] for i in range(4)]
 R += E
 H=t.H**3
 for x,y in [(z*z,1),(-2*z,z),(1,z*z)]:
  L += [(-D.fee/2)*H*x if (i-j)%2 and D.inc in (j,i,4) else c.P([]) for i in range(4)]
  R += [H*y if i==j else c.P([]) for i in range(4)]
 assert m==12+len(D.S) and len(R)==len(L)==m+10+2*len(D.G)+16
 return (*clear(L),*clear(R))
# Subdivision and integer arithmetic from cx_leannear/m1_pair_proposal.py,
# compatible with Kuramoto.Near.M1Bilinear.
from functools import lru_cache
from math import comb

@lru_cache(None)
def trans(base,out,i,d):
 return c.ZM(out+1,base+1,[sum(comb(k,h)*i**(k-h)*d**(base-k)*comb(out-h,j-h)
  for h in range(min(k,j)+1)) for j in range(out+1) for k in range(base+1)])

def matrix(l,r,n):
 L=c.ZM(17,n,[l[k][i] if i<len(l[k]) else 0 for i in range(17) for k in range(n)])
 R=c.ZM(n,17,[r[k][i] if i<len(r[k]) else 0 for k in range(n) for i in range(17)])
 return L*R

def quadratic(a,b,c0):return a>=0 and c0>=0 and (b>=0 or b*b<=4*a*c0)

def radial(A):
 B=c.ZM(33,17)
 for i in range(17):
  for j in range(17):B[i+j,j]+=A[i,j]
 return B

def propose(A,tri=False):
 baseX,baseY,outX,outY=(32,16,36,18) if tri else (16,16,16,16)
 if tri:A=radial(A)
 maxdepth=0;leaves=[]
 def go(ai,ad,bi,bd,depth):
  nonlocal maxdepth
  maxdepth=max(maxdepth,depth)
  T=trans(baseX,outX,ai,ad)*A*trans(baseY,outY,bi,bd).transpose()
  aa=bb=cc=0
  if tri and ai==0 and all(A[i,j]==0 for i in [0,1] for j in range(A.ncols())):
   # Exact degree-two row, after the current angular affine substitution.
   a0=A[2,0]*ad**30*bd**16+A[2,1]*ad**30*bi*bd**15+A[2,2]*ad**30*bi*bi*bd**14
   b0=A[2,1]*ad**30*bd**15+2*A[2,2]*ad**30*bi*bd**14
   c0=A[2,2]*ad**30*bd**14
   aa,bb,cc=int(a0),int(2*a0+b0),int(a0+b0+c0)
   if quadratic(aa,bb,cc):
    for j in range(19):
     T[2,j]-=sum(q*comb(16,j-k) for k,q in enumerate([aa,bb,cc]) if 0<=j-k<=16)
   else:aa=bb=cc=0
  if min(T)>=0:
   leaves.append((ai,ad,bi,bd,aa,bb,cc))
   return ('leaf',aa,bb,cc)
  if depth>=40:raise RuntimeError(('unresolved',depth,ai,ad,bi,bd,min(T)))
  axis=depth%2
  if axis==0:return ('splitX',go(2*ai,2*ad,bi,bd,depth+1),go(2*ai+1,2*ad,bi,bd,depth+1))
  return ('splitY',go(ai,ad,2*bi,2*bd,depth+1),go(ai,ad,2*bi+1,2*bd,depth+1))
 tree=go(0,1,0,1,0)
 return tree,leaves,maxdepth

def lean_tree(t):
 if t[0]=='leaf':return '(Bilinear.SignTree.leaf '+ ' '.join(str(q) if q>=0 else '('+str(q)+')' for q in t[1:])+')'
 return '(Bilinear.SignTree.'+t[0]+' '+lean_tree(t[1])+' '+lean_tree(t[2])+')'

def mag(poly,u,a):return sum(abs(v)*u**i*a**(16-i) for i,v in enumerate(poly))
def width(l,r,n,leaves,tri):
 maxmag=0
 for ai,ad,bi,bd,aa,bb,cc in leaves:
  if tri:
   m=sum(mag(l[k],2*ai+1,2*ad)*mag(r[k],(2*ai+1)*(2*bi+1),4*ad*bd) for k in range(n))*64
   m+=(abs(aa)+abs(bb)+abs(cc))*65536
  else:m=sum(mag(l[k],2*ai+1,2*ad)*mag(r[k],2*bi+1,2*bd) for k in range(n))
  maxmag=max(maxmag,m)
 return maxmag.bit_length()+1

def ints(rows):
 return 'integerColumns% "'+'|'.join(','.join(map(str,f)) for f in rows)+'"'

def start(tag):
 return f"""namespace Kuramoto.Middle.Fields.{tag}.Signs
open Kuramoto.Near Kuramoto.Near.Central.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
def end(tag):return f'end Kuramoto.Middle.Fields.{tag}.Signs\n'
def defs(i,row):
 dl,l,dr,r=row
 return f"""def dl{i} : ℤ := {dl}
def dr{i} : ℤ := {dr}
def left{i} : List (List ℤ) := {ints(l)}
def right{i} : List (List ℤ) := {ints(r)}
"""
def pair(D,rows,i,j):
 l=rows[i][1];r=rows[j][3]
 m=12+len(D.S)
 P=[]
 for n in [m,len(l)]:
  A=matrix(l,r,n)
  tri=False
  if i%(len(D.K)-1)==j%(len(D.K)-1)==0:
   tri=min(trans(16,16,0,1)*A*trans(16,16,0,1).transpose())<0
  for rev in range(2 if tri else 1):
   B=A.transpose() if rev else A
   tr,leaves,dep=propose(B,tri)
   ll,rr=(r,l) if rev else (l,r)
   w=width(ll,rr,n,leaves,tri)
   P.append(dict(i=i,j=j,n=n,t=tr,w=w,tri=tri,rev=rev,dep=dep,count=len(leaves)))
 return P

def chk(p):
 i,j,n,w=p['i'],p['j'],p['n'],p['w']
 l,r=f'(left{i}.getD · [])',f'(right{j}.getD · [])'
 if p['rev']:l,r=r,l
 op='triCheck' if p['tri'] else 'rectCheck'
 return f"Bilinear.{op} {w} {n} {l} {r} {lean_tree(p['t'])}"

def pilot():
 tag='F87';D=packet(tag)
 rows=[make(D,i) for i in range(40)]
 print(len(D.G),len(D.S),len(rows[0][1]))
 s='import Kuramoto.Envelope.Read\nimport Kuramoto.Near.M1Bilinear\n'+start(tag)
 s+=''.join(defs(i,rows[i]) for i in [0,1,2,3,4,5,6,7,8,9,10])
 (out/'PilotInts.lean').write_text(s+end(tag))
 for case in ['Rect','Tri']:
  s='import Kuramoto.Envelope.PilotInts\n'+start(tag)
  ps=sum([pair(D,rows,0,j) for j in (range(1,10) if case=='Rect' else [0,5,10])],[])
  for i,p in enumerate(ps):
   s+=f"theorem pilot{i} : {chk(p)} = true := by decide +kernel\n"
  print(case,[(p['tri'],p['n'],p['w'],p['count']) for p in ps])
  (out/f'Pilot{case}.lean').write_text(s+end(tag))
if __name__=='__main__':pilot()
