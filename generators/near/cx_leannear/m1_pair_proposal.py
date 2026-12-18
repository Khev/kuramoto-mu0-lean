"""Untrusted exact subdivision proposals for M1 integer factor products."""
from m1_factor_data import *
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

def pilot(d,p,q):
 _,_,dl,l,_,_=make(d,p);_,_,_,_,dr,r=make(d,q)
 arithname=f'M1ArithmeticPilot{d}_{p}' if p==q else f'M1ArithmeticPilot{d}_{p}_{q}'
 s=f'import Kuramoto.Near.M1FactorInts{d}_{p}\n'
 if q!=p:s+=f'import Kuramoto.Near.M1FactorInts{d}_{q}\n'
 s+=head
 tri=bool(raw[d][p].x(0)==raw[d][q].x(0)==0)
 for n in [15,33]:
  A=matrix(l,r,n)
  for rev in range(2 if tri else 1):
   B=A.transpose() if rev else A
   tr,leaves,dep=propose(B,tri)
   ll,rr=(r,l) if rev else (l,r)
   w=width(ll,rr,n,leaves,tri)
   fname=f'pilot_sign{d}_{p}_{q}_{n}_{rev}'
   L=f'(Factors{d}_{q}.right.getD · [])' if rev else f'(Factors{d}_{p}.left.getD · [])'
   R=f'(Factors{d}_{p}.left.getD · [])' if rev else f'(Factors{d}_{q}.right.getD · [])'
   s+=f'theorem {fname} : Bilinear.'+('triCheck' if tri else 'rectCheck')+f' {w} {n} {L} {R} {lean_tree(tr)} = true := by decide +kernel\n'
   print('NUMERICAL proposal',fname,'leaves',len(leaves),'depth',dep,'w',w,flush=True)
 (out/(arithname+'.lean')).write_text(s+end)
 s=f'import Kuramoto.Near.M1FactorData{d}_{p}\nimport Kuramoto.Near.{arithname}\n'
 if q!=p:s+=f'import Kuramoto.Near.M1FactorData{d}_{q}\n'
 s+=head
 s+=f'theorem pilot_pair{d}_{p}_{q} (u v : ℝ) (hu : u ∈ UnitI) (hv : v ∈ UnitI) :\n    0 ≤ localCap {d} {p} {q} u v ∧ localKernel {d} {p} {q} u v+14/10000*localOpp {p} {q} ≤ localCap {d} {p} {q} u v := by\n'
 s+=f'  apply Factors{d}_{p}.certificate.pair_sound Factors{d}_{q}.certificate\n'
 for n in [15,33]:
  if tri:
   s+=f'  · exact Bilinear.triangle_cover (Bilinear.triangle pilot_sign{d}_{p}_{q}_{n}_0) (Bilinear.triangle pilot_sign{d}_{p}_{q}_{n}_1) u hu v hv\n'
  else:s+=f'  · exact Bilinear.rectangle pilot_sign{d}_{p}_{q}_{n}_0 u hu v hv\n'
 (out/f'M1PairPilot{d}_{p}_{q}.lean').write_text(s+end)
if __name__=='__main__':pilot(*map(int,sys.argv[1:]))
