"""Exact common arithmetic, signed envelopes and polarized Bernstein signs."""
if not __debug__: raise RuntimeError("Assertions required")
from flint import fmpq as Q, fmpz_mat as ZM, fmpq_mat as QM, fmpq_poly as P
from fractions import Fraction
from itertools import product, combinations, combinations_with_replacement as pairs
from functools import cache
from types import SimpleNamespace as NS
from math import comb
from pathlib import Path
from hashlib import sha256
import json

def rat(x):
    if type(x) is Q: return x
    assert type(x) in (int,str,Fraction)
    return Q(*Fraction(x).as_integer_ratio())
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def octic(t):return sum(c*t**i for i,c in enumerate([-15,-128,-208,88,470,448,288,72,9]))
m=rat('.6929077063695863')
qr=rat('.650569166944799')
a=2/(7+qr)
X0=[1-3*a,a,a,a]
ray=list(map(rat,['1.114','-1','.886','-1']))
cap=rat('.829')
assert octic((7*m-4)/(2-m))<0<octic(Q(1))
assert octic(qr-rat('1e-15'))<0<octic(qr+rat('1e-15')) and (2+cap)**2>8

HERE=Path(__file__).resolve().parent
import os
ROOT=Path(os.environ['UNIFIED_ROOT']) if os.environ.get('UNIFIED_ROOT') else HERE.parents[1]  # release: frozen packets location
pins=json.loads((HERE/'pins.json').read_bytes())
def digest(p):return sha256(p.read_bytes()).hexdigest()
@cache
def pin(key):
    ref=pins[key]
    p=ROOT/ref['file']
    assert digest(p)==ref['sha256'],key
    if p.name!='SHA256SUMS':return p
    files={}
    for row in p.read_text().splitlines():
        h,name=row.split(maxsplit=1)
        f=p.parent/name
        assert digest(f)==h and f not in files,f
        files[f]=h
    return files
def file(key,name):
    p=(ROOT/pins[key]['file']).parent/name
    assert p in pin(key),p
    return p
def data(key,name,parser=str):return json.loads(file(key,name).read_bytes(),parse_float=parser)
def pd(A):
    B=QM(A)
    assert B==B.transpose()
    for i in range(1,len(A)+1):assert QM([r[:i] for r in A[:i]]).det()>0
    return B
def lag(v):
    d=len(v)-1
    p=P([])
    for i,x in enumerate(v):
        t=P([x])
        for j in range(d+1):
            if i!=j:t*=P([-j,d])/(i-j)
        p+=t
    return p
def matrix(v,n):
    assert max(t.degree() for t in v)<=n
    return QM([[t[k] for t in v] for k in range(n+1)])
def integer(A):return A.numer_denom()[0]
@cache
def bern(n):return QM([[Q(comb(i,j),comb(n,j)) for j in range(n+1)] for i in range(n+1)])
@cache
def transform(n,r=None):
    if r is None:return integer(bern(n))
    return integer(bern(n)*matrix([P([-r,2*r])**i for i in range(n+1)],n))
@cache
def halves(n):
    L=[[comb(i,k)<<(n-i) for k in range(n+1)] for i in range(n+1)]
    return ZM(L),ZM([r[::-1] for r in L[::-1]])
class BadSign(AssertionError):pass
def sign(B,strict=True,alt=False,depth=0):
    if all(x>=strict for x in B):return 1
    n,k=B.nrows()-1,B.ncols()-1
    if depth>=(44 if alt else 22) or min(B[i,j] for i in (0,n) for j in (0,k))<strict:
        raise BadSign('bad corner or unresolved subdivision')
    if alt and k and depth%2:return sum(sign(B*R.transpose(),strict,alt,depth+1) for R in halves(k))
    if not k or alt:return sum(sign(L*B,strict,alt,depth+1) for L in halves(n))
    return sum(sign(L*B*R.transpose(),strict,alt,depth+1) for L in halves(n) for R in halves(k))
def scalar(f,strict=True,n=None,r=None):
    if n is None:n=max(0,f.degree())
    return sign(transform(n,r)*integer(matrix([f],n)),strict,r is not None)
def ring(T,d=0):
    # Exact quadratic row already proved. Its radial left subdivision is a positive multiple.
    U=ZM(T)
    for j in range(U.ncols()):U[0,j]=0
    try:return sign(U,False)
    except BadSign:
        assert d<9
        l,r=halves(T.nrows()-1)
        return sign(r*T,False)+ring(l*T,d+1)
def triangle(A,k,strict):
    n,v=A.nrows()-1,A.ncols()-1
    assert k in (0,2) and all(A[i,j]==0 for i in range(k) for j in range(k-i))
    D=ZM(n+v+1-k,v+1)
    for i in range(n+1):
        for j in range(max(0,k-i),v+1):D[i+j-k,j]=A[i,j]
    if strict:return sign(transform(n+v-k,cap)*D*transform(v,Q(1)).transpose(),True,True)
    a,b,c=D[0,0],D[0,1],D[0,2]
    assert k==2 and a>=0 and c>=0 and (b>=0 or 4*a*c>=b*b)
    return ring(transform(n+v-k)*D*transform(v).transpose())
def tensor(A,mode,origin,opp):
    if mode=='strict':return sign(A)
    if mode=='exterior' or origin and A[0,0]==A[1,0]==A[0,1]==0:
        return sum(triangle(B,0 if opp and mode=='exterior' else 2,mode=='exterior')
                   for B in (A,A.transpose()))
    return sign(transform(A.nrows()-1)*A*transform(A.ncols()-1).transpose(),False)

def chart(j,z):
    H=1+z*z/4
    C=2-H
    c,s=[(C,z),(-z,C),(-C,-z),(z,-C)][j]
    return NS(j=j,z=z,H=H,O=H**4,c=c*H**3,s=s*H**3,
              p=C*z*(C*C-z*z),q=C*C*z*z,Y=[y*y*(H+y)*H/2 for y in (c,s,-c,-s)])
def factors(t,n,mode,b,tau,v,Gv,F,J,u,Su,opp=0,fee=0,inc=4):
    """R = F.J' + J.F' - Su.u'. F,J,u,Su already include O.
    Append -K and -cut to that factorization. Clear each side by a positive scale."""
    assert len(F)==len(J) and len(u)==len(Su) and opp>=0 and fee>=0 and inc in (2,4)
    L=F+J+[-x for x in Su]
    R=J+F+u
    def columns(A,d):
        B=matrix(A,d)
        return integer(bern(d)*B if mode=='strict' else B)
    t.left=columns(L,n)
    t.right=columns(R,n).transpose()
    O,c,s,z=t.O,t.c,t.s,t.z
    g=dot(v,Gv)
    L+=[b*O,O,tau*c,tau*s,c,s,g*c,g*s,c,s]
    R+=[-O,-b*O,-s,c,tau*s,-tau*c,-c,-s,-g*c,-g*s]
    for x,y in zip(v,Gv):
        L.extend([2*x*c,2*x*s])
        R.extend([y*c,y*s])
    if opp or fee:
        # One opposing sheet and two possible incident edges per sheet.
        E=[O*int(i==t.j) for i in range(4)]
        L+=[-(opp+2*fee)*E[(i+2)%4] for i in range(4)]
        R+=E
        if fee:
            d=t.H**3
            for i in range(4):
                a0=-fee*d/2 if (i-t.j)%2 and inc in (t.j,i,4) else P([])
                a1=d if i==t.j else P([])
                L.extend([a0*z*z,-2*z*a0,a0])
                R.extend([a1,a1*z,a1*z*z])
    if mode=='exterior':
        n+=2
        L,R=([x*t.H for x in col] for col in (L,R))
    t.full=columns(L,n)
    t.other=columns(R,n).transpose()
    return t
def envelope(patches,mode,subset=None):
    counts=[0,0,0]
    audit=[0,0,0]
    for i,t in enumerate(patches):
        for f in t.tests:
            add=scalar(f,mode!='weak',max(1,f.degree()) if mode=='strict' else None,
                       cap if mode=='exterior' else None)
            counts[2]+=add
            if subset is None or subset(t,None):audit[2]+=add
        for w in patches[i:]:
            for k,B in enumerate([t.left*w.right,t.full*w.other]):
                add=tensor(B,mode,t.origin and w.origin,k and (t.j-w.j)%4==2)
                counts[k]+=add
                if subset is None or subset(t,w):audit[k]+=add
    return counts,audit

def weights(W,n,identity=()):
    assert len(W)==n and n
    for w in W:
        assert type(w)==dict and all(type(c)==int and (k in identity or c>=0) for k,c in w.items())
        assert any(k not in identity and c>0 for k,c in w.items())
    return sorted(set().union(*W))
def polar(tables,V,charts,dim,B=None,upper=None):
    """Each table has one block of dim rows per chart. V contains the
    moment columns, in vertex-major order, with e common parameter corners."""
    n=len(tables)
    e,rem=divmod(V.ncols(),n)
    assert not rem and e
    rows=charts*dim
    if upper is not None:
        assert e==2 and len(upper)==n
        tables=tables+upper
    assert all(T.nrows()==rows and T.ncols()==V.nrows() for T in tables)
    A=integer(QM(len(tables)*rows,V.nrows(),[x for T in tables for x in T]))*V
    offsets=[(rows*(i+s),e*k+r,rows*(k+s),e*i+r)
             for i,k in pairs(range(n),2) for r in range(e)
             for s in [r*n if upper is not None else 0]]
    N=charts*len(offsets)
    Y=ZM(dim,N,[A[i+t,j]+A[k+t,l] for p in range(dim) for t in range(p,rows,dim)
                for i,j,k,l in offsets])
    if B is None:
        assert all(x>0 for x in Y)
        return N*dim,N*dim
    T=B*Y
    bad={i%N for i,x in enumerate(T) if x<=0}
    extra=sum(sign(ZM(T.nrows(),1,[T[i,j] for i in range(T.nrows())]))-1 for j in bad)
    return N,N+extra
