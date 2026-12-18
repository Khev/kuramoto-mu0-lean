"""Untrusted W5 proof search / source emitter. Run with python -B."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from stars import *
from collections import Counter
import argparse
out=Path('lean/Kuramoto/Near')
D=10**24
def intval(x):
    a=int((x*D+Q(1,2)).floor())
    return a
def qp(p):
    assert p.degree()<=4
    return P([Q(intval(p[i]),D) for i in range(5)])
def polystr(p):
    return '⟨'+','.join(str(intval(p[i])) for i in range(5))+'⟩'
def rs(q):
    return 'fun i => (['+','.join(map(polystr,q))+'] : List Poly4).getD i default'
def rowstr(a):
    b,t,A,p,d,v,u=a
    return '⟨'+',\n'.join([polystr(b),polystr(t),'!['+','.join(map(polystr,A))+']',polystr(p),polystr(d),rs(v),rs(u)])+'⟩'
def patch(d,k,e,j):
    x=e*P([d.K[k],d.K[k+1]-d.K[k]])
    b,t,L,p,q,c=interp(d,j,e,k)
    a=[qp(c+dot(L,d.X)+(q+d.res)*d.h**2-u) for u in L]
    R=d.D
    v=list(map(qp,vectors(j,x,4,True,R['factors'][:2],R['scale'])))
    u=list(map(qp,vectors(j,x,3,False,R['factors'][2:],R['scale'])))
    assert len(v)==19 and len(u)==12
    b,t,p,q=map(qp,(b,t-x,p,q))
    f=chart(j,x)
    O=f.O
    F=[(m*b-i)*O for i in a]+[p*O,q*O]
    J=[int(j==i)*O for i in range(4)]+[f.p,f.q]
    y=factors(f,16,'strict',b,t,v,v,F,J,[z*O for z in u],[z*O for z in u])
    y.row=(b,t,a,p,q,v,u)
    y.lo=int(x[0]*1000);y.hi=int(x(1)*1000)
    assert Q(y.lo,1000)==x[0] and Q(y.hi,1000)==x(1)
    return y
def massprice(f,g,k,z):
    a=f.row[2]
    return 10*k*sum(a)-(40*k-10**6)*a[(f.j-g.j)%4]-f.row[4]*z
def tree(ms,d=0):
    bad=[a for a in ms if any(x<0 for x in a)]
    if not bad:return 'tip'
    assert d<38 and all(min(a[i,j] for i in (0,a.nrows()-1) for j in (0,a.ncols()-1))>=0 for a in bad)
    def ch(right):
        return [tree([a*L.transpose() if right else L*a for a in bad],d+1)
            for L in halves((bad[0].ncols() if right else bad[0].nrows())-1)]
    right=bad[0].ncols()>1 and d%2==1
    return '('+('right' if right else 'left')+' '+' '.join(ch(right))+')'
def univ(p):
    return integer(bern(4)*matrix([p],4))
def inputs(id):
    name,_,l,h,k=slabs('W5')[id-1]
    d=signed('W5',name)
    p=[patch(d,i,s,j) for i in range(len(d.K)-1) for s in [1,-1] for j in range(4)]
    return d,p,int(k*10**5),int(l*1000),int(h*1000)
head='''namespace Kuramoto.Near
open Kuramoto.Near.Tree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
'''
def datafile(id,P,k,l,h):
    O='import Kuramoto.Near.Arithmetic\n'+head+f'namespace W{id}\n'
    for i,p in enumerate(P):
        O+=f'def p{i} : Patch := ⟨{p.j},{p.lo},{p.hi},\n{rowstr(p.row)}⟩\n'
    O+=f'end W{id}\nend Kuramoto.Near\n'
    (out/f'Data{id}.lean').write_text(O)
def pairtree(x,y):
    return tree([x.left*y.right,x.full*y.other])
def scalar(x,y,k,z):
    return tree([univ(massprice(x,y,k,z)+massprice(y,x,k,z)-Q(1,D))])
def probe(id,P,k,l,h):
    O=f'import Kuramoto.Near.Data{id}\n'+head+f'namespace W{id}\n'
    for i,j in [(0,0),(0,1),(23,25),(32,39)]:
        if j>=len(P):continue
        a=pairtree(P[i],P[j])
        print(i,j,a.count('tip'))
        O+=f'theorem pr{i}_{j} : test (fun x y => pairCheck 960 x y p{i} p{j}) {a} = true := by decide +kernel\n'
    O+=f'theorem sc : test (fun x _ => scalarCheck 300 x p0 p1 {k} {l*l}) {scalar(P[0],P[1],k,l*l)} = true := by decide +kernel\n'
    O+=f'end W{id}\nend Kuramoto.Near\n'
    (out/'Probe.lean').write_text(O)
if __name__=='__main__':
    id=int(sys.argv[1])
    d,P,k,l,h=inputs(id)
    datafile(id,P,k,l,h)
    if len(sys.argv)==2:probe(id,P,k,l,h)
