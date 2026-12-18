"""Independent endpoint and price comparisons, then destructive tests in memory."""
from cells import *
from copy import deepcopy
def rejected(f,*args):
    try:f(*args)
    except (KeyError,ValueError,AssertionError):return 1
    raise AssertionError('mutation accepted')

def check_column(k,j):
    # Evaluate at the original interpolation nodes. Compare with the
    # chart coefficients, including the constant tilted fee, symbolically in X,z,F0.
    f,D,s,t,theta=decode('W14',k)
    homflag=hasattr(D,'Z')
    perm=[(s*w+t)%4 for w in range(4)]
    d=D.d if homflag else D.D['d']
    count=0
    for i,(l,h) in enumerate(zip(D.K,D.K[1:])):
        T=column('W14',k,i,0,j if theta is not None else 0,0)
        for u in range(8):
            sig=(-1)**u
            r=sig*(u//2)%4
            a=perm[r]
            e=s*sig
            for index in range(d+1):
                x=l+(h-l)*index/d
                n=d*i+index
                if homflag:
                    row=e*a%4 if D.sym else 2*a+(e<0)
                    b,_,*L,p,q=D.Z[row*D.n+n]
                    expected=[-x*x*L[(e*w if D.sym else w)%4] for w in perm]
                    expected.extend([-x*x*q,x*x*(m*b+q*D.H**2),0])
                    if theta is not None:
                        assert D.inc in (4,perm[j])
                        expected[0]-=D.fee*theta
                        expected[3]+=D.fee*theta
                        expected[5]-=D.fee*theta**2/2
                        expected[6]+=D.fee
                else:
                    doc=D.D
                    row=e*a%4
                    if not D.sym:row=2*row+(e<0)
                    _,_,A,B,C,p,q,c=[Q(v,doc['scale']) for v in doc['values'][row][n]]
                    C*=e if D.sym else 1
                    expected=[[-A,-C,-B,C][b] for b in perm]
                    const=c+A*D.X[0]+B*D.X[2]+C*(D.X[1]-D.X[3])+(q+D.res)*D.h**2
                    expected.extend([-q,const,0])
                for col,y in enumerate(expected):
                    assert sum(T[u*7+b,col]*x**b for b in range(5))==y
                    assert T[u*7+5,col]==0
                    assert T[u*7+6,col]==(D.res if not homflag and col==5 else 0)
                    count+=3
    return count
def run():
    clock=monotonic_ns()
    C=collect('W14')
    columns=set()
    kinds={}
    for f in names('W14'):
        if f.startswith('test/'):kinds[f]='hom'
        else:
            d=signed('W14',f).D
            kinds[f]=d.get('test','S2') if rat(d.get('s2',0)) else 'other'
    assert Counter(kinds.values())==dict(S2=9,K40=3,other=37,hom=6)
    count=0
    active=Counter()
    for V,j,L,H,W in C:
        tags=set()
        for w in W:
            for k,c in w.items():
                if auxiliary(k):continue
                columns.add((k,j if ':' in k else 0))
                if c:tags.add(kinds[decode('W14',k)[0]])
            assert any(w.get(k) for k in shift)
            T=sum((w[k]*column('W14',t,0,0,0,0) for k,t in shift.items() if k in w),QM(56,7))
            g=[0]+[w.get('s'+str(i),0) for i in range(1,4)]
            for v in V:
                A=T*moments_raw(v,L,H,j)
                for r in range(8):
                    s=(-1)**r
                    y=g[s*(r//2)%4]-dot(g,v)
                    for u,z in enumerate([y,0,0,0,0,s*w.get('sp',0),0]):
                        assert A[7*r+u,0]==A[7*r+u,1]==z
                        count+=2
        active[tuple(sorted(tags & {'K40','S2'}))]+=1
    assert count==217616 and active=={():13,('S2',):16,('K40','S2'):9}
    checks=sum(check_column(k,j) for k,j in sorted(columns))
    mutations=0
    for D in data('W14','band.json'):
        l,h,a,b=D[0]['band']
        mutations+=rejected(list,leaves([],sector(1,rat(a),rat(b)),1,l,h))
    V,j,l,h,W=C[0]
    for i in range(4):
        w=deepcopy(W)
        if i==0:w[0][next(k for k in w[0] if not auxiliary(k))]=-1
        if i==1:w[0]['s4']=-1
        if i==2:w.pop()
        if i==3:w[0]['sp']=10**50
        mutations+=rejected(mixed,'W14',V,j,l,h,w)
    assert mutations==6
    # Additional polynomial-core controls, including the two failure modes at an origin.
    assert sign(ZM([[0],[1]]),False)==1
    assert sign(ZM([[2],[-1],[2]]))==2
    mutations+=rejected(sign,ZM([[0],[1]]))
    mutations+=rejected(sign,ZM([[1,-1],[-1,1]]),False)
    mutations+=rejected(triangle,ZM([[0,1,1],[0,0,0],[1,0,0]]),2,False)
    mutations+=rejected(triangle,ZM([[0,0,1],[0,-3,0],[1,0,0]]),2,False)
    mutations+=rejected(pd,[[1,2],[2,1]])
    mutations+=rejected(pd,[[1,1],[0,1]])
    mutations+=rejected(knots,{'knots':[0,'.81']})
    mutations+=rejected(knots,{'knots':[0,'.12','.1','.83']})
    mutations+=rejected(matrix,[P([0,0,1])],1)
    print('CERTIFIED W14 endpoint coefficients',count,'base coefficient comparisons',checks,
          'columns',len(columns),'mutations rejected',mutations)
    record('controls',[count,checks,len(columns),mutations],clock,
           code('core','fields','domains','prices','kernels','cells','controls'))
def moments_raw(v,L,H,j):
    return QM([[*v,h*h,1,f0(v,j)] for h in (L,H)]).transpose()
if __name__=='__main__':run()
