"""W5 and W9 use the four cyclic rotations of (1-3k,k,k,k)."""
from prices import *
from kernels import record,code,monotonic_ns
def slabs(key):
    if key=='W5':
        return [(f'mx{i}',0,Q(l,1000),Q(h,1000),Q(b,100000)) for i,(l,h,b) in enumerate(
            [(10,21,26142),(21,39,26145),(39,56,26153),(56,73,26165),(73,89,26180),(89,106,26195)],1)]
    assert key=='W9'
    return [(f,int(f[:2]!='sx'),Q(l,10000),Q(h,10000),Q(b,10**6)) for f,l,h,b in
       [('sx1',309,390,261530),('sx2',390,470,261595),('sx3',470,560,261705),
        ('ss1',309,390,261150),('ss2',390,520,261020),('sy3',520,680,260710),
        ('ss4',680,790,260550),('ss5',790,890,260470),('ss6',890,950,260435),
        ('ss7a',950,1010,260340),('ss8b',1010,1060,260255)]]
def star(D,L,H,k):
    assert Q(1,4)<k<Q(1,3) and D.X==[1-3*k,k,k,k] and D.sym and 0<L<H
    # Simultaneous rotation sets the first vertex to 0. Check both signs.
    def side(j,s,r,z,i):
        *_,V,p,q,c=interp(D,j,s,i)
        return c+dot(V,[x-D.X[(l-r)%4] for l,x in enumerate(D.X)])+q*(D.h**2-z)
    ct=leaves=0
    for i,j,r,h,s in product(range(len(D.K)-1),range(4),range(4),(L,H),(1,-1)):
        t=side(j,s,r,h*h,i)+side((j-r)%4,s,-r,h*h,i)
        count=scalar(t,True,D.D['d'])
        if s>0:ct+=1;leaves+=count
    return ct,leaves
def witness():
    floors=[]
    for (ht,_,_,atoms),n in zip(data('W9','laws.json'),[1,2,2,3,4],strict=True):
        D=signed('W9','aj'+str(n))
        d=D.D
        assert D.soft and not D.sym and d['free']
        Y=[0]*4
        p=q=total=Q(0)
        rows=[]
        for j,u,w in atoms:
            u,w=rat(u),rat(w)
            assert 0<=j<4 and (2+abs(u))**2<8 and w>0 and u
            t=chart(j,P([u]))
            total+=w
            p+=w*t.p[0]/t.O[0]
            q+=w*t.q[0]/t.O[0]
            Y=[x+w*y[0]/t.O[0] for x,y in zip(Y,t.Y)]
            s=1 if u>0 else -1
            k=next(k for k in range(len(D.K)-1) if D.K[k]<=abs(u)<D.K[k+1])
            v=(abs(u)-D.K[k])/(D.K[k+1]-D.K[k])
            fs=signed_price(D,j,s,k)
            U=freevec(j,t.z,d['cs'],False,d['factors'][2:],d['scale'])
            rows.append(([w*f(v) for f in fs],[w*x[0] for x in U]))
        assert sum(Y)==total==1 and p==0 and q==Q(ht,1000)**2
        Z=[sum(r) for r in zip(*(u for f,u in rows),strict=True)]
        val=sum(dot(f,[*Y,q,1]) for f,u in rows)+D.res*q+dot(Z,Z)/2
        floors.append(int((val*10**9).floor()))
    assert floors==[1493,3433,8652,15789,87751]
    return floors
def run(key):
    clock=monotonic_ns()
    counts=[0,0]
    for f,soft,l,h,k in slabs(key):
        D=signed(key,f)
        assert D.soft==soft
        counts=[x+y for x,y in zip(counts,star(D,l,h,k))]
    extra=witness() if key=='W9' else []
    print('CERTIFIED',key,counts,extra)
    record(key+'-scalar',counts+extra,clock,code('core','fields','domains','prices','kernels','stars'))
if __name__=='__main__':
    for key in ['W5','W9']:run(key)
