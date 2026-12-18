"""M1. Weak envelopes, retained square, projected mass tetrahedra."""
from fields import *
from kernels import record,code,monotonic_ns
eps=rat('1e-12')
alpha,gamma,eta=rat('.23'),rat('.004'),rat('1e-7')
H=rat('.0101')
tiles=['OIBA','OIBM','IJBA','IJBM','JFBA','JFBM','FMBL','FLBC','FADB']
def dyadic(s):
    # Exact nearest binary significand, ties to even, on the normal input range.
    r=Fraction(s)
    if not r:return Q(0)
    x=abs(r)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    k-=x<Fraction(2)**k
    assert -1022<=k<1023
    u=Fraction(2)**(k-52)
    N=round(r/u)
    assert 2**52<=abs(N)<=2**53 and abs(r-N*u)*2<=u
    return rat(N*u)
def patchset(name):
    d=data('M1',name+'.json',dyadic)
    K=knots(d)
    H0=rat(d['H'])
    assert d['d']==2 and K[-1]<rat('.83') and H0>0
    D=d['b']
    B,L,T,R,M=([list(map(rat,row)) for row in [D['B'],D['K']]],D['L'],D['H'],D['Q'],D['E'])
    B,kappa=B
    t=M[1][1]/(1-M[0][0])
    vx=(1-t*t)/(1+t*t)
    vy=2*t/(1+t*t)
    assert vx**2+vy**2==1
    E=[[-vx,0],[0,vy],[vx,0],[0,-vy]]
    C=[[2-x for x in r] for r in R]
    assert len(C)==4
    W=pd(C).inv().tolist()
    pd([[x-2*int(i==j) for i,x in enumerate(r)] for j,r in enumerate(C)])
    nodes=[l+(h-l)*k/2 for l,h in zip(K,K[1:]) for k in (0,1)]+[K[-1]]
    n=len(nodes)
    assert len(B) in (4,8) and len(d['sol'])==len(B)*n*13+1
    Y=[[[rat(d['sol'][(l*n+i)*13+k])*(300 if k==6 else 1)/(rat('.15')+x)
          for k in range(13)] for i,x in enumerate(nodes)] for l in range(len(B))]
    for i,s,k in product(range(4),(1,-1),range(len(K)-1)):
        j=s*i%4
        r=i if len(B)==4 else 2*i+(s<0)
        for lo,hi in ([(0,Q(1,5)),(Q(1,5),1)] if i==k==0 else [(0,1)]):
            u=P([lo,hi-lo])
            x=K[k]+(K[k+1]-K[k])*u
            assert 0<=x(0)<x(1)<rat('.83')
            z=s*x
            y=[lag(v)(u) for v in zip(*Y[r][2*k:2*k+3])]
            v=[E[j][h]+L[j][h]*z+x*x*y[7+h]*(s if h else 1) for h in range(2)]
            U=[s*x*x*y[9+s*w%4] for w in range(4)]
            WU=[dot(row,U) for row in W]
            tau=-z-s*kappa[r]*x*x+s*x**3*y[1]
            b=B[r]+x*y[0]
            h=[T[r][s*w%4]+x*y[2+s*w%4] for w in range(4)]
            if i==k==lo==0:
                h[3*s%4]+=rat(d.get('bump',2))*x
                h[s%4]+=rat(d.get('other',0))*x
            t=chart(j,z)
            t.origin=k==0
            t.x,t.H0,t.b,t.h,t.d=x,H0,b,h,y[6]
            t.tests=[b,8-sum(h[1:])+3*h[0],250-x*t.d,Q(36,25)*x**4-dot(WU,WU)]
            t.tests.extend(10+e*(f-h[0]) for f,e in product(h[1:],[-1,1]))
            O=t.O
            ind=[int(j==w) for w in range(4)]
            F=[x*x*(f+eps-x*t.d*H0**2)*O for f in h]+[x**3*t.d*O]
            F.extend(2*O*U[w]+R[j][w]*t.p for w in range(4))
            J=[e*O for e in ind]+[t.q]+[e*t.p for e in ind]
            yield factors(t,16,'weak',x*x*b,tau,v,v,F,J,[O*f for f in U],[2*O*f for f in WU],rat('.0014'))
def positive(f):return scalar(f,False)
def constants():
    mu=m
    h0=rat('1e-8')
    R=rat('.0065')
    assert abs(2-5*a-mu)<Q(1,10**15)
    assert Q(19,100)<X0[0]-3*Q(61,10000) and a+Q(61,10000)<Q(268,1000)
    Z=Q(11,4)*H**2
    assert Z<Q(281,10**6)
    assert (Q(33,100)+Q(165,100)*Q(54,100))*Z+Q(1,10**15)<R-Q(61,10000)
    assert Q(165,100)*8*H**2<Q(14,10000)
    assert Q(165,100)*8*Z<1
    assert Q(3,2)*8*(alpha+Q(165,100)*Q(54,100))*Z<gamma
    assert Q(16,1000)>alpha*8*(Q(6,1000)+Q(11,4)*Q(6,1000)**2)+gamma*Q(83,100)+3*eps/h0
    assert eta>=2*eps and eps>rat('8e-15')
    r=rat
    Poly=P
    pi=Q(22,7)
    assert Q(157,100)*r('.54')>r('.27')+pi*r('1.08')/6
    x=Poly([0,r('.829')]);c=1-x*x/4;D=1+x*x/4
    assert (1+r('.829')/2)**2>2
    assert positive(Q(11,4)*c**2-D**4)
    assert positive(x*x*D**2-x*D**2+x*c)
    assert positive(Q(3,2)*x**4*D**4-(D**4-c**2)*x**2)
    assert positive((D**4-c**2)*x**2-Q(5,6)*x**4*D**4)
    assert positive((Q(5,4)*x*x-x)*D**4+c*x*(c**2-x**2))
    # Mass plane slack and slope constants
    b=r('.0061');W=X0[0];mref=2-5*a
    assert W-3*b>r('.19') and W+3*b<r('.268') and r('.255')<a-b<a+b<r('.268')
    assert 0<mref*r('.89')-4*a+2*W<r('.003') and 2*W-mref*r('.60')>r('4.488')*r('.002')
    assert mref-2*a+2*W-2*a*r('1.075')-r('5.15')*b>0
    assert 2*(a-b)>r('.51') and mref-4*b>r('.66')
    for slope,k in [(r('.66'),r('1.89')),(r('.51'),r('2.50'))]:
        for cost,res in [(r('.33'),r('.405')),(r('.23'),r('.28')),(r('1.65'),2)]:
            assert cost*(k*slope-r('.003'))>res
    assert r('.268')+2*(Q(25,10)**2)*r('.281e-3')<r('.28')
def det(a,b,c):
    return (a[0]*(b[1]*c[2]-c[1]*b[2])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def tiling():
    A=[[1,0,1],[-1,0,1],[0,-1,0],[0,0,-1],[-89,100,60],[-60,40,43]]
    ZERO=Q(0)
    rhs=[Q(65,10000)]*3+[ZERO]*3
    pts={}
    for I in combinations(range(6),3):
        cols=list(zip(*(A[i] for i in I)))
        den=det(*cols)
        if not den:continue
        y=tuple(rhs[i] for i in I)
        v=tuple(det(*[y if j==k else cols[j] for j in range(3)])/den for k in range(3))
        slacks=[t-sum(a*x for a,x in zip(row,v)) for row,t in zip(A,rhs)]
        if min(slacks)>=0: pts[tuple(i for i,s in enumerate(slacks) if s==0)]=v
    labels=[(0,2,3),(0,2,5),(0,3,4),(0,4,5),(2,3,5),(3,4,5)]
    assert set(labels)==set(pts)
    V=dict(zip('BDCFAO',[pts[q] for q in labels]))
    for letter,k in zip('ML',[1,2]):V[letter]=tuple(t*k/400/rhs[0] for t in V['C'])
    for letter,f in zip('IJ',[Q(1,5),Q(12,25)]):V[letter]=tuple(t*f for t in V['F'])
    assert all(sum(x*a for x,a in zip(v,row))<=b for v in V.values() for row,b in zip(A,rhs))
    def vol(s):
        return det(*[tuple(x-y for x,y in zip(V[i],V[s[0]])) for i in s[1:]])
    # In the plane e=0, O,A,B,C form a quadrilateral split by OB.
    assert vol('FOAB')*vol('FOCB')<0 and vol('FAOC')*vol('FABC')<0
    faces=[{c for c,L in zip('BDCFAO',labels) if k in L} for k in range(6)]
    assert [p for p in faces if 'F' not in p and len(p)>=3]==[set('ABD'),set('OABC')]
    reference=sum(abs(vol(s)) for s in ('FADB','FOAB','FOBC'))
    def separated(a,b):
        for tri in combinations(set(a+b),3):
            z=lambda c: vol((*tri,c))
            sa,sb=list(map(z,a)),list(map(z,b))
            if any(sa) and (min(sa)>=0>=max(sb) or min(sb)>=0>=max(sa)):return True
        return False
    assert len(tiles)==9 and all(vol(t) for t in tiles)
    assert all(separated(a,b) for a,b in combinations(tiles,2))
    assert sum(abs(vol(t)) for t in tiles)==reference
    def masses(r,v,e):
        X=[x+y for x,y in zip(X0,[2*r-v,-r+e,v,-r-e])]
        assert sum(X)==1 and min(X)>0
        return X
    return {k:masses(*v) for k,v in V.items()}

def run():
    clock=monotonic_ns()
    constants()
    X=tiling()
    d=data('M1','cover.json')
    rows=d['rows']
    cases=[(s,l,h) for s in tiles for l,h in ([(0,60),(60,90),(90,101)] if 'O' in s else [(0,101)])]
    assert [(r['tile'],r['lo'],r['hi']) for r in rows]==cases
    D=[]
    sizes={}
    for name in d['names']:
        patches=list(patchset(name))
        counts,_=envelope(patches,'weak')
        sizes[name]=sum(counts[:2])
        print('CERTIFIED',name,sizes[name],flush=True)
        D.append(patches)
    assert len(sizes)==len(D)==15 and all(len(p)==42 for p in D)
    for r in rows:
        assert len(r['w'])==4 and len(r['k'])==10
        for w in r['w']:
            assert len(w)==len(D) and sum(w)>0 and all(type(i)==int and i>=0 for i in w)
        assert all(type(k)==int and k>=0 for k in r['k'])
    total=0
    for Z in zip(*D,strict=True):
        t=Z[0]
        x=t.x
        assert all((z.j,z.z,z.x)==(t.j,t.z,t.x) for z in Z)
        for endpoint in (0,60,90,101):
            z2=Q(endpoint,10000)**2
            def gap(y,V):return m*y.b-dot(y.h,V)+x*y.d*(y.H0**2-z2)
            B=[gap(y,X0)+eps-rat('.016')*x for y in Z]
            A={k:[gap(y,V)-alpha*z2*(sum(y.h[1:])-3*y.h[0])-gamma*x*x-eta for y in Z]
               for k,V in X.items()}
            for r in rows:
                if endpoint not in (r['lo'],r['hi']):continue
                W=r['w']
                s=r['tile']
                for k,(i,j) in zip(r['k'],((i,j) for i in range(4) for j in range(i+1)),strict=True):
                    if s[i]==s[j]=='O' and r['lo']==0:
                        assert k==0
                        f=dot(W[i],B)
                    else:
                        f=dot(W[i],A[s[j]])+dot(W[j],A[s[i]])
                        if k:f=f*x*x*t.O-Q(k,10000)*(t.q-z2*t.O)
                    positive(f)
                    total+=1
    assert total==10920
    record('M1',[sizes,27090,len(rows),total],clock,code('core','fields','kernels','central'))
if __name__=='__main__':run()
