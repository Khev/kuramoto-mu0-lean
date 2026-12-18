"""Decode W/L/H/M/U fields. The same rows feed the pair and scalar checks."""
from core import *

def knots(d):
    K=tuple(map(rat,d['knots']))
    assert K[0]==0 and K[-1]>=cap and all(x<y for x,y in zip(K,K[1:]))
    return K
def grams(d,bump,zero=False):
    G,S=([[rat(x) for x in row] for row in d[k]] for k in ['G','S'])
    assert len(G)%4==2 and len(S)%4==0 and len(S)>=4
    if zero:G[0][1]=G[1][0]=Q(0)
    for A in (G,S):
        for i,row in enumerate(A):row[i]+=bump
        pd(A)
    assert G[0][1]==0
    tr=G[0][0]+G[1][1]
    return [[x/tr for x in row] for row in G],S
def features(j,z,G,S):
    E=[int(i==j) for i in range(4)]
    h,g=len(S),len(G)-2
    A=[z**(i//4+1)*E[i%4] for i in range(max(g,h))]
    v=[P([E[0]-E[2]]),P([E[1]-E[3]])]+A[:g]
    u=A[:h]
    return v,[dot(b,v) for b in G],u,[dot(b,u) for b in S]
@cache
def hom(key,f):
    d=data(key,f+'.json')
    K=knots(d)
    G,S=grams(d,rat('1e-8'))
    H,om,fee=map(rat,(d['H'],d['omega'],d.get('fee',0)))
    inc=d.get('inc',4)
    k=d['d']
    Z=[[rat(v) for v in row] for row in d['Z']]
    n=k*(len(K)-1)+1
    assert k in (1,2) and K[-1]==cap and 0<H<1 and 0<=om<1 and fee>=0 and inc in (2,4)
    assert len(Z) in (4*n,8*n) and all(len(r)==8 for r in Z)
    return NS(K=K,G=G,S=S,H=H,om=om,fee=fee,inc=inc,d=k,Z=Z,n=n,sym=len(Z)==4*n)
@cache
def signed(key,f):
    d=data(key,f+'.cert')
    h,la,res=map(rat,(d['h'],d['lambda'],d['reserve']))
    X=list(map(rat,d['center'])) if 'center' in d else [x+h*la*r for x,r in zip(X0,ray)]
    K=knots(d)
    soft=rat(d.get('soft',0))
    sym=len(d['values'])==4
    assert key=='L31' or sym!=bool(d.get('asym'))
    assert soft in (0,1) and h>0 and res>0 and len(X)==4 and sum(X)==1 and min(X)>0
    assert (not sym or X[1]==X[3]) and len(d['values'])==(4 if sym else 8)
    assert d['d'] in (2,3) and len(d['factors'])==4 and type(d['scale'])==int and d['scale']>0
    return NS(K=K,h=h,X=X,res=res,soft=soft,sym=sym,D=d)
def interp(D,j,s,k):
    if hasattr(D,'Z'):
        i=(s*j%4 if D.sym else 2*j+(s<0))*D.n+k*D.d
        b,t,*L,p,q=map(lag,zip(*D.Z[i:i+D.d+1]))
        w=s if D.sym else 1
        return b,w*t,[L[w*i%4] for i in range(4)],p,q
    d=D.D
    i=s*j%4
    n=d['d']
    y=d['values'][i if D.sym else 2*i+(s<0)][n*k:n*k+n+1]
    assert len(y)==n+1 and all(len(r)==8 and all(type(x)==int for x in r) for r in y)
    b,t,A,B,C,p,q,c=[lag([Q(x,d['scale']) for x in r]) for r in zip(*y)]
    if D.sym:t,C,p=t*s,C*s,p*s
    return b,t,[A,C,B,-C],p,q,c
def vectors(l,z,order,eta,factors,scale):
    e=[int(j==l) for j in range(4)]
    plus=[e[0],e[2],e[1]+e[3]]
    minus=[e[1]-e[3]]
    v=[]
    for pa,F in zip([1,-1],factors):
        f=[]
        if eta:f.append(P([e[2]-e[0] if pa==1 else e[1]-e[3]]))
        if eta and pa==1 and len(F)==len(f)+sum(1 if j%2 else 3 for j in range(1,order+1))+1:f.append(P([e[0]+e[2]]))
        for i in range(1,order+1):
            f.extend(z**i*j for j in (plus if (-1)**i==pa else minus))
        assert len(F)==len(f) and all(len(row)==len(f) for row in F)
        v.extend(sum(a*Q(b,scale) for a,b in zip(f,col)) for col in zip(*F))
    return v
def freevec(l,z,order,eta,factors,scale,hinge=None):
    e=[int(i==l) for i in range(4)]
    u=[P([j]) for j in [e[2]-e[0],e[1]-e[3],e[0]+e[2]-e[1]-e[3]]] if eta else []
    if hinge is None:u.extend(j*z**i for i in range(1,order+1) for j in e)
    else:
        data,sign,k=hinge
        if 'vect' in data:
            D=data['vect' if eta else 'prod']
            assert order==len(D) and set(D)<=set('z2ptluv')
            x=sign*z
            a,b=map(rat,data['knots'][1:3])
            A=(1-x/a) if k<1 else P([])
            B=(1-x/b) if k<2 else P([])
            g={'z':z,'2':z*z,'p':z*A,'t':z*B,'l':sign*(x if k<1 else P([a])),'u':x*A,'v':x*B}
            u.extend(j*g[w] for w in D for j in e)
            if not eta and data['offset']:u.append(P([Q(1,10)]))
        else:
            assert data['features'] in ('z2t','z2x','z2p','z2v','z2tp','z2tx','z2tv') and 2<=order<=len(data['features'])
            x=sign*z
            B=rat(data['knots'][2])
            A=rat(data['knots'][1])
            table={'z':z,'2':z*z,'x':x,'t':z*(B-x) if k<2 else P([]),
                   'p':z*(A-x) if k<1 else P([]),'v':x*(B-x) if k<2 else P([])}
            g=[table[j] for j in data['features']]
            if not eta and data.get('const'):u.append(P([1]))
            u.extend(j*power for power in g[:order] for j in e)
    F,f=factors
    assert len(f)==1 and len(f[0])==1 and f[0][0]==0
    assert len(F)==len(u) and all(len(row)==len(u) for row in F)
    return [sum(a*Q(b,scale) for a,b in zip(u,col)) for col in zip(*F)]
def direct(d,j,z,b,t):
    fee=rat(d.get('s2',0))
    assert fee>=0 and d.get('test','S2') in ('S2','K40')
    extra=[]
    for r in ([1,-1] if d.get('mir') else [1]) if fee else []:
        l=r*j%4
        e=1 if l>=2 else -1
        y=e*r*z
        if d.get('test')=='K40':
            if l in (1,2):
                b+=fee*(489+44630*z*z)/100000
                t+=fee*e*r*(486-16615*y-3744*y*y)/100000
                extra.extend([(19183-31953*y)/100000,e*(20316+32578*y)/100000])
            else:
                t+=fee*e*r*(975-17471*y)/100000
                extra.extend([(-19183-9216*y)/100000,e*(34575-23306*y)/100000])
        elif l in (1,2):
            b+=fee*(225+44117*z*z)/100000
            t+=fee*e*r*(226-16933*y-3018*y*y)/100000
            extra.extend([(19465-32115*y)/100000,e*(20671+32546*y)/100000])
        else:
            t+=fee*e*r*(449-17492*y)/100000
            extra.extend([(-19465-9140*y)/100000,e*(34315-21520*y)/100000])
    return b,t,extra,fee
def signed_patch(D,i,k):
    s=(-1)**(i%2)
    j=s*(i//2)%4
    z=s*P([D.K[k],D.K[k+1]-D.K[k]])
    T=chart(j,z)
    T.i,T.k,T.origin=i,k,k==0
    O=T.O
    d=D.D
    b,t,L,p,q,c=interp(D,j,s,k)
    b,t,extra,fee=direct(d,j,z,b,t-z)
    T.tests=[b]
    if D.sym:
        rad,r,cr,di=map(rat,d['widths'])
        assert min(rad,r,cr,di)>=0
        for x,y,w,f in set(product([-rad,rad],[-cr,cr],[-di,di],[-r,r])):
            T.tests.append(c-ray[0]*x*L[0]-(ray[2]*x+y)*L[2]-w*L[1]-f*D.h**2*q)
    vec=freevec if d.get('free') else vectors
    kw={'hinge':(d,s,k)} if 'features' in d or 'vect' in d else {}
    v=vec(j,z,d['cv'],True,d['factors'][:2],d['scale'],**kw)
    u=vec(j,z,d['cs'],False,d['factors'][2:],d['scale'],**kw)
    u=[x*O for x in u]
    F=[(m*b-c)*O-D.res*(T.q+D.h**2*O)]+[x*O for x in L+[p,q]]
    obs=T.Y if D.soft else [int(j==i)*O for i in range(4)]
    J=[O]+[y-x*O for y,x in zip(obs,D.X)]+[T.p,T.q-D.h**2*O]
    n=8+max(d['d'],2*d['cv'],d['cs'])
    return factors(T,n,'strict',b,t,v+extra,v+[fee*x for x in extra],F,J,u,u)
def hom_patch(D,j,s,k):
    z=s*P([D.K[k],D.K[k+1]-D.K[k]])
    T=chart(j,z)
    T.origin=k==0
    b,t,L,p,q=interp(D,j,s,k)
    T.tests=[b]
    O=T.O
    v,gv,u,su=features(j,z,D.G,D.S)
    F=[O*z*z*l for l in L]+[O*z*p,O*z*z*q]
    J=[int(i==j)*O for i in range(4)]+[T.p,T.q-D.H**2*O]
    n=8+max(2+D.d,2*(len(D.G)//4),len(D.S)//4)
    return factors(T,n,'weak',b*z*z,-z+t*z*z,v,gv,F,J,[O*x for x in u],[O*x for x in su],
                   D.om,D.fee,D.inc)
def base(key,f):
    if f.startswith(('test/','r3/f/')):
        D=hom(key,f)
        patches=[hom_patch(D,j,s,k) for j,s,k in product(range(4),(1,-1),range(len(D.K)-1))]
        v,_=envelope(patches,'weak')
        return ['hom',len(patches)*(len(patches)+1),*v]
    D=signed(key,f)
    patches=[signed_patch(D,i,k) for i,k in product(range(8),range(len(D.K)-1))]
    def selected(t,w):
        return t.i%2==0 and (w is None or t.i//2!=w.i//2 or t.k<=w.k)
    subset=selected if key=='W5' or key=='L31' and D.sym else None
    v,audit=envelope(patches,'strict',subset)
    return ['signed',len(patches)*(len(patches)+1),*v,*audit]
