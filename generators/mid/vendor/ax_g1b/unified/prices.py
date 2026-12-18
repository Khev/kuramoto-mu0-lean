"""W triangular prisms, mixed cells and heavy controls on a common chart basis."""
from fields import *
from domains import *
ids=('m1','m2','m3','m4','mp')
shift={'s1':'m1','s2':'m2','s3':'m3','sp':'mp'}
shells=('W6','W8','W11')
heavykeys=('H25','H31','H38','H106','CAPS')

@cache
def decode(key,k):
    assert k[-1] in '0123'
    grouped=k[-2] in '+-'
    name=k[:-2 if grouped else -1]
    s=-1 if grouped and k[-2]=='-' else 1
    t=int(k[-1])
    if key in heavykeys:
        name='test/'+name.removeprefix('#')
    pieces=name.split(':')
    assert len(pieces) in (1,2)
    f=pieces[-1]
    homflag=f.startswith(('test/','r3/f/'))
    assert (len(pieces)==1 or homflag) and (not homflag or grouped)
    D=(hom if homflag else signed)(key,f)
    if not homflag:assert grouped!=D.sym
    return f,D,s,t,rat(pieces[0]) if len(pieces)>1 else None
def auxiliary(k):return k in ids or k in shift or k[0] in '@%'
def basekeys(key,W):return {decode(key,k)[0] for w in W for k in w if not auxiliary(k)}
def f0(x,j):return x[j]*(m-x[j])-(x[0]+x[3])**2/2
def moments(V,L,H,j,th=Q(0)):
    assert all(sum(x)==1 and min(x)>=0 for x in V)
    return integer(QM([[*x,h*h,1,f0(x,j)+th*(x[0]-x[3])-th**2/2] for x in V for h in (L,H)]).transpose())
def signed_price(D,j,s,k):
    _,_,L,_,q,c=interp(D,j,s,k)
    return [-x for x in L]+[-q,c+dot(L,D.X)+(q+D.res)*D.h**2]
def hom_price(D,j,s,k):
    b,_,L,_,q=interp(D,j,s,k)
    return [-x for x in L]+[-q,m*b+q*D.H**2]
def shape(key,soft):
    if key in shells:return (10 if soft else 6),6,3,rat('.83')
    assert not soft
    return 7,7,4,cap
@cache
def basis(l,h,deg,soft):
    z=P([l,h-l])
    t=chart(0,z)
    fs=[t.O*z**i for i in range(deg+1)]+[t.p,t.q]+(t.Y if soft else [])
    return integer(bern(8+deg)*matrix(fs,8+deg))
@cache
def column(key,k,i,soft,j,H):
    size,n,deg,end=shape(key,soft)
    B=QM(8*size,n)
    if not auxiliary(k):
        _,D,s,t,th=decode(key,k)
        ishom=hasattr(D,'Z')
        assert D.K[-1]>=end and (ishom or D.soft==soft)
        u=P([-D.K[i],1])/(D.K[i+1]-D.K[i])
        perm=[(s*r+t)%4 for r in range(4)]
    for l in range(8):
        e=(-1)**(l%2)
        r=e*(l//2)%4
        p=size*l
        if k in ids:
            if k=='mp':B[p+deg+1,5]=e
            else:
                b=int(k[1])
                B[p,b]=-1
                if b==4:B[p+deg+2,5]=1
                elif soft:B[p+deg+3+e*(b-r)%4,5]=1
                else:B[p,5]=int(r==b)
            continue
        if k[0] in '@%':
            assert key=='L31'
            o=(j+2)%4
            if r!=o:B[p+2,5],B[p+2,o]=-Q(1,2),Q(1,2)
            th=Q(int(k[1:]),1000)
            val=1/(H*H) if k[0]=='@' else Q(1)
            if k[0]=='@':p+=6
        else:
            fs=(hom_price if ishom else signed_price)(D,perm[r],s*e,i)
            for c,h in enumerate(perm+[4,5]):
                f=fs[h](u)
                offset=2 if ishom else 0
                assert f.degree()+offset<=deg
                for d in range(f.degree()+1):B[p+offset+d,c]=f[d]
            if not ishom:B[p+deg+2,5]=D.res
            if th is None:continue
            assert D.inc in (4,perm[j])
            val=D.fee
            if key in ('L38','L50'):
                p+=6
                val/=H**2
        B[p,6]=val
        B[p,0]=-th*val
        B[p,3]=th*val
        B[p,5]=-th*th*val/2
    return B

def mixed(key,V,j,L,H,W):
    n=len(V)
    soft=j if key in shells else 0
    size,d,deg,end=shape(key,soft)
    keys=weights(W,n,ids+tuple(shift) if key=='W14' else ids)
    if key in shells:
        assert all(len(v)==4 and all(sum(x[:4])==1 and x[-1]==1 for x in v) for v in V)
        M=integer(QM([x for v in V for x in v]).transpose())
    else:M=moments(V,L,H,j)
    if key=='L31':
        for w in W:
            assert any(not auxiliary(k) and v>0 for k,v in w.items())
            assert sum(decode(key,k)[1].om*v for k,v in w.items() if k.startswith('r3/f/'))>=2*sum(v for k,v in w.items() if k[0] in '@%')
    T=[QM(size*8,d) for _ in W]
    D=[QM(size*8,d) for _ in W] if key=='W14' else None
    events={Q(0):[],end:[]}
    for k in keys:
        if k in shift:
            assert D is not None
            C=column(key,shift[k],0,0,0,0)
            for a,w in enumerate(W):
                if k in w:D[a]+=C*w[k]
            continue
        KK=(Q(0),end) if auxiliary(k) else decode(key,k)[1].K
        assert KK[0]==0 and KK[-1]>=end
        for i,x in enumerate(KK):
            if x<end:events.setdefault(x,[]).append((k,i))
    knots=sorted(events)
    current={}
    ct=leaves=0
    for x,y in zip(knots,knots[1:]):
        for k,i in events[x]:
            B=column(key,k,i,soft,j if ':' in k or k[0] in '@%' else 0,H if k[0]=='@' or ':' in k and key in ('L38','L50') else 0)
            delta=B-current[k] if i else B
            current[k]=B
            for r,w in enumerate(W):
                if k in w:T[r]+=w[k]*delta
        top=[z+w for z,w in zip(T,D)] if D is not None else None
        a,b=polar(T,M,8,size,basis(x,y,deg,soft),top)
        ct+=a
        leaves+=b
    return ct,leaves

@cache
def under(K,first):
    out=[]
    for l,h in zip(K,K[1:]):
        x=P([l,h-l])
        O=(1+x*x/4)**4
        c=(1-x*x/4)**2
        if first:y=(1-3*x*x/4)**2
        else:y=lag([c(Q(i,4))/O(Q(i,4)) for i in range(5)])-rat('.0001')
        scalar(y,False)
        scalar(c-O*y,False)
        out+=list(bern(4)*matrix([y],4))
    assert len(out)==25
    return out*8
@cache
def heavycolumn(key,k,j,H):
    first=key=='H25'
    K=tuple(map(rat,['0','.06','.18','.4','.65','.829']))
    if k.startswith('@'):
        assert first
        T=QM(200,7)
        th=rat(k[1:])
        for a,y in enumerate(under(K,True)):
            r=y/H**2
            o=(j+2)%4
            if a//50!=o:T[a,o],T[a,5]=Q(1,2),-Q(1,2)
            T[a,0]+=th*r
            T[a,3]-=th*r
            T[a,5]-=th**2*r/2
            T[a,6]=r
        return T
    f,D,s,t,th=decode(key,k)
    assert D.K==K and th is None
    val=0
    if k.startswith('#'):
        assert not first and D.inc in (4,(s*j+t)%4)
        val=D.fee/H**2
    U=under(K,first)
    perm=[(s*i+t)%4 for i in range(4)]
    out=[]
    for l,e,i in product(range(4),(1,-1),range(5)):
        F=hom_price(D,perm[l],e*s,i)
        for row in (bern(4)*matrix([F[x] for x in perm+[4,5]],4)).tolist():
            out.append(row+[val*U[len(out)]])
    return QM(out)
@cache
def heavyrow(key,j,H,row):
    T=QM(200,7)
    credit=0
    for k,v in row:
        credit+=v*(-2 if k.startswith('@') else decode(key,k)[1].om)
        T+=heavycolumn(key,k,j if k[0] in '#@' else 0,H if k[0] in '#@' else 0)*v
    assert credit>=0
    return T
def heavycheck(key,V,j,L,H,tree):
    if not V:return 0,0
    theta,W=(Q(0),tree) if key=='H25' else (rat(tree[0]),tree[1])
    weights(W,len(V))
    assert all(min(w.values())>0 for w in W)
    T=[heavyrow(key,j,H,tuple(sorted(w.items()))) for w in W]
    return polar(T,moments(V,L,H,j,theta),40,5)
