"""Closed simplex clipping and regeneration of every mass/width split."""
from core import *
from math import gcd,lcm,isqrt
from collections import Counter
FOURTH=Q(1,4)
M16=m
M0=rat('.6929')
def norm(xs):
    g=gcd(*xs)
    assert g
    return tuple(x//g for x in xs)

def plane(xs):
    assert len(xs)==4
    v=tuple(map(rat,xs))
    d=lcm(*(int(x.denominator) for x in v))
    return norm([int(x*d) for x in v])

def lin(c=0,**kwargs):
    return plane([rat(c)+rat(kwargs.get(j,0)) for j in 'WABC'])

def neg(a):return tuple(-x for x in a)
def val(a,v):return a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3]*v[3]

# Vertex -> distinct unoriented planes through it. Normalize by the positive sum
# only when needed. Two vertices lie on an edge iff they share two distinct
# supporting planes (3D, incl. lower-dimensional polytopes). Parallel planes
# passing through the same point coincide and are coalesced.
UNIT=[tuple(int(i==j) for j in range(4)) for i in range(4)]
SIMPLEX={v:frozenset(p for p in UNIT if p!=v) for v in UNIT}

def split(poly,p):
    opp=neg(p)
    tag=max(p,opp)
    out=[{},{}]
    vals={v:val(p,v) for v in poly}
    for v,d in vals.items():
        if d==0:
            out[0][v]=out[1][v]=poly[v]|{tag}
        else:
            out[int(d>0)][v]=poly[v]
    for a,da in vals.items():
        if da>=0:continue
        for b,db in vals.items():
            if db<=0:continue
            common=poly[a]&poly[b]
            if len(common)<2:continue
            v=norm([db*x-da*y for x,y in zip(a,b)])
            assert not val(p,v) and v not in out[0]
            out[0][v]=out[1][v]=common|{tag}
    return out

def clip(poly,*planes):
    for p in planes:
        poly=split(poly,p)[0]
    return poly

@cache
def sector(j,a,b):
    assert j in (1,2) and FOURTH<=a<b<=1
    return clip(SIMPLEX,lin(W=1,C=-1),lin(W=1,B=-1),lin(C=1,A=-1),
        lin(A=-1,B=1) if j==1 else lin(A=1,B=-1),
        lin(-b,**{'WABC'[j]:1}),lin(a,**{'WABC'[j]:-1}))

def divide(poly,planes):
    for p in planes:
        part,poly=split(poly,p)
        yield part
    yield poly

def L31_roots(j):
    p=sector(j,rat('.26'),rat('.27'))
    first=[lin(-Q(t,1000),W=-1,C=1) for t in (20,35,45,53)]
    for i,r in enumerate(divide(p,first)):
        d=Q([10,27,40,49,65][i],1000)
        center,s=rat('.264'),rat('.476')
        def f(t):
            return lin(-Q(t,10000)+center**2+(s*s-d*d)/2,
                        W=-s-d,C=-s+d,**{'WABC'[j]:M16-2*center})
        for k,u in enumerate(divide(r,[f(t) for t in (-10,5,17)])):
            if u:yield f'{j}{i}{k}',u

def hpoly(j,a,b,h,first=False):
    # WIDTH supplies W>.099 and the opposite sheet mass >.099.
    # Empty by the opposite-sheet upper bound or empty after the AM-GM cuts.
    if rat('.099')*(a+M0-1)>(rat('2.83')*b+rat('5.66')*h)*h*h/2:
        return {}
    p=clip(sector(j,a,b),lin('.099',W=-1))
    for k in ((100,109,115,121,128,138,150,161) if first else (100,145)):
        t=Q(k,100)
        def lower(x):
            sq=2*t*(x*(M0-x)+(-(rat('6.14')*x+rat('5.66')*h)*h*h))
            assert sq>0
            y=Q(isqrt(int(sq*10**20)),10**10)
            assert y*y<=sq
            return y
        u,v=lower(a),lower(b)
        slope=(v-u)/(b-a)
        p=clip(p,lin(u-slope*a,W=-t,C=-1,**{'WABC'[j]:slope}))
    return p

def vertices(U,abc=False):
    return sorted((tuple(Q(t,sum(v)) for t in v) for v in U),key=lambda v:v[1:] if abc else v)
def leaves(T,U,j,l,h,H=False):
    if type(T)==dict:
        L,R=T['kids']
        if 'h' in T:
            z=T['h']
            assert not H and type(z)==int and l<z<h
            yield from leaves(L,U,j,l,z)
            yield from leaves(R,U,j,z,h)
        else:
            if H:
                a,b,c,k=T['plane']
                p=lin(k,A=a,B=b,C=c)
            else:p=plane(T['p'])
            V,W=split(U,p)
            yield from leaves(L,V,j,l,h,H)
            yield from leaves(R,W,j,l,h,H)
        return
    assert type(T)==list and bool(T)==bool(U)
    if not U and not H:return
    V=vertices(U,H)
    if not H:l,h=Q(l,10000),Q(h,10000)
    yield (V,j,l,h,T)
def rectangular(key):
    if key=='M6':
        assert Q(1,2)-rat('.235')==rat('.265')
        D=data(key,'region.json')
        assert D['bands']==[[750,1060,'.26189',b,'.235'] for b in ('.299','.285')] and len(D['lines'])==2
        for j,(lines,band) in enumerate(zip(D['lines'],D['bands']),1):
            l,h,a,b,s=band
            V=clip(sector(j,rat(a),rat(b)),lin(s,B=-1),lin(s,C=-1))
            assert [len(t) for t in lines]==[3,2,2,2,2]
            for i,U in enumerate(divide(V,map(plane,lines[0]))):
                for k,T in enumerate(divide(U,map(plane,lines[1+i]))):
                    yield from leaves(data(key,f'trees/{j}{i}{k}.json'),T,j,l,h)
        for j,k in ((1,2),(1,3),(2,3)):
            V=clip(sector(j,rat('.265'),rat(D['bands'][j-1][3])),lin('-.235',**{'WABC'[k]:1}))
            yield from leaves(data(key,f'trees/edge{j}{k}.json'),V,j,l,h)
        return
    D=data(key,'band.json')
    if key=='L31':
        got=set()
        for j in (1,2):
            for code,U in L31_roots(j):
                got.add(code)
                yield from leaves(D[code],U,j,101,310)
        assert set(D)==got
        return
    groups=D if key=='W14' else [D]
    for group in groups:
        assert len(group)==2
        for j,t in enumerate(group,1):
            l,h,a,b=t['band']
            assert 0<l<h<=1060
            yield from leaves(t['tree'],sector(j,rat(a),rat(b)),j,l,h)
def heavy(key):
    first=key=='H25'
    packets=data(key,dict(H25='small',H106='stage2',CAPS='caps').get(key,key)+'.json')
    for d in ([packets] if first else packets):
        l,h=(Q(0) if first else rat(d['L'])),rat(d['H'])
        bands=list(map(rat,d['bands']))
        assert bands==sorted(set(bands)) and 0<=l<h<=rat('.106')
        if first:
            assert bands[-1]==rat('.37')
            bands=bands[bands.index(rat('.27')):]
        assert rat('.27')<=bands[0]<bands[-1]<=rat('.37')
        polys=[(j,U) for j in ((1,2) if first else (d['j'],)) for a,b in zip(bands,bands[1:])
               if (U:=hpoly(j,a,b,h,first))]
        assert len(polys)==len(d['rows'])
        for (j,U),T in zip(polys,d['rows']):yield from leaves(T,U,j,l,h,True)
def prisms(key):
    orders=((0,3,1,2),(0,3,2,1),(0,2,3,1))
    for f in sorted(p.stem for p in pin(key) if p.suffix=='.tree'):
        d=data(key,f+'.tree')
        L,H=map(rat,d['width'])
        l,h=map(rat,d['mass'])
        assert 0<L<H<=rat('.106') and 0<l<h<Q(1,12) and set(d['roots'])=={'0','1','2'}
        def rec(C,u):
            if type(u)==dict:
                i,j=u['edge']
                assert i!=j and i in range(3) and j in range(3) and len(u['children'])==2
                mid=tuple((a+b)/2 for a,b in zip(C[i],C[j]))
                for r,ch in zip([i,j],u['children']):
                    D=C.copy()
                    D[r]=mid
                    yield from rec(D,ch)
            else:
                assert len(u)==3
                V=[[[FOURTH+t*x for x in v]+[z*z,1] for t,z in product((l,h),(L,H))] for v in C]
                yield V,int(f.startswith('ty')),L,H,u
        for i,o in enumerate(orders):
            yield from rec([tuple(1-Q(4*int(j in o[:k]),k) for j in range(4)) for k in (1,2,3)],d['roots'][str(i)])
