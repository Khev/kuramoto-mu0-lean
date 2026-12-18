"""Independent rational composition of the actual checked packet domains."""
from stars import *
from controls import rejected
main=tuple('W5 W6 W8 W9 W11 L31 L38 L50 L75 H25 H31 H38 H106 CAPS M6'.split())
short=tuple(k for k in main if k not in ('W6','W8','W9','W11'))+('W14',)
alternate=tuple(k if k!='M6' else 'U106' for k in short)

def width():
    pin('WIDTH');pin('width_check')
    mu=M0
    H=rat('.113')
    assert 16*H**2-64*H**4>rat('.192') and m>mu
    assert rat('2.83')**2>8 and rat('1.414')**2<2
    c,y=rat('1.172'),rat('.47')
    assert max(2*(c+y),c+1/y)<rat('3.31')
    def opp(M):return (rat('2.83')*M+rat('5.66')*H)*H**2
    def floor(L,M):return (min(t*(mu-t) for t in (L,M))-opp(M)-rat('3.31')*M*H**2)/2
    U=rat('.52')
    R=U-c*H**2-opp(U)/(2*(mu-1+U))-(1-mu)
    assert R>0 and R**2>2*(1-U)*H**2
    for i in range(370,520):
        l=Q(i,1000);u=l+Q(1,1000)
        Y=opp(u)/(2*(mu-1+l))
        assert Y<(1-l)/2 and 2*floor(l,u)-Y*(1-l-Y)>rat('.0035')
    B=floor(FOURTH,rat('.37'))
    assert B>rat('.0367') and B/rat('.37')>rat('.099')
    # Tighter small-h consequence, by the very same cut estimate.
    H=rat('.0101')
    assert floor(FOURTH,rat('.37'))/rat('.37')>rat('.149')
def sectors():
    orders={(0,3,1,2),(0,3,2,1),(0,2,3,1)}
    count=labelled=0
    for ranks in product(range(4),repeat=4):
        if set(ranks)!=set(range(max(ranks)+1)):continue
        count+=1
        for i in range(4):
            if ranks[i]!=min(ranks):continue
            ok=False
            for sign in (1,-1):
                w,a,b,c=r=[ranks[(i+sign*t)%4] for t in range(4)]
                if a<c:continue
                ok=True
                assert w<=c<=a and w<=b and sorted(r)[1]==min(b,c)
                for j in (1,2):
                    if r[j]!=max(r):continue
                    assert any(o[-1]==j and [r[t] for t in o]==sorted(r) for o in orders)
                    labelled+=1
            assert ok
    assert (count,labelled)==(75,160)

def rows(k):
    if k in ('W5','W9'):
        for f,soft,l,h,b in slabs(k):
            if not soft:yield 0,l,h,FOURTH,b
    elif k in shells:
        for p in pin(k):
            if p.suffix=='.tree' and not p.name.startswith('ty'):
                d=data(k,p.name)
                yield 0,*map(rat,d['width']),*(FOURTH+rat(x) for x in d['mass'])
    elif k in heavykeys:
        d=data(k,dict(H25='small',H106='stage2',CAPS='caps').get(k,k)+'.json')
        if k=='H25':yield 0,Q(0),rat(d['H']),rat('.27'),rat('.37')
        else:
            for z in d:yield z['j'],rat(z['L']),rat(z['H']),rat(z['bands'][0]),rat(z['bands'][-1])
    elif k=='L31':
        yield 0,rat('.0101'),rat('.031'),rat('.26'),rat('.27')
    else:
        if k=='M6':
            bands=[(j,b[:4]) for j,b in enumerate(data(k,'region.json')['bands'],1)]
        else:
            d=data(k,'band.json')
            bands=[(j,t['band']) for g in (d if k=='W14' else [d]) for j,t in enumerate(g,1)]
        for j,(l,h,a,b) in bands:yield j,Q(l,10000),Q(h,10000),rat(a),rat(b)
@cache
def getrows(k):return sorted(rows(k))
def sweep(route):
    allrows=[(*z,k) for k in route for z in getrows(k)]
    lo,hi=rat('.0101'),rat('.106')
    Z=sorted({lo,hi}|{x for _,l,h,*_ in allrows for x in (l,h) if lo<x<hi})
    chains=[]
    for j in (1,2):
        for l,h in zip(Z,Z[1:]):
            M=FOURTH
            chain=[]
            while M<rat('.37'):
                choices=[(v,k) for s,x,y,u,v,k in allrows if s in (0,j) and x<=l<h<=y and u<=M<v]
                assert choices,(j,l,h,M)
                M,k=max(choices)
                chain.append((k,str(M)))
            chains.append((j,str(l),str(h),chain))
    return chains
def verify():
    width()
    sectors()
    D=lambda h:16*h*h-64*h**4
    assert Q(11,7)*rat('1e-8')<rat('2e-6') and rat('.006')<rat('.0061')
    assert D(rat('.0101'))==rat('.0016314940134336')
    assert D(rat('.106'))==rat('.171696147456') and rat('.17')<D(rat('.106'))<rat('.192')
    assert len(main)==15 and len(short)==len(alternate)==12
    results={name:sweep(route) for name,route in [('18',main),('15-M6',short),('15-U106',alternate)]}
    for route in (main,short,alternate):
        for t in route:rejected(sweep,[k for k in route if k!=t])
    return results
if __name__=='__main__':
    chains=verify()
    print('CERTIFIED WIDTH, 75 orders, 160 labelings, both sectors', {k:len(v) for k,v in chains.items()})
