"""E3, using the common signed envelope on two triangles per chart pair."""
from fields import *
from domains import *
from kernels import record,code,monotonic_ns
def roots(d,H):
    r=lambda x:Q(x,100000)
    mu=M0
    e=rat(d['e'])
    U=d['upper']
    assert H==r(1010) and 0<e<=r(14) and 30700<U<31000 and mu<m
    assert 16*H**2<rat('.006') and r(26141)<a<r(26142)
    assert Q(2829,1000)**2>=8 and Q(1172,1000)*(1+Q(707,1000))>=2
    assert Q(707,1000)**2<Q(1,2)
    assert (1+16*H**2)*(2+16*H**2)<Q(142,100)**2
    assert (Q(27,10)-Q(2344,1000))*(Q(27,10)-Q(1172,1000))>Q(71,100)**2
    cost=(Q(5529,1000)+16*H)*H**2/2
    assert 1-mu<(1-20*cost)*r(31000) and (Q(5529,1000)*r(31000)+4*H)*H**2/2<e
    assert (mu-r(31000)-20*e)/2>r(19000) and mu-2*e/r(19000)>=1-r(U)
    K=[25000,25900,26142,26400,26741,27141,28100,29100,30000,30500,U]
    assert len(d['slopes'])==10
    for j in (1,2):
        for l,h,slopes in zip(K,K[1:],d['slopes']):
            V=clip(sector(j,r(l),r(h)),lin(1-r(U),W=-2,C=-1))
            for p,(u,v) in zip([100,114,123,134,148,160],slopes,strict=True):
                b=Q(p,100)
                for t in [r(l),r(h)]:assert (r(u)*t+r(v))**2<=b*(2*t*(mu-t)-4*e)
                V=clip(V,lin(r(v),W=-b,C=-1,**{'WAB'[j]:r(u)}))
            for T in ([clip(V,lin(-r(25542),**{c:1})) for c in 'CB'] if h<=26741 else [V]):
                if T:yield T
def leaves(U,T):
    if type(T)==dict:
        assert T['ax'] in range(4)
        p=lin(-Q(T['t'],100000),**{'WABC'[T['ax']]:1})
        for V,t in zip(split(U,p),T['parts'],strict=True):yield from leaves(V,t)
    else:yield vertices(U,True),T
def kernel(f,desc,H,source='E3'):
    d=data(source,'outer/'+f+'.json')
    G,S=grams(d,rat('1e-7'),True)
    ep,rw,wp=map(rat,(d['eps'],d['rw'],d['wp']))
    delta,h=desc
    Y=[a+rat(x) for x in delta]
    Y.insert(0,1-sum(Y))
    h=rat(h)
    assert ep>0 and min(rw,wp)>=0 and len(Y)==4 and min(Y)>0 and h>0
    rows=d['P']
    assert len(rows)==7 and all(3<=len(row)<=11 and all(len(v)==4 for v in row) for row in rows)
    degree=10 if source=='E3' else len(rows[0])-1
    assert degree>=4 and all(len(r)<=degree+1 for r in rows)
    x=P([0,1])
    charts=[]
    prices=[]
    for j in range(4):
        T=chart(j,x)
        T.origin=True
        b,t,A,B,C,p,q=[P([rat(v[j]) for v in row]) for row in rows]
        assert all(z[0]==z[1]==0 for z in (b,t,A,B,C,q)) and p[0]==0
        def reduced(z):return P([z[i] for i in range(2,11)])
        # Match the padded degree used in the base tests of the frozen reader.
        T.tests=[]
        v,gv,u,su=features(j,x,G,S)
        O=T.O
        R=ep*(1+rw*x*x)+int(j==0)*wp
        F=[O*(m*b-x*x*R)]+[O*y for y in (A,B,C,p,q)]
        J=[O]+[O*(int(j==i)-Y[i]) for i in (1,2,3)]+[T.p,h*h*O-T.q]
        charts.append(factors(T,8+degree,'exterior',b,t-x,v,gv,F,J,[y*O for y in u],[y*O for y in su]))
        L=[P([])]+list(map(reduced,(A,B,C)))
        prices.append([-y for y in L]+[R+reduced(q)*(H*H-h*h)+dot(L,Y)])
        T.single=sum(scalar(reduced(y),True,degree-2,cap) for y in (b,-q))
    cnt,_=envelope(charts,'exterior')
    return prices,sum(cnt)+sum(z.single for z in charts)
def run():
    clock=monotonic_ns()
    D=data('E3','all.json')
    H=rat(D['H'])
    K={k:kernel(k,d,H) for k,d in D['bases'].items()}
    tab=paytable(K)
    U=list(roots(D,H))
    assert set(D['rows'])==set(map(str,range(len(U))))
    ct=terms=cells=0
    for i,V in enumerate(U):
        for X,W in leaves(V,D['rows'][str(i)]):
            weights(W,len(X))
            tables=[sum((c*tab(k) for k,c in w.items()),QM(36,5)) for w in W]
            Y=integer(QM([[*v,1] for v in X]).transpose())
            n,t=polar(tables,Y,4,9,transform(8,cap))
            ct+=n;terms+=t;cells+=1
    result=[len(K),sum(k[1] for k in K.values()),len(U),cells,ct,terms]
    print('CERTIFIED',result,flush=True)
    assert result[:3]==[22,15755,21] and result[-2:]==[8288,15566]
    record('E3',result,clock,code('core','fields','kernels','domains','exterior'))

def paytable(K):
    @cache
    def tab(k):
        assert k[-2] in '+-' and k[-1] in '0123'
        s=1 if k[-2]=='+' else -1
        perm=[(s*i+int(k[-1]))%4 for i in range(4)]
        return QM([[s**d*K[k[:-2]][0][j][t][d] for t in perm+[4]] for j in perm for d in range(9)])
    return tab
if __name__=='__main__':run()
