from e3hull import *
from generate import tree
from functools import reduce
def raw(k,desc,H):
    d=data('E3','outer/'+k+'.json')
    ep,rw,wp=map(rat,(d['eps'],d['rw'],d['wp']))
    delta,h=desc
    Y=[a+rat(x) for x in delta]
    Y.insert(0,1-sum(Y));h=rat(h)
    x=P([0,1]); result=[]
    for j in range(4):
        _,_,A,B,C,_,q=[P([rat(v[j]) for v in row][2:]) for row in d['P']]
        R=ep*(1+rw*x*x)+int(j==0)*wp
        L=[P([]),A,B,C]
        result.append([-y for y in L]+[R+q*(H*H-h*h)+dot(L,Y)])
    return [result]
B={k:raw(k,d,rat(D['H'])) for k,d in D['bases'].items()}
den=lcm(*(int(x.q) for z in B.values() for c in z[0] for p in c for x in p))
print('CERTIFIED denominator',den,den.bit_length(),flush=True)
tab=e.paytable(B)
roots=list(e.roots(D,Q(101,10000)))
rows=[list(e.leaves(U,D['rows'][str(i)])) for i,U in enumerate(roots)]
keys=sorted({k for row in rows for _,W in row for w in W for k in w})
def name(k):return 'base_'+k.replace('+','P').replace('-','M')
def pp(q):
    def r(i):
        a,b,c,d,f=[int(den*q[i,j]) for j in range(5)]
        return '⟨'+','.join(map(str,[b-a,c-a,d-a,f+a]))+'⟩'
    return 'pureRow !['+',\n'.join('['+','.join(r(j*9+i) for i in range(9))+']' for j in range(4))+']'
def mix(w,pr=False):
    return reduce(lambda x,y:f'(Safe.add {x} {y})' if pr else f'(add {x} {y})',
                  [f'(Safe.scale {c} h.{name(k)})' if pr else f'(scale {c} {name(k)})' for k,c in w.items()])
hdr='''namespace Kuramoto.Near.Exterior
open Kuramoto.Near.Poly Kuramoto.Near.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
end='end Kuramoto.Near.Exterior\n'
def bases():
    s='import Kuramoto.Near.Price\n'+hdr
    for k in keys:s+=f'def {name(k)} : Price := '+pp(tab(k))+'\n'
    (out/'E3Bases.lean').write_text(s+end)
    print('CERTIFIED',len(keys),'bases with symmetries')
def qd(v):return lcm(*(int(x.q) for x in v))
def pair(T,U,v,w):
    C=den*qd(v)*qd(w)*(T*QM([[*w,1]]).transpose()+U*QM([[*v,1]]).transpose())
    def t(j):
        z=P([C[9*j+i,0] for i in range(9)])
        assert all(int(f)==f for f in z)
        z=z(P([-cap,2*cap]))-Q(1,1000**8)
        return tree([integer(bern(8)*matrix([z],8))])
    return '!['+','.join(map(t,range(4)))+']'
def price(i):
    s='import Kuramoto.Near.E3Bases\n'+hdr
    num=nt=0
    for b,(V,W) in enumerate(rows[i]):
        T=[sum((c*tab(k) for k,c in w.items()),QM(36,5)) for w in W]
        j=f'{i}_{b}'
        s+=f'def items{j} : List Item := [\n'+',\n'.join('⟨'+point(v)+','+mix(w)+'⟩' for v,w in zip(V,W,strict=True))+']\n'
        ts='['+',\n'.join('['+','.join(pair(T[r],T[k],V[r],V[k]) for k in range(r,len(V)))+']' for r in range(len(V)))+']'
        nt+=ts.count('tip');num+=2*len(V)*(len(V)+1)
        s+=f'def ts{j} : List (List (Fin 4 → Tree)) := {ts}\ntheorem accept{j} : goodTable items{j} ts{j} = true := by decide +kernel\n'
    (out/f'E3Signs{i}.lean').write_text(s+end)
    print('CERTIFIED',i,num,nt,flush=True)
    return num,nt
if __name__=='__main__':
    assert cap==Q(829,1000)
    bases()
    print('CERTIFIED',list(map(sum,zip(*(price(i) for i in range(21))))))
