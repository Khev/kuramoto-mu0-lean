from e3hull import point
from generate import *
from route import getrows,alternate
from math import comb
from fractions import Fraction
from collections import namedtuple
import re
pre='''namespace Kuramoto.Near.Middle
open Kuramoto.Near.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
post='end Kuramoto.Near.Middle\n'
def num(x,n):
    v=int(x*n)
    assert Q(v,n)==x
    return v
def line(a,b,h,k):
    p=Q(k,100)
    def fee(x):
        return Q(isqrt(int(2*p*(x*(M0-x)-(rat('6.14')*x+rat('5.66')*h)*h*h)*10**20)),10**10)
    m=(fee(b)-fee(a))/(b-a)
    c=fee(a)-a*m
    d=lcm(int(m.q),int(c.q))
    return f'⟨{k},{int(m*d)},{int(c*d)},{d}⟩'
def pp(p):
    w,a,b,c=p
    return f'⟨{a-w},{b-w},{c-w},{w}⟩'
def pts(U,heavy):
    return '['+','.join(point(v) for v in vertices(U,heavy))+']'
def start31(j):
    def first(i):
        d=Q([10,27,40,49,65][i],1000)
        center,s=rat('.264'),rat('.476')
        def f(t):
            return lin(-Q(t,10000)+center**2+(s*s-d*d)/2,
                      W=-s-d,C=-s+d,**{'WABC'[j]:M16-2*center})
        return div([f(t) for t in (-10,5,17)],[D.get(f'{j}{i}{k}',[]) for k in range(4)])
    def div(ps,parts):
        if not ps:return parts[0]
        return {'p':ps[0],'kids':[parts[0],div(ps[1:],parts[1:])]}
    D=data('L31','band.json')
    return div([lin(-Q(t,1000),W=-1,C=1) for t in (20,35,45,53)],[first(i) for i in range(5)])
def sections(key):
    if key=='L31':
        for j in [1,2]:
            a,b=rat('.26'),rat('.27')
            yield 0,j,101,310,a,b,[],sector(j,a,b),start31(j)
    elif key not in heavykeys:
        d=data(key,'band.json')
        for g in (d if key=='W14' else [d]):
            for j,t in enumerate(g,1):
                l,h,a,b=t['band']
                a,b=map(rat,(a,b))
                i=getrows(key).index((j,Q(l,10000),Q(h,10000),a,b))
                yield i,j,l,h,a,b,[],sector(j,a,b),t['tree']
    else:
        d=data(key,dict(H25='small',H106='stage2',CAPS='caps').get(key,key)+'.json')
        first=key=='H25'
        for t in ([d] if first else d):
            l,h=Q(0) if first else rat(t['L']),rat(t['H'])
            K=list(map(rat,t['bands']))
            if first:K=K[K.index(rat('.27')):]
            i=getrows(key).index((0 if first else t['j'],l,h,K[0],K[-1]))
            T=iter(t['rows'])
            for j in ([1,2] if first else [t['j']]):
                for a,b in zip(K,K[1:]):
                    U=hpoly(j,a,b,h,first)
                    skip=rat('.099')*(a+M0-1)>(rat('2.83')*b+rat('5.66')*h)*h*h/2
                    lines=[] if skip else [line(a,b,h,k) for k in ([100,109,115,121,128,138,150,161] if first else [100,145])]
                    yield i,j,max(101,num(l,10000)),num(h,10000),a,b,lines,U,(next(T) if U else None if skip else [])
            assert not list(T)
def emit(key):
  counts=Counter()
  heavy=key in heavykeys
  def tree(U,T,n):
    if type(T)!=dict:
        counts['faces']+=1
        counts['live']+=bool(U)
        counts['nv']+=len(U)
        assert bool(T)==bool(U)
        if not heavy:assert len(U)==len(T)
        return '.endp'
    L,R=T['kids']
    if 'h' in T:
        return f'(.height {T["h"]} '+tree(U,L,n)+'\n '+tree(U,R,n)+')'
    if heavy:
        a,b,c,k=T['plane'];p=lin(k,A=a,B=b,C=c)
    else:p=plane(T['p'])
    v,w=split(U,p)
    counts['triples']+=2*comb(n,2)
    return f'(.plane {pp(p)} '+pts(v,heavy)+' '+pts(w,heavy)+'\n '+tree(v,L,n+1)+'\n '+tree(w,R,n+1)+')'
  groups={}
  ex=[]
  imp=[]
  for id,(i,j,l,h,a,b,lines,U,T) in enumerate(sections(key)):
    nm=f'{key}R{id}'
    A,B=num(a,10**5),num(b,10**5)
    zone=f'Zone {j} ({l}/10000) ({h}/10000) ({A}/100000) ({B}/100000)'
    if T is None:
        counts['skip']+=1
        groups.setdefault((i,j),[]).append(f'(show {zone} from skip (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))')
        continue
    s='import Kuramoto.Near.Middle\n'+pre+f'namespace {nm}\n'
    n=11+len(lines)
    counts['triples']+=comb(n,3)
    counts['root']+=1
    s+='def ts : List Line := ['+','.join(lines)+']\n'
    s+='def vs : List Point := '+pts(U,heavy)+'\n'
    s+='def T : Split := '+tree(U,T,n)+'\n'
    s+=f'''theorem valid : ∀ t ∈ ts, t.ok {A} {B} {h} := by
  simp only [ts,List.mem_cons,List.not_mem_nil,or_false]
'''
    if lines:s+='  intro t ht; rcases ht with '+'|'.join(['rfl']*len(lines))+' <;> norm_num [Line.ok,loss]\n'
    else:s+='  simp\n'
    s+=f'''theorem verified : Root.verify ⟨planes {j} {A} {B} ts,vs,T⟩ = true := by decide +kernel
def Left : Prop := Eliminated {j} (T.leaves ⟨{l},{h},vs⟩)
theorem zone (e : Left) : {zone} :=
  via_root (l:={l}) (j:={j}) (by decide) (by decide) (by decide) valid vs T verified e
end {nm}
'''
    (out/f'{nm}.lean').write_text(s+post)
    imp.append(f'import Kuramoto.Near.{nm}\n')
    ex.append(f'  r{id} : {nm}.Left\n')
    groups.setdefault((i,j),[]).append(f'({nm}.zone e.r{id})')
  s=''.join(imp)+pre+f'namespace Pack{key}\nstructure Residual : Prop where\n'+''.join(ex)
  for (i,j),g in groups.items():
    _,l,h,a,b=getrows(key)[i]
    Z=f'Zone {j} ({max(rat(".0101"),l)}) ({h}) ({a}) ({b})'
    s+=f'theorem reduce{i}_{j} (e : Residual) : {Z} := by\n'
    s+='  apply ('+'.mass '.join(g[:2])+''.join(' |>.mass '+x for x in g[2:])+').weaken <;> norm_num\n'
  (out/f'Pack{key}.lean').write_text(s+f'end Pack{key}\n'+post)
  print('CERTIFIED',key,counts,flush=True)
if __name__=='__main__':
 for k in sys.argv[1:]:emit(k)
