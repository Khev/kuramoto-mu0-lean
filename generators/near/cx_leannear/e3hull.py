from generate import *
import exterior as e
from math import gcd,lcm
D=data('E3','all.json')
assert D['upper']==30805 and rat(D['H'])==Q(101,10000)
K=[25000,25900,26142,26400,26741,27141,28100,29100,30000,30500,D['upper']]
def point(v):
    u=lcm(*(int(t.q) for t in v))
    return '⟨'+','.join([str(int(x*u)) for x in v[1:]]+[str(u)])+'⟩'
count=nv=root=empty=0
def tree(U,T):
    global count,nv
    if type(T)!=dict:
        V=vertices(U,True)
        assert len(T)==len(V)
        count+=1;nv+=len(V)
        return '(.leaf ['+','.join(map(point,V))+'])'
    i,t=T['ax'],T['t']
    a,b=split(U,lin(-Q(t,100000),**{'WABC'[i]:1}))
    p='(form '+' '.join(str(100000*int(j==i)) for j in range(4))+f' ({-t}))'
    return '(.fork '+p+'\n  '+tree(a,T['parts'][0])+'\n  '+tree(b,T['parts'][1])+')'
def emit():
    global root,empty
    s='''import Kuramoto.Near.Domain
namespace Kuramoto.Near.Exterior
open Kuramoto.Near.Poly Mu0
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
    reference=list(e.roots(D,Q(101,10000)))
    vs=[]
    for j in (1,2):
        cases=[]
        for n,(l,h,slopes) in enumerate(zip(K[:-1],K[1:],D['slopes'],strict=True)):
            r=lambda x:Q(x,100000)
            V=clip(sector(j,r(l),r(h)),lin(1-r(D['upper']),W=-2,C=-1))
            for p,(u,v) in zip([100,114,123,134,148,160],slopes,strict=True):
                V=clip(V,lin(r(v),W=-Q(p,100),C=-1,**{'WAB'[j]:r(u)}))
            terms=[]
            for side,U in enumerate([clip(V,lin(-r(25542),**{c:1})) for c in 'CB'] if h<=26741 else [V]):
                if U:
                    assert U==reference[root]
                    t=tree(U,D['rows'][str(root)])
                    root+=1
                else:
                    empty+=1
                    t='(.leaf [])'
                name=f'tree{j}_{n}_{side}'
                s+=f'def {name} : Cell := {t}\ntheorem ok{name} : Cell.verify (planes {j} band{n} {"true" if not side else "false"}) {name} = true := by decide +kernel\n'
                terms.append(name)
            cases.append(f'  | {l} => '+(terms[0] if len(terms)==1 else f'if side then {terms[0]} else {terms[1]}'))
            vs.append(f'  · cases side\n    · exact ok{terms[-1]}\n    · exact ok{terms[0]}\n')
        s+=f'def grp{j} (n : ℕ) (side : Bool) : Cell :=\n  match n with\n'+'\n'.join(cases)+'\n  | _ => .leaf []\n'
    assert root==len(reference)==21 and count==42
    s+='''
def group (i : Fin 4) (b : Band) (side : Bool) : Cell :=
  if i=1 then grp1 b.lo side else grp2 b.lo side
theorem verified (i : Fin 4) (hi : i=1 ∨ i=2) (b : Band) (hb : b ∈ bands) (side : Bool) :
    Cell.verify (planes i b side) (group i b side) = true := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hi with rfl|rfl <;> rcases hb with '''+'|'.join(['rfl']*10)+'\n'+''.join(vs)+'''
def CellExclusion : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ), 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 → (∀ j, O.X j ≤ O.X i) →
      ∀ b ∈ bands, ∀ side, ∀ vs ∈ (group i b side).leaves, abc O ∈ hull vs → False

theorem cells (ex : CellExclusion) : E3 := by
  apply e3
  intro V _ _ s hd O hp hh i hi hm b hb hx
  obtain ⟨side,hf⟩ := feasible hi hm hx
  obtain ⟨vs,hv,he⟩ := Cell.cover (bounded i b side) hf (verified i hi b hb side)
  exact ex V s hd O hp hh i hi hm b hb side vs hv he
end Kuramoto.Near.Exterior
'''
    print('CERTIFIED',root,empty,count,nv)
    (out/'E3Cells.lean').write_text(s)
if __name__=='__main__':emit()
