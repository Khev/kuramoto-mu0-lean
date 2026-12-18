"""Generate closed rectangle joins from the shorter UNIFIED route."""
from generate import *
from route import getrows,alternate
from fractions import Fraction as F
def f(x):return '({})'.format(x)
def main():
    rows=[(name,*(F(str(x)) for x in (l,h,a,b)),j) for key in alternate if key!='W5'
          for i,(j,l,h,a,b) in enumerate(getrows(key)) for name in [f'{key}_{i}']]
    outText='''import Kuramoto.Near.Join
/-! PROVED closed joins, conditional on the listed packet propositions.
    The entries are generated from the pinned W14 + U106 route. -/
namespace Kuramoto.Near
open Mu0
structure Remaining : Prop where
'''
    for name,l,h,a,b,j in rows:
        l=max(l,F(".0101"))
        line=f'Zone {j if j else "j"} {f(l)} {f(h)} {f(a)} {f(b)}'
        if not j:line='∀ j : Fin 4, j = 1 ∨ j = 2 → '+line
        outText+=f'  {name} : {line}\n'
    widths=list(map(F,['.0101','.0252','.031','.038','.05','.075','.106']))
    for orient in (1,2):
        slabs=[]
        for num,(l,h) in enumerate(zip(widths,widths[1:])):
            m=F(1,4)
            terms=[]
            allrows=rows+[('first',F('.0101'),F('.106'),m,F('.26142'),orient)]
            while m<F('.37'):
                b,a,t,name,j=max((b,a,r,name,j) for name,q,r,a,b,j in allrows if j in (orient,0) and q<=l and h<=r and a<=m<b)
                ref=f'(first {orient})' if name=='first' else f'd.{name}' if j else f'(d.{name} {orient} (by decide))'
                terms.append((ref,m,b))
                m=b
            name=f'o{orient}w{num}'
            outText+=f'\nlemma {name} (d : Remaining) : Zone {orient} {f(l)} {f(h)} (1/4) (37/100) := by\n'
            for ref,a,b in terms[:-1]:outText+=f'  refine Zone.mass (b:={f(b)}) ({ref}.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num\n'
            outText+=f'  apply {terms[-1][0]}.weaken <;> norm_num\n'
            slabs.append(f'({name} d)')
        outText+=f'\nlemma orientation{orient} (d : Remaining) : Zone {orient} (101/10000) (53/500) (1/4) (37/100) :=\n  '+'.width '.join(slabs[:2])+''.join(' |>.width '+s for s in slabs[2:])+'\n'
    outText+='''
theorem middle_assembly (w : Width) (d : Remaining) : MiddleExclusion := by
  intro V _ _ s hd O a b
  have r := w V s hd O a b
  rcases O.heaviest with h|h
  · exact orientation1 d V s hd O h a b (quarter O h) (r 1)
  · exact orientation2 d V s hd O h a b (quarter O h) (r 2)

theorem conditional (u : U1) (c : M1) (e : E3) (w : Width) (d : Remaining)
    (far : FarExclusion) : muC = mu0 :=
  critical_connectivity_eq (near_assembly u c e) (middle_assembly w d) far
end Kuramoto.Near
'''
    (out/'Route.lean').write_text(outText)
if __name__=='__main__':main()
