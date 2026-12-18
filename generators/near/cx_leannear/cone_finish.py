from cone_data import *
import re
h='''namespace Kuramoto.Near.Cone
open Kuramoto.Near.Tree Kuramoto.Near.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
end='end Kuramoto.Near.Cone\n'
def generate(k):
 body,xs=make(k)
 assert body in (out/('C'+k+'.lean')).read_text()
 s='import Kuramoto.Near.Transport\nimport Kuramoto.Near.E3Bases\n'+h+f'namespace M{k}\n'+body
 s+='''def F : Field := ![p0,p1,p2,p3]
theorem J (i : Fin 4) : (F i).j = i := by fin_cases i <;> rfl
theorem D (i : Fin 4) : 0 < (F i).d := by fin_cases i <;> decide +kernel
'''
 d=data('E3','outer/'+k+'.json')
 for j in range(4):
    b,_,_,_,_,_,q=[P([rat(v[j]) for v in r]) for r in d['P']]
    ts=[]
    for z in [829,-829]:
        t=tree([integer(bern(10)*matrix([p(P([0,Q(z,1000)]))],10)) for p in [b,-q]])
        ts.append(t)
    s+=f'theorem b{j} : Bound (F {j}) := b_sound (D {j}) (t:={ts[0]}) (r:={ts[1]}) (by decide +kernel) (by decide +kernel)\n'
 s+='theorem b (i : Fin 4) : Bound (F i) := by\n  fin_cases i\n'+''.join(f'  · exact b{j}\n' for j in range(4))
 for key in keys:
    if key[:-2]==k:
      s+=f'theorem s{name(key)} (g : Good F) : Safe {name(key)} := safe g (r:={str(key[-2]=="-").lower()}) (t:={key[-1]}) (by decide +kernel)\n'
 (out/('M'+k+'.lean')).write_text(s+f'end M{k}\n'+end)
def emit():
 for k in B:generate(k)
 s='import Kuramoto.Near.E3Join\n'+''.join(f'import Kuramoto.Near.M{k}\n' for k in B)+h
 s+='structure Wedges : Prop where\n'
 for k in B:s+=f'  h{k} : ∀ i j, Wedge (M{k}.F i) (M{k}.F j)\n'
 s+='theorem from_wedges (w : Wedges) : E3 := by\n'
 for k in B:s+=f'  have g{k} : Good M{k}.F := ⟨M{k}.J,M{k}.D,M{k}.b,w.h{k}⟩\n'
 s+='  apply by_prices\n  exact ⟨'+',\n    '.join(f'M{x[:-2]}.s{name(x)} g{x[:-2]}' for x in keys)+'⟩\n'
 (out/'Wedges.lean').write_text(s+end)
 for k in B:
    s=f'import Kuramoto.Near.C{k}\nimport Kuramoto.Near.M{k}\n'+h+f'namespace C{k}\n'
    s+=f'theorem proves (i j : Fin 4) : Wedge (M{k}.F i) (M{k}.F j) := by\n  fin_cases i <;> fin_cases j\n'
    for i,j in product(range(4),repeat=2):
        s+=f'  · exact wedge_sound (M{k}.D {i}) (M{k}.D {j}) h{i}_{j}_a h{i}_{j}_b\n'
    (out/f'Wedge{k}.lean').write_text(s+f'end C{k}\n'+end)
 s='import Kuramoto.Near.Wedges\n'+''.join(f'import Kuramoto.Near.Wedge{k}\n' for k in B)+h
 s+='theorem complete : E3 := from_wedges ⟨'+',\n  '.join(f'C{k}.proves' for k in B)+'⟩\n'
 (out/'E3.lean').write_text(s+end)
if __name__=='__main__':emit()
