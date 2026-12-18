from e3price import *
import re
def emit():
 s='import Kuramoto.Near.Costs\nimport Kuramoto.Near.E3Bases\n'+hdr
 s+='structure BaseCosts : Prop where\n'
 for k in keys:s+=f'  {name(k)} : Safe Exterior.{name(k)}\n'
 (out/'Basis.lean').write_text(s+end)
 trees=re.findall(r'^def (tree\d_\d_\d) : Cell := (.*)$',(out/'E3Cells.lean').read_text(),re.M)
 t='import Kuramoto.Near.E3Cells\n'
 r=0
 for nm,start in trees:
    if start=='(.leaf [])':continue
    s=f'import Kuramoto.Near.E3Signs{r}\nimport Kuramoto.Near.Basis\n'+hdr
    for b,(V,W) in enumerate(rows[r]):
        j=f'{r}_{b}'
        s+=f'theorem cover{j} (h : BaseCosts) : Covers (.leaf (items{j}.map Item.v)) :=\n  Covers.ofTable accept{j} ⟨'+',\n    '.join(mix(w,True) for w in W)+',True.intro⟩\n'
    (out/f'E3Valid{r}.lean').write_text(s+end)
    t+=f'import Kuramoto.Near.E3Valid{r}\n'
    r+=1
 t+=hdr
 r=0
 for nm,start in trees:
    if start=='(.leaf [])':expr='Covers.empty'
    else:
        ids=iter(range(len(rows[r])))
        def go(W):
            if type(W)!=dict:return f'(cover{r}_{next(ids)} h)'
            u,v=W['parts']
            return f'(Covers.fork {go(u)} {go(v)})'
        expr=go(D['rows'][str(r)])
        assert not list(ids)
        r+=1
    t+=f'theorem {nm}C (h : BaseCosts) : Covers {nm} := {expr}\n'
 t+='''
theorem all_covered (h : BaseCosts) (i : Fin 4) (hi : i=1 ∨ i=2) (b : Band)
    (hb : b ∈ bands) (side : Bool) : Covers (group i b side) := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hi with rfl|rfl <;> rcases hb with '''+'|'.join(['rfl']*10)+'\n'
 for j in [1,2]:
    for n in range(10):
        t+=f'  · cases side\n    · exact tree{j}_{n}_{int(n<4)}C h\n    · exact tree{j}_{n}_0C h\n'
 t+='''
theorem by_prices (h : BaseCosts) : E3 := by
  apply cells
  intro V _ _ s hd O hp hh i hi hm b hb side
  exact all_covered h i hi b hb side V s hd O hp hh
'''
 (out/'E3Join.lean').write_text(t+end)
if __name__=='__main__':emit()
