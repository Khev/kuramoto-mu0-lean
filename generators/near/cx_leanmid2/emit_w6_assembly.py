from pathlib import Path
import json
stats=json.loads(Path('signed-scalar-W6.json').read_text())
s=''.join(f'import Kuramoto.Middle.W6Layouts.C{i}\n' for i in range(len(stats)))
s+='''import Kuramoto.Middle.Primary
/-! End-to-end W6 t5 and t4 exclusions with the fixed signed interfaces. -/
namespace Kuramoto.Middle.Completed
open Kuramoto.Near Mu0 PrismGeometry PrismAssembly
noncomputable section
'''
for family in ['t5','t4']:
 num=family[1:];M='W6Mesh'+num
 rlo,rhi,hlo,hhi,mlo,mhi=('59/5000','3/250','73/1000','89/1000','1309/5000','131/500') if family=='t5' else ('233/20000','237/20000','7/125','73/1000','5233/20000','5237/20000')
 s+=f'''
theorem W6_{family}_region {{V : Type}} [Fintype V] [Nonempty V] {{s : Far.St V}}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hl : ({hlo}:ℝ) ≤ O.sheets.width) (hh : O.sheets.width ≤ ({hhi}:ℝ))
    (ha : ({mlo}:ℝ) ≤ max (O.X 1) (O.X 2))
    (hb : max (O.X 1) (O.X 2) ≤ ({mhi}:ℝ)) : False := by
  let d := max (O.X 1) (O.X 2)-1/4
  have hp : 0 < d := by dsimp [d]; linarith
  have hr : d ∈ Set.Icc ({rlo}:ℝ) ({rhi}) := by
    dsimp [d]; constructor <;> linarith
  have hz : O.sheets.z ∈ Set.Icc (({hlo}:ℝ)^2) (({hhi}:ℝ)^2) := by
    rw [← O.sheets.width_sq]
    constructor <;> nlinarith [O.sheets.width_nonneg]
  obtain ⟨o,ho⟩ := ordered_root O (show 1/4 < max (O.X 1) (O.X 2) by linarith)
  obtain ⟨n,T,hm,hT⟩ := {M}.cover o ho
  fin_cases o
'''
 for o in range(3):
  leaves=[i for i,x in enumerate(stats) if x['family']==family and x['order']==o]
  s+=f'  · change (n,T) ∈ {M}.mesh{o}.leaves (root {o}) at hm\n    rw [{M}.leaves{o}] at hm\n    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm\n    rcases hm with '+ '|'.join(f'⟨hn,hU{i}⟩' for i in leaves)+'\n'
  for i in leaves:s+=f'    · rw [hU{i}] at hT\n      exact W6Layouts.C{i}.exclude O hd d hp hT hr hz\n'
 lo,hi,lowmass,himass=('73/1000','89/1000','26180/100000','262/1000') if family=='t5' else ('56/1000','73/1000','26165/100000','26185/100000')
 s+=f'''
theorem W6_{family} : ∀ j : Fin 4, j=1 ∨ j=2 →
    Zone j ({lo}) ({hi}) ({lowmass}) ({himass}) := by
  intro j hj V _ _ s hd O hm hl hh ha hb
  have hmax : max (O.X 1) (O.X 2)=O.X j := by
    rcases hj with rfl|rfl
    · exact max_eq_left (hm 2)
    · exact max_eq_right (hm 1)
  apply W6_{family}_region hd O (by linarith) (by linarith)
  · rw [hmax]; linarith
  · rw [hmax]; linarith
'''
s+='end\nend Kuramoto.Middle.Completed\n';Path('lean/Kuramoto/Middle/W6Complete.lean').write_text(s)
