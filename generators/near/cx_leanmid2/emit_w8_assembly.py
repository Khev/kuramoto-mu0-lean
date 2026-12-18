from pathlib import Path
import json
stats=json.loads(Path('signed-scalar-W8.json').read_text());n=len(stats)
s=''.join(f'import Kuramoto.Middle.W8Layouts.C{i}\n' for i in range(n))
s+='''import Kuramoto.Middle.Primary
/-! End-to-end W8 t12 exclusion on actual ordered finite laws. -/
namespace Kuramoto.Middle.Completed
open Kuramoto.Near Mu0 PrismGeometry PrismAssembly
noncomputable section

theorem W8_t12_region {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hl : (7/125:ℝ) ≤ O.sheets.width) (hh : O.sheets.width ≤ (73/1000:ℝ))
    (ha : (5237/20000:ℝ) ≤ max (O.X 1) (O.X 2))
    (hb : max (O.X 1) (O.X 2) ≤ (131/500:ℝ)) : False := by
  let d := max (O.X 1) (O.X 2)-1/4
  have hp : 0 < d := by dsimp [d]; linarith
  have hr : d ∈ Set.Icc (237/20000:ℝ) (3/250) := by
    dsimp [d]; constructor <;> linarith
  have hz : O.sheets.z ∈ Set.Icc ((7/125:ℝ)^2) ((73/1000:ℝ)^2) := by
    rw [← O.sheets.width_sq]
    constructor <;> nlinarith [O.sheets.width_nonneg]
  obtain ⟨o,ho⟩ := ordered_root O (show 1/4 < max (O.X 1) (O.X 2) by linarith)
  obtain ⟨n,T,hm,hT⟩ := W8Mesh.cover o ho
  fin_cases o
'''
for o in range(3):
 leaves=[i for i,x in enumerate(stats) if x['order']==o]
 s+=f'  · change (n,T) ∈ W8Mesh.mesh{o}.leaves (root {o}) at hm\n    rw [W8Mesh.leaves{o}] at hm\n    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm\n    rcases hm with '+ '|'.join(f'⟨hn,hU{i}⟩' for i in leaves)+'\n'
 for i in leaves:s+=f'    · rw [hU{i}] at hT\n      exact W8Layouts.C{i}.exclude O hd d hp hT hr hz\n'
s+='''
theorem W8_t12 : ∀ j : Fin 4, j=1 ∨ j=2 →
    Zone j (56/1000) (73/1000) (26185/100000) (262/1000) := by
  intro j hj V _ _ s hd O hm hl hh ha hb
  have hmax : max (O.X 1) (O.X 2)=O.X j := by
    rcases hj with rfl|rfl
    · exact max_eq_left (hm 2)
    · exact max_eq_right (hm 1)
  apply W8_t12_region hd O (by linarith) (by linarith)
  · rw [hmax]; linarith
  · rw [hmax]; linarith
end
end Kuramoto.Middle.Completed
'''
Path('lean/Kuramoto/Middle/W8Complete.lean').write_text(s)
