from pathlib import Path
s=''.join(f'import Kuramoto.Middle.W11Layouts.C{i}\n' for i in range(29))
s+='''import Kuramoto.Middle.Primary
/-! End-to-end signed W11 k6 exclusion, with no packet proof parameters. -/
namespace Kuramoto.Middle.Completed
open Kuramoto.Near Mu0 PrismGeometry PrismAssembly
noncomputable section

theorem W11_k6_region {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hl : (47/1000:ℝ) ≤ O.sheets.width) (hh : O.sheets.width ≤ (7/125:ℝ))
    (ha : (261705/1000000:ℝ) ≤ max (O.X 1) (O.X 2))
    (hb : max (O.X 1) (O.X 2) ≤ (26189/100000:ℝ)) : False := by
  let d := max (O.X 1) (O.X 2)-1/4
  have hp : 0<d := by dsimp [d]; linarith
  have hr : d ∈ Set.Icc (2341/200000:ℝ) (1189/100000) := by
    dsimp [d]; constructor <;> linarith
  have hz : O.sheets.z ∈ Set.Icc ((47/1000:ℝ)^2) ((7/125:ℝ)^2) := by
    rw [← O.sheets.width_sq]
    constructor <;> nlinarith [O.sheets.width_nonneg]
  obtain ⟨o,ho⟩ := ordered_root O (show 1/4 < max (O.X 1) (O.X 2) by linarith)
  obtain ⟨n,T,hm,hT⟩ := W11Mesh.cover o ho
  fin_cases o
'''
for o,(start,stop) in enumerate([(0,12),(12,22),(22,29)]):
 s+=f'  · change (n,T) ∈ W11Mesh.mesh{o}.leaves (root {o}) at hm\n    rw [W11Mesh.leaves{o}] at hm\n    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm\n    rcases hm with '+ '|'.join(f'⟨hn,hU{i}⟩' for i in range(start,stop))+'\n'
 for i in range(start,stop):
  s+=f'    · rw [hU{i}] at hT\n      exact W11Layouts.C{i}.exclude O hd d hp hT hr hz\n'
s+='''
theorem W11_k6 : ∀ j : Fin 4, j=1 ∨ j=2 →
    Zone j (50/1000) (56/1000) (261705/1000000) (26189/100000) := by
  intro j hj V _ _ s hd O hm hl hh ha hb
  have hmax : max (O.X 1) (O.X 2)=O.X j := by
    rcases hj with rfl|rfl
    · exact max_eq_left (hm 2)
    · exact max_eq_right (hm 1)
  apply W11_k6_region hd O (by linarith) (by linarith)
  · rwa [hmax]
  · rwa [hmax]
end
end Kuramoto.Middle.Completed
'''
Path('lean/Kuramoto/Middle/W11Complete.lean').write_text(s)
