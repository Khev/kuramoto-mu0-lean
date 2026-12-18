import Kuramoto.Middle.M6Edge23Cells
import Kuramoto.Middle.M6Edge23.Geometry
/-! The complete original M6 edge23 fragment, with no certificate premises. -/
namespace Kuramoto.Middle.M6Edge23
open Kuramoto.Near Mu0
noncomputable section
theorem edge2C : M6.Part 2 (265/1000) (57/200) (fun X => X 3 ≤ 235/1000) := by
  intro V _ _ s hd O hm hw0 hw1 hl hh hc
  have hp : 0 < O.sheets.width := by linarith
  rcases cover O hm hl hh hc hw0 hw1 with hb|hb
  · exact C0.exclude O hd hp hb
  · exact C1.exclude O hd hp hb
theorem zone2_of_core2
    (h : M6.Part 2 (26189/100000) (57/200)
      (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)) :
    Zone 2 (3/40) (53/500) (26189/100000) (57/200) := by
  intro V _ _ s hd O hm hw0 hw1 hl hh
  have hB : 235/1000 ≤ O.X 2 := by linarith only [quarter O hm]
  by_cases hC : 235/1000 ≤ O.X 3
  · exact h V s hd O hm hw0 hw1 hl hh ⟨hB,hC⟩
  · have hc : O.X 3 ≤ 235/1000 := le_of_not_ge hC
    exact edge2C V s hd O hm hw0 hw1
      (M6.maximum_lower O hm hc (O.W_le 3) (by decide)) hh hc

/-- The four explicit fragment obligations remaining after edge2C. -/
structure Remaining : Prop where
  core1 : M6.Part 1 (26189/100000) (299/1000) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  core2 : M6.Part 2 (26189/100000) (57/200) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  edge1B : M6.Part 1 (265/1000) (299/1000) (fun X => X 2 ≤ 235/1000)
  edge1C : M6.Part 1 (265/1000) (299/1000) (fun X => X 3 ≤ 235/1000)

theorem fragments (d : Remaining) : M6.Fragments :=
  ⟨d.core1,d.core2,d.edge1B,d.edge1C,edge2C⟩
end
end Kuramoto.Middle.M6Edge23
