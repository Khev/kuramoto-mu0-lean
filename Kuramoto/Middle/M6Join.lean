import Kuramoto.Near.Join
/-! PROVED. M6's second-smallest restriction requires all three edge trees. -/
namespace Kuramoto.Middle.M6
open Mu0 Kuramoto.Near
noncomputable section

def Part (j : Fin 4) (lower upper : ℝ) (domain : (Fin 4 → ℝ) → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, (∀ i, O.X i ≤ O.X j) →
      3/40 ≤ O.sheets.width → O.sheets.width ≤ 53/500 →
      lower ≤ O.X j → O.X j ≤ upper → domain O.X → False

structure Fragments : Prop where
  core1 : Part 1 (26189/100000) (299/1000) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  core2 : Part 2 (26189/100000) (57/200) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  edge1B : Part 1 (265/1000) (299/1000) (fun X => X 2 ≤ 235/1000)
  edge1C : Part 1 (265/1000) (299/1000) (fun X => X 3 ≤ 235/1000)
  edge2C : Part 2 (265/1000) (57/200) (fun X => X 3 ≤ 235/1000)

lemma maximum_lower {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} (O : OrderedSheets θ)
    {j t : Fin 4} (hm : ∀ i, O.X i ≤ O.X j) (ht : O.X t ≤ 235/1000)
    (hw : O.X 0 ≤ O.X t) (ht0 : t ≠ 0) : 265/1000 ≤ O.X j := by
  have he := O.mass_one
  rw [Fin.sum_univ_four] at he
  fin_cases t <;> norm_num at ht hw ht0
  · have h := hm 2
    have h' := hm 3
    linarith
  · have h := hm 1
    have h' := hm 3
    linarith
  · have h := hm 1
    have h' := hm 2
    linarith

theorem Fragments.zone1 (d : Fragments) :
    Zone 1 (3/40) (53/500) (26189/100000) (299/1000) := by
  intro V _ _ s hd O hm hl hh ha hb
  by_cases hB : 235/1000 ≤ O.X 2
  · by_cases hC : 235/1000 ≤ O.X 3
    · exact d.core1 V s hd O hm hl hh ha hb ⟨hB,hC⟩
    · have hC' : O.X 3 ≤ 235/1000 := le_of_not_ge hC
      exact d.edge1C V s hd O hm hl hh (maximum_lower O hm hC' (O.W_le 3) (by decide)) hb hC'
  · have hB' : O.X 2 ≤ 235/1000 := le_of_not_ge hB
    exact d.edge1B V s hd O hm hl hh (maximum_lower O hm hB' (O.W_le 2) (by decide)) hb hB'

theorem Fragments.zone2 (d : Fragments) :
    Zone 2 (3/40) (53/500) (26189/100000) (57/200) := by
  intro V _ _ s hd O hm hl hh ha hb
  have hB : 235/1000 ≤ O.X 2 := by linarith only [quarter O hm]
  by_cases hC : 235/1000 ≤ O.X 3
  · exact d.core2 V s hd O hm hl hh ha hb ⟨hB,hC⟩
  · have hC' : O.X 3 ≤ 235/1000 := le_of_not_ge hC
    exact d.edge2C V s hd O hm hl hh (maximum_lower O hm hC' (O.W_le 3) (by decide)) hb hC'

end
end Kuramoto.Middle.M6
