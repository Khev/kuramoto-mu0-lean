import Kuramoto.Near.U1SmallStarGeometry
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

lemma small_recipe_bound {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) (hs : |u| ≤ 1/10)
    (hout : 60/500000 < |u|) (hv' : |v| ≤ |u|) :
    recipeKernel V r t i u j v ≤ max (referenceActual V i u j) 0+
      200*|u| *|v|+6000*v^2 := by
  by_cases hopp : j=i+2
  · subst j
    have he := small_opposite_recipe hh i hu hv hs hv'
    have hp : 0 ≤ max (referenceActual V i u (i+2)) 0+200*|u| *|v|+6000*v^2 := by positivity
    exact he.trans hp
  have hj : j=i ∨ j=i+1 ∨ i=j+1 := by
    rcases four_cases i j with he|he|he|he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact False.elim (hopp he)
    · exact Or.inr (Or.inr he)
  have huo : ¬|u| ≤ 60/500000 := not_le_of_gt hout
  have hl := outer_reference_distance_bound hh i j hu
  have hδ := (completed_uniform hh j hv).2.2
  have hcross := partner_cross_uniform hh i j hu hv
  have hτ := (outer_uniform hh i hu).2.1
  have hβ := (completed_uniform hh j hv).1
  have he := (completed_uniform hh j hv).2.1
  have hk := extended_small_cost (β := (outerRecipe V i u).β)
    (D := Star.delta (j-i)-u) (t:=u)
    (hv.trans (by linarith only [Real.pi_lt_four]))
    (norm2_nonnegative (referenceDelta V i u j)) (norm2_nonnegative (partnerDelta V r t j v))
    hβ he hδ hτ hl hcross (small_linear_bound hh i j hu hs hj)
    (small_cross_bound hh i j hu hv hj)
  rw [←outer_partner_form i j huo,←outer_reference_form] at hk
  exact hk.trans (by linarith only [le_max_left (referenceActual V i u j) 0])

lemma ordered_recipe_bound {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4)
    (hout : 60/500000 < |u|) (hv' : |v| ≤ |u|) :
    recipeKernel V r t i u j v ≤ max (referenceActual V i u j) 0+
      coeff u*|u| *|v|+6000*v^2 := by
  by_cases hs : |u| ≤ 1/10
  · simpa only [coeff,ite_eq_left hs] using small_recipe_bound hh i j hu hv hs hout hv'
  · have he := large_recipe_bound hh i j hu hv (lt_of_not_ge hs)
    simp only [coeff,ite_eq_right hs]
    exact he.trans (by linarith only [le_max_left (referenceActual V i u j) 0])

variable {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)

theorem completed_stars {V r t : ℝ} (hh : Assumptions V r t)
    (ht : Kuramoto.Near.Central.Tight O) : Stars O (completedTest O hh) := by
  intro u hu
  let rj := fun j => max (referenceActual V (O.label u) (O.offset u) j) 0
  obtain ⟨_,hcredit⟩ := actual_reference_stars hh (O.offset_abs u) (O.label u) (tight_cap O ht)
  refine ⟨rj,fun _ => le_max_right _ _,?_,?_⟩
  · have hi : ¬|O.offset u| ≤ 60/500000 := not_le_of_gt hu
    change (∑ j, max (referenceActual V (O.label u) (O.offset u) j) 0*O.X j) ≤ _
    simp only [completedTest,completedRecipe,ite_eq_right hi]
    have hsum : (∑ j, max (referenceActual V (O.label u) (O.offset u) j) 0*O.X j)=
        ∑ j, O.X j*max (referenceActual V (O.label u) (O.offset u) j) 0 := by
      apply sum_congr rfl;intro j _;ring
    rw [hsum]
    linarith only [hcredit]
  · intro v hv
    rw [completed_kernel O hh]
    exact ordered_recipe_bound hh _ _ (O.offset_abs u) (O.offset_abs v) hu hv
end
end Kuramoto.Near.Ultra.AngularData
