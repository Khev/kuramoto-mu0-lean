import Kuramoto.Near.U1LocalBudget
import Kuramoto.Near.U1StarBernstein
import Kuramoto.Near.U1PartnerCosts
/-! PROVED partial U1 delivery. This root supplies no Ultra.Angular instance.
LocalBudget, adjacent-majorant positivity and the compatible outer completion
remain explicit obligations; see LEANNEAR2.md. -/
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section

variable {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)
  {A B C σ : ℝ}

theorem axis_majorant (ha : Axis O A B C σ) :
    let m := majorant O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ)
    (∀ u, (∑ j, (m.err u j)^2) ≤ 19*(power O u)^2) ∧
    (∀ u j, 0 ≤ m.price u j) ∧
    (∀ u v, O.label u=O.label v → 0 ≤ m.bound O u v) ∧
    (∀ u v, O.label v=O.label u+2 → 0 ≤ m.bound O u v) ∧
    (∀ u v, ¬(|O.offset u| ≤ 60/500000 ∧ |O.offset v| ≤ 60/500000) →
      0 ≤ m.bound O u v) := by
  have hh := assumptions ha.hA ha.hB ha.hC ha.hl ha.hu
  exact ⟨majorant_small O hh,price_nonnegative O hh,bound_same_nonnegative O hh,
    bound_opposite_nonnegative O hh,bound_with_outer O hh⟩

theorem tight_cap (ht : Kuramoto.Near.Central.Tight O) :
    ∀ j, 0 ≤ O.X j ∧ O.X j ≤ Star.cap := by
  obtain ⟨h0,h1,h2,h3⟩ := tight_massbox O ht
  intro j
  refine ⟨O.mass_nonneg j,?_⟩
  fin_cases j
  · exact h0.2.trans (by norm_num [Star.cap])
  · exact h1.2.trans (by norm_num [Star.cap])
  · exact h2.2.trans (by norm_num [Star.cap])
  · exact h3.2.trans (by norm_num [Star.cap])

/-- This is the reference-star theorem; partner errors are not asserted here. -/
theorem axis_reference_stars (ha : Axis O A B C σ) (ht : Kuramoto.Near.Central.Tight O)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi/4) :
    let U := a+σ*maV A B C σ
    0 ≤ (Star.choose U t).β ∧
    (∑ j, O.X j*max (Star.referenceValue U t (Star.choose U t) j) 0)-
      mu0*(Star.choose U t).β ≤ -credit t*t^2 := by
  have hh := assumptions ha.hA ha.hB ha.hC ha.hl ha.hu
  exact Star.reference_stars (parameter_weights hh).1 h0 h1 (tight_cap O ht)

end
end Kuramoto.Near.Ultra.AngularData
