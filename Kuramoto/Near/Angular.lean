import Kuramoto.Near.Mixed
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section

/-- The remaining U1 tests involve a single inner field and its outer completion.
    No exterior mass table occurs. -/
def Angular : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 1/10^8 →
      0 < O.sheets.radianSq → O.sheets.radianSq ≤ (2/10^8:ℝ)^2 → Input O →
      Kuramoto.Near.Central.Tight O → ∀ A B C σ, Paid O A B C σ →
      ∃ (f : Test V) (m : Majorant V), Stars O f ∧ Inner O f m

theorem angular_core (u : Angular) : TestsOnCore := by
  intro V _ _ s hd O hp hh hl _ hi ht A B C σ hm
  obtain ⟨f,m,hf,he⟩ := u V s hd O hp hh hl (rms O hh).1 hi ht A B C σ hm
  refine ⟨f,mixed O f he,?_⟩
  have h : 0 ≤ meanSq O 60 Real.sin := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,star_bound O hh hf]
end
end Kuramoto.Near.Ultra
