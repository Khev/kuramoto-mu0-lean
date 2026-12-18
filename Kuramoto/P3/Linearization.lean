import Kuramoto.P3.Dependence

/-! # The variational field (not yet differentiability of the flow)
The derivative of the network vector field is constructed explicitly. Its
quadratic form is minus the potential Hessian, as required for saddle expansion.
-/
open Finset
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def fieldLinearization (θ : V → ℝ) : (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi (fun u => ∑ v, if G.Adj u v then
    Real.cos (θ v - θ u) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) u) else 0)

lemma fieldLinearization_apply (θ η : V → ℝ) (u : V) :
    fieldLinearization G θ η u =
      ∑ v, if G.Adj u v then Real.cos (θ v - θ u) * (η v - η u) else 0 := by
  simp only [fieldLinearization, ContinuousLinearMap.pi_apply,
    sum_apply]
  apply sum_congr rfl
  intro v hv
  split_ifs <;> simp

lemma field_hasFDerivAt (θ : V → ℝ) : HasFDerivAt (field G) (fieldLinearization G θ) θ := by
  unfold fieldLinearization field
  apply hasFDerivAt_pi.mpr
  intro u
  apply HasFDerivAt.fun_sum
  intro v hv
  split_ifs
  · exact ((hasFDerivAt_apply v θ).sub (hasFDerivAt_apply u θ)).sin
  · exact hasFDerivAt_const _ _

lemma field_fderiv (θ : V → ℝ) : fderiv ℝ (field G) θ = fieldLinearization G θ :=
  (field_hasFDerivAt G θ).fderiv

lemma fieldLinearization_quadratic (θ η : V → ℝ) :
    ∑ u, η u * fieldLinearization G θ η u = -hessForm G θ η := by
  classical
  simp only [fieldLinearization_apply, mul_sum]
  have hs : (∑ u, ∑ v, if G.Adj u v then
      η u * Real.cos (θ v - θ u) * (η v - η u) else 0) =
    ∑ u, ∑ v, if G.Adj u v then
      η v * Real.cos (θ v - θ u) * (η u - η v) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp only [G.adj_comm v u]
    split_ifs
    · rw [← neg_sub (θ u) (θ v), Real.cos_neg]
    · rfl
  have he : (∑ u, ∑ v, if G.Adj u v then
      η u * Real.cos (θ v - θ u) * (η v - η u) else 0) +
    (∑ u, ∑ v, if G.Adj u v then
      η v * Real.cos (θ v - θ u) * (η u - η v) else 0) =
    -(∑ u, ∑ v, if G.Adj u v then
      Real.cos (θ u - θ v) * (η u - η v)^2 else 0) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro u hu
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro v hv
    split_ifs
    · rw [← neg_sub (θ u) (θ v), Real.cos_neg]; ring
    · ring
  have hmul : (∑ u, ∑ v, η u *
      (if G.Adj u v then Real.cos (θ v - θ u) * (η v - η u) else 0)) =
    ∑ u, ∑ v, if G.Adj u v then
      η u * Real.cos (θ v - θ u) * (η v - η u) else 0 := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    split_ifs <;> ring
  rw [hmul]
  unfold hessForm
  linarith
end Kuramoto.P3
