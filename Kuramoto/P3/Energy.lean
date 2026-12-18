import Kuramoto.P3.Flow

/-! # Dissipation along the actual global network flow
These statements support, but do not replace, the Łojasiewicz convergence proof.
-/
open Finset
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma potential_gradient_pairing (θ η : V → ℝ) :
    (1/2 : ℝ) * (∑ u, ∑ v, if G.Adj u v then
      Real.sin (θ u-θ v)*(η u-η v) else 0) = -∑ u, field G θ u*η u := by
  have h1 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0)
      = ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
        - ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h2 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
      = -∑ u, field G θ u * η u := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold field
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [← neg_sub (θ v), Real.sin_neg]; ring
    · simp
  have h3 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0)
      = ∑ u, field G θ u * η u := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    unfold field
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm v u]
    split_ifs <;> simp
  rw [h1, h2, h3]; ring

lemma potential_hasDerivAt {γ : ℝ → V → ℝ} {t : ℝ} {η : V → ℝ}
    (hγ : HasDerivAt γ η t) :
    HasDerivAt (fun s => potential G (γ s)) (-∑ u, field G (γ t) u*η u) t := by
  rw [← potential_gradient_pairing G (γ t) η]
  unfold potential
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro u hu
  apply HasDerivAt.fun_sum
  intro v hv
  split_ifs
  · have h := (((hasDerivAt_pi.mp hγ) u).sub ((hasDerivAt_pi.mp hγ) v)).cos.const_sub 1
    simpa only [Pi.sub_apply, neg_mul, neg_neg] using h
  · exact hasDerivAt_const _ _

lemma flow_energy_hasDerivAt (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => potential G (flow G θ s))
      (-∑ u, (field G (flow G θ t) u)^2) t := by
  simpa only [pow_two] using potential_hasDerivAt G (flow_hasDerivAt G θ t)

lemma flow_energy_antitone (θ : V → ℝ) :
    Antitone (fun t => potential G (flow G θ t)) := by
  apply antitone_of_hasDerivAt_nonpos (flow_energy_hasDerivAt G θ)
  intro t
  exact neg_nonpos.mpr (sum_nonneg (fun u _ => sq_nonneg _))

lemma potential_nonneg (θ : V → ℝ) : 0 ≤ potential G θ := by
  unfold potential
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro u hu
  apply sum_nonneg
  intro v hv
  split_ifs
  · exact sub_nonneg.mpr (Real.cos_le_one _)
  · rfl

lemma sum_field_eq_zero (θ : V → ℝ) : ∑ u, field G θ u = 0 := by
  classical
  unfold field
  have hs : (∑ u, ∑ v, if G.Adj u v then Real.sin (θ v-θ u) else 0) =
    -(∑ u, ∑ v, if G.Adj u v then Real.sin (θ v-θ u) else 0) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u hu
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v hv
    simp only [G.adj_comm v u]
    split_ifs
    · rw [← neg_sub (θ v) (θ u), Real.sin_neg]
    · simp
  linarith

lemma flow_sum_hasDerivAt (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ u, flow G θ s u) 0 t := by
  rw [← sum_field_eq_zero G (flow G θ t)]
  exact HasDerivAt.fun_sum (fun u _ => (hasDerivAt_pi.mp (flow_hasDerivAt G θ t)) u)
lemma flow_sum_eq_initial (θ : V → ℝ) (t : ℝ) :
    ∑ u, flow G θ t u = ∑ u, θ u := by
  have hc := is_const_of_deriv_eq_zero
    (fun s => (flow_sum_hasDerivAt G θ s).differentiableAt)
    (fun s => (flow_sum_hasDerivAt G θ s).deriv) t 0
  simpa only [flow_zero] using hc
end Kuramoto.P3
