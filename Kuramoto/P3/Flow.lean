import Kuramoto.P3.Defs
import Kuramoto.P3.BoundedFlow

/-! # All-time Kuramoto flow on real phase lifts
PROVED: boundedness, global Lipschitz continuity, smooth vector field, existence,
uniqueness, group law, stationary equilibria, and invertibility of time maps.
-/
open Finset
open scoped NNReal Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma field_norm_le (θ : V → ℝ) : ‖field G θ‖ ≤ Fintype.card V := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro u
  unfold field
  calc
    ‖∑ v, if G.Adj u v then Real.sin (θ v - θ u) else 0‖
        ≤ ∑ v, ‖if G.Adj u v then Real.sin (θ v - θ u) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _v : V, (1 : ℝ) := by
      apply sum_le_sum
      intro v hv
      split_ifs
      · exact Real.abs_sin_le_one _
      · norm_num
    _ = Fintype.card V := by simp

lemma field_lipschitz : LipschitzWith (2 * (Fintype.card V : ℝ≥0)) (field G) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro θ ψ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro u
  simp only [Pi.sub_apply, field, ← sum_sub_distrib]
  calc
    ‖∑ v, ((if G.Adj u v then Real.sin (θ v - θ u) else 0) -
        (if G.Adj u v then Real.sin (ψ v - ψ u) else 0))‖
        ≤ ∑ v, ‖(if G.Adj u v then Real.sin (θ v - θ u) else 0) -
          (if G.Adj u v then Real.sin (ψ v - ψ u) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _v : V, 2 * ‖θ - ψ‖ := by
      apply sum_le_sum
      intro v hv
      split_ifs with ha
      · calc
          ‖Real.sin (θ v - θ u) - Real.sin (ψ v - ψ u)‖
              ≤ ‖(θ v - θ u) - (ψ v - ψ u)‖ := Real.abs_sin_sub_sin_le _ _
          _ = ‖(θ - ψ) v - (θ - ψ) u‖ := by congr 1; simp; ring
          _ ≤ ‖(θ - ψ) v‖ + ‖(θ - ψ) u‖ := norm_sub_le _ _
          _ ≤ 2 * ‖θ - ψ‖ := by
            have h1 := norm_le_pi_norm (θ - ψ) v
            have h2 := norm_le_pi_norm (θ - ψ) u
            linarith
      · simp
    _ = ↑(2 * (Fintype.card V : ℝ≥0)) * ‖θ - ψ‖ := by
      simp [NNReal.coe_mul]; ring

lemma field_contDiff {k : ℕ∞} : ContDiff ℝ k (field G) := by
  apply contDiff_pi.mpr
  intro u
  unfold field
  apply ContDiff.sum
  intro v hv
  split_ifs
  · exact Real.contDiff_sin.comp ((contDiff_apply ℝ (fun _ : V => ℝ) v).sub
      (contDiff_apply ℝ (fun _ : V => ℝ) u))
  · exact contDiff_const

noncomputable def flow : (V → ℝ) → ℝ → V → ℝ :=
  boundedFlow (field_lipschitz G) (L := Fintype.card V) (field_norm_le G)

lemma flow_zero (θ : V → ℝ) : flow G θ 0 = θ :=
  boundedFlow_zero _ _ θ

lemma flow_hasDerivAt (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (flow G θ) (field G (flow G θ t)) t :=
  boundedFlow_hasDerivAt _ _ θ t

lemma flow_isTrajectory (θ : V → ℝ) : IsTrajectory G (flow G θ) := flow_hasDerivAt G θ

lemma flow_unique {θ : V → ℝ} {γ : ℝ → V → ℝ}
    (h0 : γ 0 = θ) (hγ : IsTrajectory G γ) : γ = flow G θ :=
  boundedFlow_unique _ _ h0 hγ

lemma flow_add (θ : V → ℝ) (s t : ℝ) :
    flow G θ (t+s) = flow G (flow G θ s) t := boundedFlow_add _ _ θ s t

lemma flow_equilibrium {p : V → ℝ} (hp : IsEquilibrium G p) (t : ℝ) : flow G p t = p := by
  have hf : field G p = 0 := funext hp
  have h := flow_unique G (γ := fun _ => p) rfl (fun t => by
    simpa [hf] using (hasDerivAt_const t p))
  exact (congrFun h t).symm

lemma flow_time_bijective (t : ℝ) : Function.Bijective (fun θ => flow G θ t) := by
  have hinv (θ : V → ℝ) : flow G (flow G θ t) (-t) = θ := by
    rw [← flow_add, neg_add_cancel, flow_zero]
  have hinv' (θ : V → ℝ) : flow G (flow G θ (-t)) t = θ := by
    rw [← flow_add, add_neg_cancel, flow_zero]
  have hl : Function.LeftInverse (fun θ => flow G θ (-t)) (fun θ => flow G θ t) := hinv
  have hr : Function.RightInverse (fun θ => flow G θ (-t)) (fun θ => flow G θ t) := hinv'
  exact ⟨hl.injective, hr.surjective⟩
end Kuramoto.P3
