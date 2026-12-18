import Kuramoto.P3.Linearization
import Kuramoto.P2.Geometry

/-! # Flat square states
Unlike the local-minimum square exclusion in P2, these results use only the
nonnegative Hessian. Quarter-turn links are retained, as they must be for P3.
-/
open Finset
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {θ : V → ℝ}

lemma no_opposite_of_hess_nonneg (h : ∀ η, 0 ≤ hessForm G θ η)
    (hsq : ∀ u v, Real.sin (θ u - θ v) * Real.cos (θ u - θ v) = 0) {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) : Real.cos (θ v₀ - θ u₀) ≠ -1 := by
  classical
  intro hopp
  set c := θ u₀ with hc
  set η : V → ℝ := fun u => if Real.cos (θ u - c) = 1 then 1 else 0 with hη
  have h1 := h η
  have key : ∀ u v, (if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0) ≤ 0 := by
    intro u v
    split_ifs with huv
    · rw [P2.cos_diff (θ u) (θ v) c]
      simp only [hη]
      rcases P2.cs_cases (hsq u u₀) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases P2.cs_cases (hsq v u₀) with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [← hc] at a b a' b' <;> rw [a, b, a', b'] <;> norm_num
    · exact le_rfl
  have hu : Real.cos (θ u₀ - c) = 1 := by rw [hc, sub_self, Real.cos_zero]
  have hsum : ∑ u, ∑ v, (if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0) < 0 := by
    refine sum_neg' (fun u _ => sum_nonpos fun v _ => key u v) ⟨u₀, mem_univ _, ?_⟩
    refine sum_neg' (fun v _ => key u₀ v) ⟨v₀, mem_univ _, ?_⟩
    rw [if_pos hadj, ← hc, ← neg_sub, Real.cos_neg, hopp]
    simp only [hη, hu, hopp]
    norm_num
  unfold hessForm at h1
  linarith

lemma flat_square_edge_cos (hf : IsFlat G θ) (hs : IsSquare θ)
    {u v : V} (huv : G.Adj u v) :
    Real.cos (θ u - θ v) = 1 ∨ Real.cos (θ u - θ v) = 0 := by
  have hsq := P2.square_of_D4_zero hs
  have hno := no_opposite_of_hess_nonneg G hf.2 hsq (G.adj_symm huv)
  rcases P2.cs_cases (hsq u v) with h | h | h | h
  · exact Or.inl h.1
  · exact (hno h.1).elim
  · exact Or.inr h.1
  · exact Or.inr h.1

/-- The flat square Hessian is precisely the internal-group graph Laplacian. -/
lemma flat_square_hess_internal (hf : IsFlat G θ) (hs : IsSquare θ) (η : V → ℝ) :
    hessForm G θ η = (1/2 : ℝ) * ∑ u, ∑ v,
      if G.Adj u v ∧ Real.cos (θ u - θ v) = 1 then (η u-η v)^2 else 0 := by
  unfold hessForm
  congr 1
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  by_cases ha : G.Adj u v
  · rcases flat_square_edge_cos G hf hs ha with hc | hc <;> simp [ha, hc]
  · simp [ha]

/-- Rigidity along all internal edges is exactly the nullspace condition. -/
lemma flat_square_hess_zero_iff (hf : IsFlat G θ) (hs : IsSquare θ) (η : V → ℝ) :
    hessForm G θ η = 0 ↔
      ∀ u v, G.Adj u v → Real.cos (θ u - θ v) = 1 → η u = η v := by
  rw [flat_square_hess_internal G hf hs]
  have hnon (u v : V) : 0 ≤
      if G.Adj u v ∧ Real.cos (θ u-θ v) = 1 then (η u-η v)^2 else 0 := by
    split_ifs <;> positivity
  constructor
  · intro h u v ha hc
    have hz : (∑ u, ∑ v, if G.Adj u v ∧ Real.cos (θ u-θ v) = 1
        then (η u-η v)^2 else 0) = 0 := by linarith
    have hu := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg
      (fun v _ => hnon u v))).mp hz u (mem_univ u)
    have hv := (sum_eq_zero_iff_of_nonneg (fun v _ => hnon u v)).mp hu v (mem_univ v)
    simp only [ha, hc, and_self, if_true] at hv
    nlinarith [sq_nonneg (η u-η v)]
  · intro h
    have hz : (∑ u, ∑ v, if G.Adj u v ∧ Real.cos (θ u-θ v) = 1
        then (η u-η v)^2 else 0) = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      split_ifs with ha
      · rw [h u v ha.1 ha.2, sub_self, zero_pow (by decide)]
      · rfl
    rw [hz, mul_zero]

/-- Arithmetic in the internal-connectivity estimate of Appendix B, step 3.
Group-size and degree inequalities remain inputs to this local arithmetic lemma. -/
lemma internal_degree_excess {μ X Y d : ℝ}
    (hX : μ-1/2 ≤ X) (hY : μ-1/2 ≤ Y) (hd : X+Y-(1-μ) ≤ d) :
    (5/2 : ℝ)*(μ-7/10) ≤ d-X/2 := by linarith

lemma threshold_717_above_split : (11/16 : ℝ) < 717/1000 := by norm_num
lemma threshold_717_above_connected : (7/10 : ℝ) < 717/1000 := by norm_num
end Kuramoto.P3
