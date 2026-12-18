import Kuramoto.P3.Flow

/-! # Quantitative dependence on initial data
This proves bi-Lipschitz time maps. It does NOT claim differentiability of time
maps in the initial point, which needs a variational-equation argument.
-/
open Set Metric
open scoped NNReal Topology
namespace Kuramoto.P3
section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : E → E} {K L : ℝ≥0}

lemma boundedFlow_dist_nonneg (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (boundedFlow hf hb x t) (boundedFlow hf hb y t) ≤
      dist x y * Real.exp ((K : ℝ) * t) := by
  have hx := boundedFlow_hasDerivAt hf hb x
  have hy := boundedFlow_hasDerivAt hf hb y
  have h := dist_le_of_trajectories_ODE (v := fun _ => f)
    (a := 0) (b := t) (δ := dist x y) (fun _ => hf)
    (fun s _ => (hx s).continuousAt.continuousWithinAt)
    (fun s _ => (hx s).hasDerivWithinAt)
    (fun s _ => (hy s).continuousAt.continuousWithinAt)
    (fun s _ => (hy s).hasDerivWithinAt)
    (by rw [boundedFlow_zero, boundedFlow_zero]) t ⟨ht, le_rfl⟩
  simpa using h

lemma boundedFlow_dist (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x y : E) (t : ℝ) :
    dist (boundedFlow hf hb x t) (boundedFlow hf hb y t) ≤
      dist x y * Real.exp ((K : ℝ) * |t|) := by
  by_cases ht : 0 ≤ t
  · simpa [abs_of_nonneg ht] using boundedFlow_dist_nonneg hf hb x y ht
  · have ht' : 0 ≤ -t := by linarith
    have hn : LipschitzWith K (fun x => -f x) := by
      exact hf.neg
    have hnB : ∀ x, ‖-f x‖ ≤ L := by simpa using hb
    have hr (z : E) : (fun s => boundedFlow hf hb z (-s)) = boundedFlow hn hnB z := by
      apply boundedFlow_unique hn hnB (by rw [neg_zero, boundedFlow_zero])
      intro s
      simpa [Function.comp_def] using (boundedFlow_hasDerivAt hf hb z (-s)).scomp s (hasDerivAt_neg s)
    have h := boundedFlow_dist_nonneg hn hnB x y ht'
    rw [← hr x, ← hr y] at h
    simpa [abs_of_neg (lt_of_not_ge ht)] using h
end Generic

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma flow_dist_le (θ ψ : V → ℝ) (t : ℝ) :
    dist (flow G θ t) (flow G ψ t) ≤
      dist θ ψ * Real.exp (2 * Fintype.card V * |t|) := by
  simpa [flow, NNReal.coe_mul] using boundedFlow_dist (field_lipschitz G)
    (L := Fintype.card V) (field_norm_le G) θ ψ t

lemma flow_time_lipschitz (t : ℝ) :
    LipschitzWith ⟨Real.exp (2 * Fintype.card V * |t|), (Real.exp_pos _).le⟩
      (fun θ => flow G θ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ ψ
  change dist (flow G θ t) (flow G ψ t) ≤
    Real.exp (2 * Fintype.card V * |t|) * dist θ ψ
  simpa only [mul_comm] using flow_dist_le G θ ψ t

lemma flow_time_continuous (t : ℝ) : Continuous (fun θ => flow G θ t) :=
  (flow_time_lipschitz G t).continuous

/-- Rademacher supplies a.e. initial-data differentiability for each fixed time.
This is weaker than the everywhere-C1 flow required in the proposed proof. -/
lemma flow_time_ae_differentiable (t : ℝ) :
    ∀ᵐ θ ∂MeasureTheory.volume, DifferentiableAt ℝ (fun ψ => flow G ψ t) θ :=
  (flow_time_lipschitz G t).ae_differentiableAt

lemma flow_rational_times_ae_differentiable :
    ∀ᵐ θ ∂MeasureTheory.volume, ∀ t : ℚ,
      DifferentiableAt ℝ (fun ψ => flow G ψ (t : ℝ)) θ := by
  apply MeasureTheory.ae_all_iff.mpr
  intro t
  exact flow_time_ae_differentiable G (t : ℝ)

/-- Every time map is a homeomorphism with inverse time -t. -/
noncomputable def flowHomeomorph (t : ℝ) : (V → ℝ) ≃ₜ (V → ℝ) where
  toFun θ := flow G θ t
  invFun θ := flow G θ (-t)
  left_inv θ := by
    change flow G (flow G θ t) (-t) = θ
    rw [← flow_add, neg_add_cancel, flow_zero]
  right_inv θ := by
    change flow G (flow G θ (-t)) t = θ
    rw [← flow_add, add_neg_cancel, flow_zero]
  continuous_toFun := flow_time_continuous G t
  continuous_invFun := flow_time_continuous G (-t)
end Kuramoto.P3
