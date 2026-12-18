import Kuramoto.P3.Square

/-! # The leading weighted-volume inequality
PROVED: the product-cubic trace inequality for every positive semidefinite
mobility matrix and the exact 3/4-weight spare. The nonlinear F305 correction,
slice Jacobian inequality, and integrability at critical axes are not asserted.
-/
open Matrix
namespace Kuramoto.P3

noncomputable def productCubic (x : Fin 3 → ℝ) : ℝ := x 0*x 1*x 2
noncomputable def productGradient (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1*x 2, x 0*x 2, x 0*x 1]
noncomputable def productHessian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, x 2, x 1], ![x 2, 0, x 0], ![x 1, x 0, 0]]

/-- No division by P or coordinates: the inequality holds also on the axes. -/
lemma product_trace_inequality (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) :
    3 * productCubic x * (S * productHessian x).trace ≤
      2 * (productGradient x ⬝ᵥ (S *ᵥ productGradient x)) := by
  have h01 := hS.dotProduct_mulVec_nonneg ![x 1*x 2, -(x 0*x 2), 0]
  have h02 := hS.dotProduct_mulVec_nonneg ![x 1*x 2, 0, -(x 0*x 1)]
  have h12 := hS.dotProduct_mulVec_nonneg ![0, x 0*x 2, -(x 0*x 1)]
  simp [dotProduct, mulVec, Fin.sum_univ_succ] at h01 h02 h12
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [productCubic, productGradient, productHessian, Matrix.of_apply,
    dotProduct, mulVec, Fin.sum_univ_succ]
  nlinarith only [h01, h02, h12]

lemma product_weight_spare (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) :
    (productGradient x ⬝ᵥ (S *ᵥ productGradient x))/12 ≤
      (3/4 : ℝ)*(productGradient x ⬝ᵥ (S *ᵥ productGradient x)) -
        productCubic x * (S * productHessian x).trace := by
  have h := product_trace_inequality S hS x
  linarith

/-- Division by P is valid only on the positive-energy branch. -/
lemma product_trace_div (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) (hP : 0 < productCubic x) :
    (S * productHessian x).trace ≤
      (2/3 : ℝ)*(productGradient x ⬝ᵥ (S *ᵥ productGradient x))/productCubic x := by
  apply (le_div_iff₀ hP).mpr
  have h := product_trace_inequality S hS x
  nlinarith only [h]

/-- F305's two split-group constants. Their derivation from graph masses is separate. -/
noncomputable def splitWeightConstant (μ : ℝ) : ℝ :=
  max (((7/2 : ℝ) - (9/2)*μ)/(3*μ-3/2))
      (((7/5 : ℝ) - 2*μ)/(2*μ-4/5))

lemma splitWeightConstant_lt_three_quarters {μ : ℝ} (hμ : 11/16 < μ) :
    splitWeightConstant μ < 3/4 := by
  have h1 : 0 < 3*μ-3/2 := by linarith
  have h2 : 0 < 2*μ-4/5 := by linarith
  unfold splitWeightConstant
  rw [max_lt_iff]
  constructor
  · apply (div_lt_iff₀ h1).mpr
    linarith
  · apply (div_lt_iff₀ h2).mpr
    linarith

lemma splitWeightConstant_at_717 : splitWeightConstant (717/1000) < 3/4 :=
  splitWeightConstant_lt_three_quarters threshold_717_above_split
end Kuramoto.P3
