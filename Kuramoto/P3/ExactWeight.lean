import Kuramoto.P3.Weight

/-! # Exact rigid energy and its trace inequality
This implements F305's replacement of the cubic approximation by the exact
sine product in the unsplit case. Stiff-coordinate and slice corrections remain
separate obligations.
-/
open Matrix
namespace Kuramoto.P3

lemma quadratic_le_three_diag (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (g : Fin 3 → ℝ) :
    g ⬝ᵥ (S *ᵥ g) ≤ 3 * ∑ i, S i i * (g i)^2 := by
  have h01 := hS.dotProduct_mulVec_nonneg ![g 0, -g 1, 0]
  have h02 := hS.dotProduct_mulVec_nonneg ![g 0, 0, -g 2]
  have h12 := hS.dotProduct_mulVec_nonneg ![0, g 1, -g 2]
  simp [dotProduct, mulVec, Fin.sum_univ_succ] at h01 h02 h12 ⊢
  nlinarith only [h01, h02, h12]

/-- Exact neutral-coordinate energy divided by the positive factor 4m. -/
noncomputable def sineProduct (x : Fin 3 → ℝ) : ℝ :=
  Real.sin (x 0)*Real.sin (x 1)*Real.sin (x 2)

noncomputable def sineGradient (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (x 0)*Real.sin (x 1)*Real.sin (x 2),
    Real.sin (x 0)*Real.cos (x 1)*Real.sin (x 2),
    Real.sin (x 0)*Real.sin (x 1)*Real.cos (x 2)]

noncomputable def sineHessian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-sineProduct x, Real.cos (x 0)*Real.cos (x 1)*Real.sin (x 2),
      Real.cos (x 0)*Real.sin (x 1)*Real.cos (x 2)],
    ![Real.cos (x 0)*Real.cos (x 1)*Real.sin (x 2), -sineProduct x,
      Real.sin (x 0)*Real.cos (x 1)*Real.cos (x 2)],
    ![Real.cos (x 0)*Real.sin (x 1)*Real.cos (x 2),
      Real.sin (x 0)*Real.cos (x 1)*Real.cos (x 2), -sineProduct x]]

lemma sine_trace_identity (S : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    sineProduct x * (S * sineHessian x).trace + (sineProduct x)^2 * S.trace =
      sineGradient x ⬝ᵥ (S *ᵥ sineGradient x) - ∑ i, S i i*(sineGradient x i)^2 := by
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [sineProduct, sineGradient, sineHessian, Matrix.of_apply,
    dotProduct, mulVec, Fin.sum_univ_succ]
  ring

lemma sine_trace_inequality (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) :
    3 * sineProduct x * (S * sineHessian x).trace ≤
      2 * (sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)) := by
  have hq := quadratic_le_three_diag S hS (sineGradient x)
  have he := sine_trace_identity S x
  have hn := mul_nonneg (sq_nonneg (sineProduct x)) hS.trace_nonneg
  nlinarith only [hq, he, hn]

lemma sine_weight_spare (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) :
    (sineGradient x ⬝ᵥ (S *ᵥ sineGradient x))/12 ≤
      (3/4 : ℝ)*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)) -
        sineProduct x * (S * sineHessian x).trace := by
  have h := sine_trace_inequality S hS x
  linarith

/-- The four rigid gaps satisfy the exact identity in Paper 3, Eq. product. -/
lemma rigid_sine_identity (a b c : ℝ) :
    Real.sin (a-b+c) + Real.sin (a+b-c) + Real.sin (-a+b+c) + Real.sin (-a-b-c) =
      4 * Real.sin a * Real.sin b * Real.sin c := by
  simp only [Real.sin_add, Real.sin_sub, Real.sin_neg,
    Real.cos_add, Real.cos_sub, Real.cos_neg]
  ring
end Kuramoto.P3
