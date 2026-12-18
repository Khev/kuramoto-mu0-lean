import Mathlib

/-! PROVED: elementary trigonometric bounds used in Appendix D.
The Taylor inequalities are obtained by monotonicity of primitives, so no
infinite-series convergence or alternating-series side conditions are needed. -/
namespace Kuramoto.P2.NearMain

private lemma primitive_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ x, 0 ≤ x → 0 ≤ deriv f x) (h0 : f 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
      hf.differentiableOn (fun y hy => hd y (by
        have hp : 0 < y := by simpa only [interior_Ici, Set.mem_Ioi] using hy
        exact hp.le))
  simpa [h0] using hm (by simp) hx hx

lemma cos_lower_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x :=
  Real.one_sub_sq_div_two_le_cos

lemma sin_lower_three {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x :=
  Real.sin_ge_sub_cube hx

lemma cos_upper_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := primitive_nonneg (f := fun y => 1 - y^2/2 + y^4/24 - Real.cos y)
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hs := sin_lower_three hy
    simp (disch := fun_prop)
    nlinarith only [hs]

lemma sin_upper_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := primitive_nonneg (f := fun y => y - y^3/6 + y^5/120 - Real.sin y)
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hc := cos_upper_four hy
    simp (disch := fun_prop)
    nlinarith only [hc]

lemma cos_lower_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := primitive_nonneg
    (f := fun y => Real.cos y - (1-y^2/2+y^4/24-y^6/720))
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hs := sin_upper_five hy
    simp (disch := fun_prop)
    nlinarith only [hs]

lemma sin_lower_seven {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := primitive_nonneg
    (f := fun y => Real.sin y - (y-y^3/6+y^5/120-y^7/5040))
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hc := cos_lower_six hy
    simp (disch := fun_prop)
    nlinarith only [hc]

lemma abs_sin_sub_linear (x : ℝ) : |x - Real.sin x| ≤ |x| ^ 3 / 6 :=
  Real.abs_sub_sin_le x

lemma cos_defect (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  constructor
  · linarith only [Real.cos_le_one x]
  · linarith only [cos_lower_two x]

lemma sin_virial_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - x * Real.cos x + x ^ 3 / 3 := by
  apply primitive_nonneg (f := fun y => Real.sin y - y * Real.cos y + y^3/3)
    (by fun_prop) _ (by simp) hx
  intro y hy
  have hs : -y ≤ Real.sin y := by
    have h := (abs_le.mp (Real.abs_sin_le_abs (x := y))).1
    simpa [abs_of_nonneg hy] using h
  have hm := mul_nonneg hy (by linarith : 0 ≤ Real.sin y + y)
  simp (disch := fun_prop)
  nlinarith only [hm]

lemma sin_virial_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
  have h := primitive_nonneg (f := fun y => y^3/3 - (Real.sin y-y*Real.cos y))
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hm := mul_nonneg hy (sub_nonneg.mpr (Real.sin_le hy))
    simp (disch := fun_prop)
    nlinarith only [hm]

lemma abs_sin_virial (x : ℝ) :
    |Real.sin x - x * Real.cos x| ≤ |x| ^ 3 / 3 := by
  wlog hx : 0 ≤ x
  · have hn := this (-x) (by linarith)
    have he : Real.sin (-x) - (-x)*Real.cos (-x) =
        -(Real.sin x-x*Real.cos x) := by simp; ring
    rw [he, abs_neg, abs_neg] at hn
    exact hn
  rw [abs_of_nonneg hx, abs_le]
  constructor
  · linarith only [sin_virial_nonneg hx]
  · exact sin_virial_upper hx

lemma sin_virial_lower_five {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 3 - x ^ 5 / 30 ≤ Real.sin x - x * Real.cos x := by
  have h := primitive_nonneg
    (f := fun y => Real.sin y-y*Real.cos y-y^3/3+y^5/30)
    (by fun_prop) (fun y hy => ?_) (by simp) hx
  · linarith only [h]
  · have hm := mul_nonneg hy (sub_nonneg.mpr (sin_lower_three hy))
    simp (disch := fun_prop)
    nlinarith only [hm]

lemma abs_sin_virial_remainder (x : ℝ) :
    |Real.sin x - x * Real.cos x - x ^ 3 / 3| ≤ |x| ^ 5 / 30 := by
  wlog hx : 0 ≤ x
  · have hn := this (-x) (by linarith)
    have he : Real.sin (-x) - (-x)*Real.cos (-x) - (-x)^3/3 =
        -(Real.sin x-x*Real.cos x-x^3/3) := by simp; ring
    rw [he, abs_neg, abs_neg] at hn
    exact hn
  rw [abs_of_nonneg hx, abs_le]
  constructor
  · linarith only [sin_virial_lower_five hx]
  · have hp : 0 ≤ x^5 := by positivity
    linarith only [sin_virial_upper hx, hp]

lemma mul_sin_bounds {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ x * Real.sin x ∧ x * Real.sin x ≤ x ^ 2 ∧
      x ^ 2 - x ^ 4 / 6 ≤ x * Real.sin x := by
  wlog h0 : 0 ≤ x
  · have hn := this (x := -x) (by simpa using hx) (by linarith)
    simpa only [Real.sin_neg, neg_mul_neg, neg_sq, show (-x)^4 = x^4 by ring] using hn
  have hu : x ≤ 1 := (le_abs_self x).trans hx
  have hs := sin_lower_three h0
  have hl := mul_le_mul_of_nonneg_left hs h0
  have hp := mul_le_mul_of_nonneg_left (Real.sin_le h0) h0
  have h2 : x^2 ≤ 1 := by nlinarith
  have h4 : x^4 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2)]
  constructor
  · nlinarith only [hl, h4, sq_nonneg x]
  constructor <;> nlinarith only [hl, hp]

lemma tan_bounds {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T)
    (hT : T < Real.pi / 2) (hc : 0 < 1 - T^2/2) :
    x ≤ Real.tan x ∧ Real.tan x ≤ x / (1-T^2/2) := by
  have hc0 := Real.cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith [Real.pi_pos], hxT.trans_lt hT⟩)
  constructor
  · exact Real.le_tan hx (hxT.trans_lt hT)
  · rw [Real.tan_eq_sin_div_cos]
    have hsq : x^2 ≤ T^2 := by nlinarith
    have hcl : 1-T^2/2 ≤ Real.cos x := by linarith only [cos_lower_two x, hsq]
    exact div_le_div₀ hx (Real.sin_le hx) hc hcl

end Kuramoto.P2.NearMain
