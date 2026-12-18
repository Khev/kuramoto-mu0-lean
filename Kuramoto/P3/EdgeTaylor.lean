import Kuramoto.P3.Energy

/-! PROVED. Uniform backwards Taylor and mixed-force remainders for a
Kuramoto edge, based at the ACTUAL displaced endpoint. -/
open Set
namespace Kuramoto.P3

lemma edge_cos_variation (p l b t : ℝ) (ht : t ∈ Icc 0 1) :
    |Real.cos (p+l+t*b)-Real.cos p| ≤ |l|+|b| := by
  calc _ ≤ |(p+l+t*b)-p| := Real.abs_cos_sub_cos_le _ _
       _ = |l+t*b| := by congr 1; ring
       _ ≤ |l|+|t*b| := abs_add_le _ _
       _ ≤ |l|+|b| := by
         rw [abs_mul, abs_of_nonneg ht.1]
         nlinarith [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg b)]

lemma edge_sin_mixed (p l b : ℝ) :
    |Real.sin (p+l+b)-Real.sin (p+l)-Real.cos p*b| ≤ (|l|+|b|)*|b| := by
  let f := fun t : ℝ => Real.sin (p+l+t*b)-t*(Real.cos p*b)
  have h (t : ℝ) : HasDerivAt f ((Real.cos (p+l+t*b)-Real.cos p)*b) t := by
    dsimp [f]
    convert ((((hasDerivAt_id t).mul_const b).const_add (p+l)).sin.sub
      ((hasDerivAt_id t).mul_const (Real.cos p*b))) using 1 <;> first | rfl | (dsimp; ring)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (h t).hasDerivWithinAt)
    (C := (|l|+|b|)*|b|) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (edge_cos_variation p l b t ⟨ht.1,ht.2.le⟩) (abs_nonneg b))
  simpa [f, Real.norm_eq_abs, sub_sub_eq_add_sub, sub_add_eq_add_sub, add_comm, add_left_comm,
    add_assoc, sub_eq_add_neg] using hb

lemma edge_energy_backward (p l b : ℝ) :
    (1-Real.cos (p+l+b))-(1-Real.cos (p+l)) ≤
    Real.sin (p+l+b)*b-(Real.cos p-|l|-|b|)*b^2/2 := by
  let c := Real.cos p-|l|-|b|
  let f := fun t : ℝ => (1-Real.cos (p+l+t*b))-t*(Real.sin (p+l+t*b)*b)+c*b^2*t^2/2
  have h (t : ℝ) : HasDerivAt f (t*(c-Real.cos (p+l+t*b))*b^2) t := by
    have ha := ((hasDerivAt_id t).mul_const b).const_add (p+l)
    have h0 := ((ha.cos.const_sub 1).sub ((hasDerivAt_id t).mul (ha.sin.mul_const b))).add
      (((hasDerivAt_pow 2 t).const_mul (c*b^2)).div_const 2)
    convert h0 using 1 <;> first | rfl | (dsimp [f]; ring)
  have hm : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hm := interior_subset ht
    rw [(h t).deriv]
    have hlow := (abs_le.mp (edge_cos_variation p l b t hm)).1
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg b)
    exact mul_nonpos_of_nonneg_of_nonpos hm.1 (by dsimp [c]; linarith)
  have hh := hm (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp) zero_le_one
  simp [f,c] at hh
  linarith

#print axioms edge_energy_backward
end Kuramoto.P3
