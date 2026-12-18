import Kuramoto.Near.U1ReferenceStars
namespace Kuramoto.Near.Ultra.Star
noncomputable section
set_option maxHeartbeats 1000000

lemma cosine_defect (y : ℝ) : |Real.cos y-1| ≤ y^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one y))]
  linarith only [(Kuramoto.P2.NearMain.cos_defect y).2]

lemma sine_defect {y : ℝ} (hy : |y| ≤ 1) : |Real.sin y-y| ≤ y^2/6 := by
  have hp := mul_le_mul_of_nonneg_left hy (sq_nonneg |y|)
  have h3 : |y|^3 ≤ y^2 := by nlinarith only [hp,sq_abs y]
  have h := Real.abs_sub_sin_le y
  rw [abs_sub_comm] at h
  linarith only [h,h3]

lemma sine_linear_error {D y : ℝ} (hy : |y| ≤ 1) :
    |Real.sin (D+y)-Real.sin D-y*Real.cos D| ≤ y^2 := by
  calc
    _ = |Real.sin D*(Real.cos y-1)+Real.cos D*(Real.sin y-y)| := by
      rw [Real.sin_add]; congr 1; ring
    _ ≤ |Real.sin D*(Real.cos y-1)|+|Real.cos D*(Real.sin y-y)| := abs_add_le _ _
    _ ≤ 1*(y^2/2)+1*(y^2/6) := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (Real.abs_sin_le_one D) (cosine_defect y) (abs_nonneg _) (by norm_num))
        (mul_le_mul (Real.abs_cos_le_one D) (sine_defect hy) (abs_nonneg _) (by norm_num))
    _ ≤ y^2 := by nlinarith only [sq_nonneg y]

lemma cosine_linear_error {D y : ℝ} (hy : |y| ≤ 1) :
    |Real.cos (D+y)-Real.cos D+y*Real.sin D| ≤ y^2 := by
  calc
    _ = |Real.cos D*(Real.cos y-1)-Real.sin D*(Real.sin y-y)| := by
      rw [Real.cos_add]; congr 1; ring
    _ ≤ |Real.cos D*(Real.cos y-1)|+|Real.sin D*(Real.sin y-y)| := abs_sub _ _
    _ ≤ 1*(y^2/2)+1*(y^2/6) := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (Real.abs_cos_le_one D) (cosine_defect y) (abs_nonneg _) (by norm_num))
        (mul_le_mul (Real.abs_sin_le_one D) (sine_defect hy) (abs_nonneg _) (by norm_num))
    _ ≤ y^2 := by nlinarith only [sq_nonneg y]

def partnerKernel (β τ βc τc l2 uz z2 D y : ℝ) :=
  β+βc+(τ-τc)*Real.sin (D+y)+(l2-2*uz+z2)*Real.cos (D+y)
def referenceKernel (β τ l2 D : ℝ) := β+τ*Real.sin D+l2*Real.cos D
def linearPartner (τ l2 uz D y : ℝ) :=
  ((1-l2)*Real.sin D+τ*Real.cos D)*y-2*uz*Real.cos D

/-- A first-order expansion with all partner errors retained; no partner equilibrium is assumed. -/
theorem partner_error {β τ βc τc l2 uz z2 D y : ℝ}
    (hl : 0 ≤ l2) (hz : 0 ≤ z2) (hy : |y| ≤ 1) :
    partnerKernel β τ βc τc l2 uz z2 D y ≤
      referenceKernel β τ l2 D+linearPartner τ l2 uz D y+
      βc+|τc+y|+z2+(1+|τ|+l2)*y^2+2*|uz| *|y| := by
  let es := Real.sin (D+y)-Real.sin D-y*Real.cos D
  let ec := Real.cos (D+y)-Real.cos D+y*Real.sin D
  let ds := Real.sin (D+y)-Real.sin D
  let dc := Real.cos (D+y)-Real.cos D
  have hes : |es| ≤ y^2 := sine_linear_error hy
  have hec : |ec| ≤ y^2 := cosine_linear_error hy
  have hds : |ds| ≤ |y| := by simpa [ds] using Real.abs_sin_sub_sin_le (D+y) D
  have hdc : |dc| ≤ |y| := by simpa [dc] using Real.abs_cos_sub_cos_le (D+y) D
  have ht : -(τc+y)*Real.sin (D+y) ≤ |τc+y| := by
    calc
      _ ≤ |-(τc+y)*Real.sin (D+y)| := le_abs_self _
      _ = |τc+y| *|Real.sin (D+y)| := by rw [abs_mul,abs_neg]
      _ ≤ |τc+y| *1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = _ := mul_one _
  have hys : y*ds ≤ y^2 := by
    calc
      _ ≤ |y*ds| := le_abs_self _
      _ = |y| *|ds| := abs_mul _ _
      _ ≤ |y| *|y| := mul_le_mul_of_nonneg_left hds (abs_nonneg _)
      _ = _ := by rw [← pow_two, sq_abs]
  have hτ : τ*es ≤ |τ| *y^2 := by
    calc
      _ ≤ |τ*es| := le_abs_self _
      _ = |τ| *|es| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hes (abs_nonneg _)
  have hL : l2*ec ≤ l2*y^2 :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hec) hl
  have hU : -2*uz*dc ≤ 2*|uz| *|y| := by
    calc
      _ ≤ |-2*uz*dc| := le_abs_self _
      _ = 2*|uz| *|dc| := by rw [abs_mul,abs_mul];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hdc (by positivity)
  have hZ : z2*Real.cos (D+y) ≤ z2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) hz
  have hid : partnerKernel β τ βc τc l2 uz z2 D y =
      referenceKernel β τ l2 D+linearPartner τ l2 uz D y+βc+
      (-(τc+y)*Real.sin (D+y))+y*ds+τ*es+l2*ec-2*uz*dc+z2*Real.cos (D+y) := by
    dsimp [partnerKernel,referenceKernel,linearPartner,ds,dc,es,ec]
    ring
  rw [hid]
  linarith only [ht,hys,hτ,hL,hU,hZ]
end
end Kuramoto.Near.Ultra.Star
