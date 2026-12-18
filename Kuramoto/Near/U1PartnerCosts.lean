import Kuramoto.Near.U1Partner
namespace Kuramoto.Near.Ultra.Star
noncomputable section
set_option maxHeartbeats 1000000

lemma error_budget {τ βc τc l2 uz z2 y : ℝ}
    (hβ : βc ≤ 8*y^2) (hτc : |τc+y| ≤ 2*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|) :
    βc+|τc+y|+z2+(1+|τ|+l2)*y^2+2*|uz| *|y| ≤ 56*y^2 := by
  have h1 : (1+|τ|+l2)*y^2 ≤ 19*y^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith only [hτ,hL]
  have h2 : 2*|uz| *|y| ≤ 18*y^2 := by
    have h := mul_le_mul_of_nonneg_right hU (abs_nonneg y)
    nlinarith only [h,sq_abs y]
  linarith only [hβ,hτc,hZ,h1,h2]

lemma linear_global {τ l2 uz D y : ℝ} (hτ : |τ| ≤ 9) (hL0 : 0 ≤ l2) (hL : l2 ≤ 9)
    (hU : |uz| ≤ 9*|y|) : linearPartner τ l2 uz D y ≤ 37*|y| := by
  have hl : |1-l2| ≤ 10 := abs_le.mpr (by constructor <;> linarith only [hL0,hL])
  have hg : |(1-l2)*Real.sin D+τ*Real.cos D| ≤ 19 := by
    calc
      _ ≤ |(1-l2)*Real.sin D|+|τ*Real.cos D| := abs_add_le _ _
      _ = |1-l2| *|Real.sin D|+|τ| *|Real.cos D| := by rw [abs_mul,abs_mul]
      _ ≤ 10*1+9*1 := add_le_add
        (mul_le_mul hl (Real.abs_sin_le_one D) (abs_nonneg _) (by norm_num))
        (mul_le_mul hτ (Real.abs_cos_le_one D) (abs_nonneg _) (by norm_num))
      _ = _ := by norm_num
  have h1 : ((1-l2)*Real.sin D+τ*Real.cos D)*y ≤ 19*|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg y)
  have h2 : -2*uz*Real.cos D ≤ 18*|y| := by
    calc
      _ ≤ |-2*uz*Real.cos D| := le_abs_self _
      _ = 2*(|uz| *|Real.cos D|) := by rw [abs_mul,abs_mul];norm_num;ring
      _ ≤ 2*(9*|y| *1) := by
        gcongr
        exact Real.abs_cos_le_one D
      _ = _ := by ring
  unfold linearPartner
  linarith only [h1,h2]

/-- The large-angle 600/6000 partner budget follows from coarse uniform field bounds. -/
theorem large_partner_cost {β τ βc τc l2 uz z2 D y t : ℝ}
    (ht : 1/10 < |t|) (hy : |y| ≤ 1) (hL0 : 0 ≤ l2) (hZ0 : 0 ≤ z2)
    (hβ : βc ≤ 8*y^2) (hτc : |τc+y| ≤ 2*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|) :
    partnerKernel β τ βc τc l2 uz z2 D y ≤
      referenceKernel β τ l2 D+600*|t| *|y|+6000*y^2 := by
  have he := partner_error (β:=β) (τ:=τ) (βc:=βc) (τc:=τc) (uz:=uz) (D:=D) hL0 hZ0 hy
  have hb := error_budget hβ hτc hZ hτ hL hU
  have hl := linear_global (D:=D) hτ hL0 hL hU
  have hp := mul_le_mul_of_nonneg_right ht.le (abs_nonneg y)
  nlinarith only [he,hb,hl,hp,sq_nonneg y,mul_nonneg (abs_nonneg t) (abs_nonneg y)]

/-- Local first-order bounds suffice for the smaller 200/6000 partner budget. -/
theorem small_partner_cost {β τ βc τc l2 uz z2 D y t : ℝ}
    (hy : |y| ≤ 1) (hL0 : 0 ≤ l2) (hZ0 : 0 ≤ z2)
    (hβ : βc ≤ 8*y^2) (hτc : |τc+y| ≤ 2*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|)
    (hg : |(1-l2)*Real.sin D+τ*Real.cos D| ≤ 20*|t|)
    (hu : |uz*Real.cos D| ≤ 20*(|t| *|y|)) :
    partnerKernel β τ βc τc l2 uz z2 D y ≤
      referenceKernel β τ l2 D+200*|t| *|y|+6000*y^2 := by
  have he := partner_error (β:=β) (τ:=τ) (βc:=βc) (τc:=τc) (uz:=uz) (D:=D) hL0 hZ0 hy
  have hb := error_budget hβ hτc hZ hτ hL hU
  have h1 : ((1-l2)*Real.sin D+τ*Real.cos D)*y ≤ 20*|t| *|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg y)
  have h2 : -2*uz*Real.cos D ≤ 40*(|t| *|y|) := by
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (by norm_num : (0:ℝ) ≤ 2)
    have h' := neg_le_abs (uz*Real.cos D)
    nlinarith only [hu,h']
  unfold linearPartner at he
  nlinarith only [he,hb,h1,h2,mul_nonneg (abs_nonneg t) (abs_nonneg y),sq_nonneg y]
end
end Kuramoto.Near.Ultra.Star
