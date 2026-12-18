import Kuramoto.Near.U1InnerSame
import Kuramoto.Near.U1Partner
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 1000000

lemma chart_identity {u : ℝ} (hu : |u| ≤ Real.pi/4) :
    (1+Real.cos u)*chart u=2*Real.sin u := by
  rw [chart_cos hu,chart_sin]
  have hd := chartD_pos (chart u)
  field_simp
  unfold chartD chartC
  ring

lemma chart_ratio {u : ℝ} (hu0 : |u| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) :
    |chart u| ≤ (1001/1000)*|u| := by
  have he := congrArg abs (chart_identity hu0)
  have hc : 1999/1000 ≤ 1+Real.cos u := by
    have hs : u^2 ≤ (60/500000:ℝ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
    linarith only [(Kuramoto.P2.NearMain.cos_defect u).2,hs]
  have hp : 0 < 1+Real.cos u := by linarith only [hc]
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hl := mul_le_mul_of_nonneg_right hc (abs_nonneg (chart u))
  have hs : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  nlinarith only [he,hl,hs,abs_nonneg u]

lemma chart_error {u : ℝ} (hu0 : |u| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) :
    |chart u-u| ≤ |u|^3 := by
  have hc : 1 ≤ 1+Real.cos u := by linarith only [chart_cos_lower hu0]
  have hp : 0 < 1+Real.cos u := by linarith only [hc]
  have he : (1+Real.cos u)*(chart u-u)=2*(Real.sin u-u)+u*(1-Real.cos u) := by
    linear_combination chart_identity hu0
  have hs : |Real.sin u-u| ≤ |u|^3/6 := by simpa only [abs_sub_comm] using Real.abs_sub_sin_le u
  have hd : |1-Real.cos u| ≤ u^2/2 := by
    rw [abs_sub_comm]
    exact Star.cosine_defect u
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos hp] at ha
  have ht : (1+Real.cos u)*|chart u-u| ≤ 2*(|u|^3/6)+|u| *(u^2/2) := by
    rw [ha]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left hd (abs_nonneg u))
  have hl := mul_le_mul_of_nonneg_right hc (abs_nonneg (chart u-u))
  have hsquare := sq_abs u
  nlinarith only [ht,hl,hsquare,abs_nonneg u]

/-- The concrete cfg fields satisfy the inner-partner bounds used by the star argument. -/
theorem inner_partner_bounds {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hU : 0 < a+V) (hZ : 0 < b-V) (hu0 : |u| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) :
    0 ≤ beta V r t i (chart u) ∧ beta V r t i (chart u) ≤ 8*u^2 ∧
    |torque V r t i (chart u)+u| ≤ 2*u^2 ∧
    (∑ k, (member V i (chart u) k-reference (a+V) (b-V) i k)^2) ≤ 9*u^2 := by
  have hy := small_coord hu0 hu
  have hc := chart_ratio hu0 hu
  have he := chart_error hu0 hu
  have hc2 : (chart u)^2 ≤ (1001/1000)^2*u^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
    simpa only [mul_pow,sq_abs] using h
  obtain ⟨hb,hb',_,_,hs⟩ := pointwise hh i hy
  obtain ⟨_,hk,h3,_,_,_⟩ := parameter_bounds hh i
  have htorque : |torque V r t i (chart u)+u| ≤
      |chart u-u|+|kap V r t i| *|chart u|^2+|k3 V r t i| *|chart u|^3 := by
    unfold torque
    calc
      _ = |-(chart u-u)-kap V r t i*(chart u)^2-k3 V r t i*(chart u)^3| := by congr 1;ring
      _ ≤ |-(chart u-u)-kap V r t i*(chart u)^2|+|k3 V r t i*(chart u)^3| := abs_sub _ _
      _ ≤ |chart u-u|+|kap V r t i*(chart u)^2|+|k3 V r t i*(chart u)^3| := by
        gcongr
        simpa only [abs_neg] using abs_sub (-(chart u-u)) (kap V r t i*(chart u)^2)
      _ = _ := by rw [abs_mul,abs_mul,abs_pow,abs_pow]
  rw [sq_abs] at htorque
  have h3' : |chart u|^3 ≤ (61/500000)*(chart u)^2 := by
    have h := mul_le_mul_of_nonneg_right hy (sq_nonneg (chart u))
    rw [pow_succ,sq_abs]
    nlinarith only [h]
  have hu3 : |u|^3 ≤ (60/500000)*u^2 := by
    have h := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    rw [pow_succ,sq_abs]
    nlinarith only [h]
  have hkap := mul_le_mul_of_nonneg_right hk (sq_nonneg (chart u))
  have hk3 := mul_le_mul h3 h3' (by positivity) (by norm_num : (0:ℝ) ≤ 620)
  have hv : (∑ k, (member V i (chart u) k-reference (a+V) (b-V) i k)^2) =
      (∑ k, (linearShear (a+V) (b-V) i k)^2)*(chart u)^2 := by
    simp only [member,add_sub_cancel_left,mul_pow,sum_mul]
  refine ⟨(by nlinarith only [hb,sq_nonneg (chart u)]),?_,?_,?_⟩
  · nlinarith only [hb',hc2]
  · nlinarith only [htorque,he,hu3,hkap,hk3,hc2,sq_abs (chart u)]
  · rw [hv,shear_eq (r:=r) (t:=t) hU hZ i]
    have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (chart u))
    nlinarith only [h,hc2]
end
end Kuramoto.Near.Ultra.AngularData
