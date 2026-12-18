import Kuramoto.Near.U1StarData
import Kuramoto.Near.Raw
namespace Kuramoto.Near.Ultra.Star
open Finset
noncomputable section

def delta (j : Fin 4) : ℝ := ![0,Real.pi/2,Real.pi,-Real.pi/2] j
def refKernel (a β τ : ℝ) (v : Fin 2 → ℝ) (t : ℝ) (j : Fin 4) :=
  β+τ*Real.sin (delta j-t)+dist v (ref a j)*Real.cos (delta j-t)

lemma q_actual {a t : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (fun j => refKernel a (qBeta a (Real.sin t) (Real.cos t))
      (qTorque a (Real.sin t) (Real.cos t)) (qVector a (Real.sin t) (Real.cos t)) t j) =
    ![qOwn a (Real.sin t) (Real.cos t),qNear a (Real.sin t) (Real.cos t),
      qOpp a (Real.sin t) (Real.cos t),qFar a (Real.sin t) (Real.cos t)] := by
  obtain ⟨h0,h1,h2,h3⟩ := q_geometry (s:=Real.sin t) (d:=Real.cos t) ha hb
  funext j
  fin_cases j <;> simp [refKernel,delta,qOwn,qNear,qOpp,qFar,h0,h1,h2,h3,
    neg_div,Real.sin_sub,Real.cos_sub] <;> ring

lemma d_actual {a t y z : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (fun j => refKernel a (dBeta (dDa a y z) (dDb a y z) (Real.sin t) (Real.cos t))
      (dTorque (dDa a y z) (dDb a y z) (Real.sin t) (Real.cos t))
      (dVector a y z) t j) =
    ![dOwn (dDa a y z) (dDb a y z) (dDj a y z) (Real.sin t) (Real.cos t),
      dNear (dDa a y z) (dDb a y z) (dDn a y z) (Real.sin t) (Real.cos t),
      dOpp (dDa a y z) (dDb a y z) (Real.sin t) (Real.cos t),
      dFar (dDa a y z) (dDb a y z) (Real.sin t) (Real.cos t)] := by
  obtain ⟨h0,h1,h2,h3⟩ := d_geometry (y:=y) (z:=z) ha hb
  funext j
  fin_cases j <;> simp [refKernel,delta,dOwn,dNear,dOpp,dFar,h0,h1,h2,h3,
    neg_div,Real.sin_sub,Real.cos_sub] <;> ring

lemma small_ratio {t : ℝ} (ht : |t| ≤ 1/10) :
    |Real.sin t/Real.cos t| ≤ 101/1000 := by
  have hsq : t^2 ≤ (1/10:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hc : 199/200 ≤ Real.cos t := by
    linarith only [(Kuramoto.P2.NearMain.cos_defect t).2,hsq]
  have hp : 0 < Real.cos t := by linarith only [hc]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hs : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  linarith only [hs,ht,hc]

lemma small_sine_credit {t : ℝ} (ht : |t| ≤ 1/10) :
    (5/100:ℝ)*t^2 ≤ (17/250)*Real.sin t^2 := by
  have hs : (99/100:ℝ)*|t| ≤ |Real.sin t| := by
    have he := Real.abs_sub_sin_le t
    have htri : |t| ≤ |t-Real.sin t|+|Real.sin t| := by
      simpa using abs_add_le (t-Real.sin t) (Real.sin t)
    have hsq := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ht 2) (abs_nonneg t)
    linarith only [he,htri,hsq,abs_nonneg t]
  have h2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs,sq_abs] at h2
  nlinarith only [h2,sq_nonneg t]

lemma full_sine_credit {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    (3/1000:ℝ)*t^2 ≤ (1/125)*Real.sin t^2 := by
  have ht' : |t| ≤ Real.pi/2 := by linarith only [ht,Real.pi_pos]
  have he := Real.mul_abs_le_abs_sin ht'
  have hp := Real.pi_pos
  have hpi : Real.pi < 315/100 := by linarith only [Real.pi_lt_d2]
  have hn : 0 ≤ (2/Real.pi:ℝ) := by positivity
  have h2 := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs,sq_abs] at h2
  have hrat : (4/10:ℝ) ≤ (2/Real.pi)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [hpi,hp]
  nlinarith only [mul_le_mul_of_nonneg_right hrat (sq_nonneg t),h2,sq_nonneg t]
end
end Kuramoto.Near.Ultra.Star
