import Kuramoto.Near.UltraCuts
import Kuramoto.P2.NearMainTrig
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
def inner2 (t : ℝ) := chart t^2/chartD (chart t)
def inner4 (t : ℝ) := chart t^4/chartD (chart t)
def err (t : ℝ) := Real.sin t-Real.sin (4*t)/4

lemma near_cos {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    inner2 t = 2*(1-Real.cos t) := by
  rw [inner2,chart_cos ht]; have := chartD_pos (chart t)
  field_simp; unfold chartD chartC; ring

lemma inner2_pos (t : ℝ) : 0 ≤ inner2 t := div_nonneg (sq_nonneg _) (chartD_pos _).le
lemma inner4_pos (t : ℝ) : 0 ≤ inner4 t := div_nonneg (by positivity) (chartD_pos _).le
lemma i24 (t : ℝ) : inner2 t^2 ≤ inner4 t := by
  have h := chartD_pos (chart t)
  unfold inner2 inner4
  field_simp
  unfold chartD; nlinarith [show 0 ≤ chart t^6 by positivity]
lemma i2le {t : ℝ} (ht : |t| ≤ Real.pi/4) : inner2 t ≤ t^2 := by
  rw [near_cos ht]; linarith [(P2.NearMain.cos_defect t).2]

lemma sin2le (t : ℝ) : Real.sin t^2 ≤ inner2 t := by
  rw [chart_sin,inner2]
  have := chartD_pos (chart t)
  field_simp
  unfold chartD; nlinarith [show 0 ≤ chart t^4 by positivity]

lemma near_radian {t : ℝ} (ht : |t| ≤ 60/500000) : t^2 ≤ (1001/1000)*inner2 t := by
  have h1 := Real.abs_sub_sin_le t
  have h2 : |t| ≤ |t-Real.sin t| + |Real.sin t| := by
    simpa using abs_add_le (t-Real.sin t) (Real.sin t)
  have h3 : 9999/10000*|t| ≤ |Real.sin t| := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 2) (abs_nonneg t)
    linarith [abs_nonneg t]
  have he := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow,sq_abs,sq_abs] at he
  linarith only [he,sin2le t,sq_nonneg t]

lemma small_chart {t : ℝ} (he : |t| ≤ Real.pi/4) (ht : |t| ≤ 60/500000) :
    |chart t| ≤ 122/10^6 := by
  have h0 : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have hc := (P2.NearMain.cos_defect t).2
  have h : (1+Real.cos t)*chart t = 2*Real.sin t := by
    rw [chart_cos he,chart_sin]; have := chartD_pos (chart t)
    field_simp; unfold chartC chartD; ring
  have hs : 1999/1000 ≤ 1+Real.cos t := by
    have e := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at e; linarith
  have hw := congrArg abs h
  rw [abs_mul,abs_of_pos (show 0 < 1+Real.cos t by linarith),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hw
  have e := mul_le_mul_of_nonneg_right hs (abs_nonneg (chart t))
  rw [hw] at e
  linarith only [h0,e,ht]

lemma central_error {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    (err t)^2 ≤ inner2 t * (9*inner4 t) := by
  have h : err t = Real.sin t*(1-Real.cos t*Real.cos (2*t)) := by
    unfold err; rw [show 4*t=2*(2*t) by ring,Real.sin_two_mul,Real.sin_two_mul];ring
  have hc : 0 ≤ Real.cos t := by linarith [chart_cos_lower ht]
  have hl : 0 ≤ 1-Real.cos t*Real.cos (2*t) := by
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*t)) hc
    linarith [Real.cos_le_one t]
  have hu : 1-Real.cos t*Real.cos (2*t) ≤ 3*chart t^2 := by
    have hs : inner2 t ≤ chart t^2 := by
      apply div_le_self (sq_nonneg _); unfold chartD; nlinarith [sq_nonneg (chart t)]
    have he : Real.cos (2*t) = 1-2*Real.sin t^2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
    rw [he]
    linarith only [hs,sin2le t,near_cos ht,sq_nonneg (chart t),
      mul_le_mul_of_nonneg_right (Real.cos_le_one t) (sq_nonneg (Real.sin t))]
  rw [h,mul_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (sq_nonneg _)).trans
  rw [chart_sin,inner2,inner4]
  exact le_of_eq (by ring)

lemma cauchy3 {V : Type} [Fintype V] {f u v : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, f i ^2 ≤ u i*v i) : avg f ^2 ≤ avg u * avg v := by
  have he : pairAvg (fun i j => 2*(f i*f j)) ≤ pairAvg (fun i j => u i*v j+v i*u j) := by
    apply pairAvg_mono; intro i j
    have hi := mul_le_mul (h i) (h j) (sq_nonneg _) (mul_nonneg (hu i) (hv i))
    have h2 : (2*(f i*f j))^2 ≤ (u i*v j+v i*u j)^2 := by
      linarith only [hi,sq_nonneg (u i*v j-v i*u j)]
    exact le_of_sq_le_sq h2 (add_nonneg (mul_nonneg (hu i) (hv j)) (mul_nonneg (hv i) (hu j)))
  rw [pairAvg_mul,pairAvg_add,Bounds.product,Bounds.product,Bounds.product] at he
  linarith
end
end Kuramoto.Near.Ultra
