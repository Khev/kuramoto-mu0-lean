import Kuramoto.Mu0.Sheets

/-! PROVED: closed rational angular chart and width conversions.
The original angular domain is retained even though the rational packet chart
is slightly wider. -/
namespace Kuramoto.Mu0

lemma chart_cos_lower {t : ℝ} (ht : |t| ≤ Real.pi/4) : (707/1000:ℝ) ≤ Real.cos t := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) ht
  rw [Real.cos_abs, Real.cos_pi_div_four] at h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  nlinarith

noncomputable def chart (t : ℝ) : ℝ := 2*Real.tan (t/2)
noncomputable def chartD (x : ℝ) : ℝ := 1+x^2/4
noncomputable def chartC (x : ℝ) : ℝ := 1-x^2/4
lemma chartD_pos (x : ℝ) : 0 < chartD x := by unfold chartD; positivity

lemma chart_cos {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    Real.cos t = chartC (chart t)/chartD (chart t) := by
  have hc : Real.cos t ≠ -1 := by linarith [chart_cos_lower ht]
  rw [Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq t hc]
  unfold chartC chartD chart
  congr 1 <;> ring
lemma chart_sin (t : ℝ) : Real.sin t = chart t/chartD (chart t) := by
  rw [Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq t]
  unfold chart chartD
  congr 1
  ring

lemma chart_bound {t : ℝ} (ht : |t| ≤ Real.pi/4) : |chart t| < (829/1000:ℝ) := by
  have hc := chart_cos_lower ht
  have he := chart_cos ht
  have hd := chartD_pos (chart t)
  have hm := (eq_div_iff hd.ne').mp he
  have hb := mul_le_mul_of_nonneg_right hc hd.le
  unfold chartD chartC at hm
  unfold chartD at hb
  nlinarith [sq_abs (chart t), abs_nonneg (chart t)]

lemma chart_p {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    Real.sin (4*t)/4 =
      chartC (chart t)*chart t*((chartC (chart t))^2-(chart t)^2)/(chartD (chart t))^4 := by
  rw [show 4*t=2*(2*t) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
    chart_cos ht, chart_sin t]
  have hd := (chartD_pos (chart t)).ne'
  have hu := Real.sin_sq_add_cos_sq t
  rw [chart_cos ht, chart_sin t] at hu
  field_simp at hu ⊢
  linear_combination (4*chart t*chartC (chart t))*hu

lemma chart_q {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    (Real.sin t)^2*(Real.cos t)^2 =
      (chartC (chart t))^2*(chart t)^2/(chartD (chart t))^4 := by
  rw [chart_cos ht, chart_sin t]
  ring

/-- Jordan's inequality compares the raw radian width with the certificate moment. -/
lemma radian_pointwise {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    (Real.sin (2*t))^2/4 ≤ t^2 ∧
      t^2 ≤ (Real.pi/2)^2*((Real.sin (2*t))^2/4) := by
  have hlo := Real.sin_sq_le_sq (x := 2*t)
  have hb : |2*t| ≤ Real.pi/2 := by rw [abs_mul]; norm_num; linarith
  have hhi := Real.mul_abs_le_abs_sin hb
  have hmul := mul_le_mul_of_nonneg_left hhi Real.pi_pos.le
  have hp : Real.pi*(2/Real.pi*|2*t|) = 2*|2*t| := by field_simp
  rw [hp] at hmul
  have hs : (2*|2*t|)^2 ≤ (Real.pi*|Real.sin (2*t)|)^2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  simp only [mul_pow, sq_abs] at hs
  constructor <;> nlinarith

variable {V : Type} [Fintype V] [Nonempty V]
open P2.NearMain
namespace FullSheets
variable {θ : V → ℝ} (P : FullSheets θ)
noncomputable def radianSq : ℝ := avg (fun i => (P.u i)^2)
lemma radianSq_bounds : P.z ≤ P.radianSq ∧ P.radianSq ≤ (Real.pi/2)^2*P.z := by
  have hq (i : V) : P.q i = (Real.sin (2*P.u i))^2/4 := by
    rw [P.q_eq, Real.sin_two_mul]; ring
  constructor
  · rw [← P.mean_q]
    apply avg_mono; intro i
    rw [hq]; exact (radian_pointwise (P.abs_u i)).1
  · rw [← P.mean_q, ← avg_mul]
    apply avg_mono; intro i
    rw [hq]; exact (radian_pointwise (P.abs_u i)).2
end FullSheets
end Kuramoto.Mu0
