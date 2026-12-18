import Kuramoto.P2.NearMainTrig
import Kuramoto.P2.NearMainMoments

/-! PROVED: D.1 sine concentration, before choosing a graph gauge. -/
namespace Kuramoto.P2.NearMain
open Finset

lemma sine_chord {x H : ℝ} (hH : 0 < H) (hHp : H ≤ Real.pi)
    (hx : 0 ≤ x) (hxH : x ≤ H) : x*Real.sin H ≤ H*Real.sin x := by
  have ht : 0 ≤ x/H := div_nonneg hx hH.le
  have htu : x/H ≤ 1 := (div_le_one hH).mpr hxH
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show H ∈ Set.Icc 0 Real.pi from ⟨hH.le, hHp⟩)
    (sub_nonneg.mpr htu) ht (by ring : 1-x/H+x/H=1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, mul_zero, zero_add,
    div_mul_cancel₀ x hH.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hH.le
  field_simp at hm
  nlinarith only [hm]

lemma main_sine_ratio {u h s : ℝ} (hh : 0 < h) (hhp : 2*h ≤ Real.pi)
    (hu : |u| ≤ h) (hs : 0 ≤ s) (hsin : s ≤ Real.sin (2*h)) :
    s^2*u^2 ≤ h^2*(Real.sin (2*u))^2 := by
  have hc := sine_chord (by positivity : 0 < 2*h) hhp
    (by positivity : 0 ≤ 2*|u|) (by linarith only [hu])
  have hm := mul_le_mul_of_nonneg_left hsin (abs_nonneg u)
  have hle : |u| * s ≤ h*Real.sin (2*|u|) := by linarith only [hc, hm]
  have hleft : 0 ≤ |u| * s := by positivity
  have hsq := (sq_le_sq₀ hleft (hleft.trans hle)).mpr hle
  have he : (Real.sin (2*|u|))^2 = (Real.sin (2*u))^2 := by
    rcases le_total 0 u with hp | hn
    · simp [abs_of_nonneg hp]
    · simp [abs_of_nonpos hn, Real.sin_neg, mul_neg]
  rw [mul_pow, mul_pow, sq_abs, he] at hsq
  nlinarith only [hsq]

lemma stray_sine_floor {u h s : ℝ} (hh : 0 ≤ h) (hu : h ≤ |u|)
    (hup : |u| ≤ Real.pi/4) (hs : 0 ≤ s) (hsin : s ≤ Real.sin (2*h)) :
    s^2 ≤ (Real.sin (2*u))^2 := by
  have hm : Real.sin (2*h) ≤ Real.sin (2*|u|) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hle := hsin.trans hm
  have hsq := (sq_le_sq₀ hs (hs.trans hle)).mpr hle
  rcases le_total 0 u with hp | hn
  · simpa only [abs_of_nonneg hp] using hsq
  · simpa only [abs_of_nonpos hn, mul_neg, Real.sin_neg, neg_sq] using hsq

lemma stray_mass_concentration {ι : Type*} (e : Finset ι) (x u : ι → ℝ)
    {s S beta : ℝ} (hs : 0 < s) (hx : ∀ i ∈ e, 0 ≤ x i)
    (hfloor : ∀ i ∈ e, s^2 ≤ (Real.sin (2*u i))^2)
    (hS : (∑ i ∈ e, x i*(Real.sin (2*u i))^2) ≤ S)
    (htest : S ≤ beta*s^2) : ∑ i ∈ e, x i ≤ beta := by
  have hm : (∑ i ∈ e, x i)*s^2 ≤ ∑ i ∈ e, x i*(Real.sin (2*u i))^2 := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfloor i hi) (hx i hi)
  nlinarith only [hm, hS, htest, sq_pos_of_pos hs]

lemma main_second_concentration {ι : Type*} (s : Finset ι) (x u : ι → ℝ)
    {h cut S phi : ℝ} (hcut : 0 < cut) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hratio : ∀ i ∈ s, cut^2*u i^2 ≤ h^2*(Real.sin (2*u i))^2)
    (hS : (∑ i ∈ s, x i*(Real.sin (2*u i))^2) ≤ S)
    (htest : S*h^2 ≤ phi*cut^2) : ∑ i ∈ s, x i*u i^2 ≤ phi := by
  have hm : cut^2*(∑ i ∈ s, x i*u i^2) ≤
      h^2*(∑ i ∈ s, x i*(Real.sin (2*u i))^2) := by
    simp_rw [mul_sum]
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_nonneg (hx i hi) (sub_nonneg.mpr (hratio i hi))]
  have hp := mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hS)
  nlinarith only [hm, hp, htest, sq_pos_of_pos hcut]

lemma fourth_modulus_to_sine {r delta rlo : ℝ} (hr : 0 ≤ r) (hru : r ≤ 1) (hrlo : 0 ≤ rlo)
    (hsmall : 1-r^2 ≤ delta) (hlo : rlo^2 ≤ 1-delta) :
    (1-r)/2 ≤ delta/(2*(1+rlo)) := by
  have hl : rlo ≤ r := by nlinarith only [hsmall, hlo, hr, hrlo]
  apply (le_div_iff₀ (by positivity : 0 < 2*(1+rlo))).mpr
  have hm := mul_nonneg (sub_nonneg.mpr hru) (sub_nonneg.mpr hl)
  nlinarith only [hsmall, hm]

end Kuramoto.P2.NearMain
