import Mathlib

/-! PROVED. Integrability by successive one-dimensional translations.
Zero arguments have infinite weight, including on entire exceptional lines. -/
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Kuramoto.P3

noncomputable def singular (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal |t|) ^ (-(3/4 : ℝ))

lemma singular_measurable : Measurable singular :=
  measurable_id.abs.ennreal_ofReal.pow_const _

@[simp] lemma singular_zero : singular 0 = ∞ := by
  simp [singular, ENNReal.zero_rpow_of_neg (by norm_num : -(3/4:ℝ)<0)]

lemma singular_pos {x : ℝ} (hx : 0 < x) :
    singular x = ENNReal.ofReal (x ^ (-(3/4 : ℝ))) := by
  rw [singular, abs_of_pos hx, ENNReal.ofReal_rpow_of_pos hx]

lemma singular_finite {x : ℝ} (hx : x ≠ 0) : singular x < ∞ :=
  lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)).ne' ENNReal.ofReal_ne_top)

lemma singular_anti {x y : ℝ} (h : |x| ≤ |y|) : singular y ≤ singular x := by
  unfold singular
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)

lemma singular_mul (x y : ℝ) : singular (x*y) = singular x * singular y := by
  rw [singular, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  rfl

lemma singular_unit_finite : (∫⁻ x in ball (0:ℝ) 1, singular x) < ∞ := by
  let f := fun x : ℝ => ‖x‖ ^ (-(3/4:ℝ))
  have hf : IntegrableOn f (ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3/4) (by simp) (by norm_num)
    · exact Eventually.of_forall fun x => by
        dsimp [f]; rw [one_mul, abs_of_nonneg (by positivity)]
    · exact (measurable_id.norm.pow_const _).aestronglyMeasurable
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  unfold IntegrableOn at hf
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hf.lintegral_lt_top
  filter_upwards [ae_restrict_of_ae hn] with x hx
  simp only [singular, f, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx)]

private lemma singular_affine :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ a b : ℝ,
      (∫⁻ t in ball (0:ℝ) 1, singular (a+t*b)) ≤ singular b * K := by
  let S := ball (0:ℝ) 1
  let g := S.indicator singular
  let K := (∫⁻ t, g t) + volume S
  have hK : K < ∞ := by
    unfold K g
    rw [lintegral_indicator measurableSet_ball]
    exact ENNReal.add_lt_top.mpr ⟨singular_unit_finite,measure_ball_lt_top⟩
  have hpos : 0 < K := (measure_ball_pos volume _ zero_lt_one).trans_le le_add_self
  refine ⟨K,hK,fun a b => ?_⟩
  by_cases hb : b = 0
  · rw [hb,singular_zero,ENNReal.top_mul hpos.ne']; exact le_top
  have hh (t : ℝ) : a+t*b = b*(a/b+t) := by field_simp
  simp_rw [hh,singular_mul]
  rw [lintegral_const_mul' _ _ (singular_finite hb).ne]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ t in S, g (a/b+t) + 1 := by
        apply lintegral_mono
        intro t
        dsimp only
        by_cases ht : a/b+t ∈ S
        · rw [show g (a/b+t)=_ from indicator_of_mem ht singular]; exact le_self_add
        · have h1 : 1 ≤ |a/b+t| := by simpa [S] using ht
          apply le_trans (singular_anti (x := 1) (by rwa [abs_one]))
          simp [singular]
    _ ≤ K := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,one_mul]
        apply add_le_add_left
        exact (setLIntegral_le_lintegral S _).trans_eq (lintegral_add_left_eq_self g (a/b))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

/-- If along one family of lines the argument is affine with slope g,
local integrability follows from integrability of the same power of g. -/
theorem singular_of_affine {f g : X → ℝ} (hf : Measurable f) (v : X)
    (ha : ∀ x t, f (x+t • v) = f x+t*g x)
    (hg : ∀ R : ℝ, (∫⁻ x in ball (0:X) R, singular (g x) ∂μ) < ∞)
    (R : ℝ) : (∫⁻ x in ball (0:X) R, singular (f x) ∂μ) < ∞ := by
  let S := ball (0:ℝ) 1
  let B := ball (0:X) R
  let C := ball (0:X) (R+‖v‖)
  let w := B.indicator (fun x => singular (f x))
  have hw : Measurable w := (singular_measurable.comp hf).indicator measurableSet_ball
  obtain ⟨K,hK,hbound⟩ := singular_affine
  have hfin : (∫⁻ x, ∫⁻ t in S, w (x+t • v) ∂volume ∂μ) < ∞ := by
    have hi (x : X) : (∫⁻ t in S, w (x+t • v)) ≤ C.indicator (fun y => singular (g y)*K) x := by
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        refine le_trans ?_ (hbound (f x) (g x))
        apply lintegral_mono
        intro t
        dsimp only
        rw [← ha]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem hx, ← lintegral_zero]
        apply setLIntegral_mono' measurableSet_ball
        intro t ht
        have hne : x+t • v ∉ B := by
          intro h
          apply hx
          have h1 : ‖x+t • v‖ < R := by simpa [B] using h
          have h2 : ‖t‖ < 1 := by simpa [S] using ht
          have h3 := norm_sub_le (x+t • v) (t • v)
          rw [add_sub_cancel_right,norm_smul] at h3
          simpa [C] using (show ‖x‖ < R+‖v‖ by nlinarith [norm_nonneg v])
        exact le_of_eq (indicator_of_notMem hne _)
    apply lt_of_le_of_lt (lintegral_mono hi)
    rw [lintegral_indicator measurableSet_ball,lintegral_mul_const' _ _ hK.ne]
    exact ENNReal.mul_lt_top (hg _) hK
  have hm : Measurable (Function.uncurry fun (x : X) (t : ℝ) => w (x+t • v)) :=
    hw.comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable] at hfin
  simp_rw [lintegral_add_right_eq_self w,lintegral_const, Measure.restrict_apply_univ] at hfin
  rw [show w = _ from rfl,lintegral_indicator measurableSet_ball] at hfin
  by_contra! he
  rw [top_le_iff.mp he,ENNReal.top_mul (measure_ball_pos volume _ zero_lt_one).ne'] at hfin
  exact lt_irrefl _ hfin

end Kuramoto.P3
