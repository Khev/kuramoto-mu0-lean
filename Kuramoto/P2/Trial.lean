import Mathlib

/-! Exact polynomial identities used by the near-region trial rotation. -/
namespace Kuramoto.P2

noncomputable def ell (k : ℝ) : ℝ := -1 - k ^ 2 / 2
noncomputable def trial (k t : ℝ) : ℂ := (1 + ell k * t ^ 2 : ℝ) + (k * t : ℝ) * Complex.I
noncomputable def torqueMultiplier (t : ℝ) : ℝ := t - 2 / 3 * t ^ 3

lemma trial_normSq (k t : ℝ) :
    Complex.normSq (trial k t) = 1 - 2 * t ^ 2 + (ell k) ^ 2 * t ^ 4 := by
  simp only [trial, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  unfold ell
  <;> ring

lemma trial_norm_le_one {k t : ℝ} (ht : (ell k) ^ 2 * t ^ 2 ≤ 2) : ‖trial k t‖ ≤ 1 := by
  have hm := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)
  have hn := trial_normSq k t
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (trial k t)]

lemma same_trial_normSq (k a b : ℝ) :
    Complex.normSq (trial k a - trial k b) =
      (a - b) ^ 2 * (k ^ 2 + (ell k) ^ 2 * (a + b) ^ 2) := by
  simp only [trial, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  <;> ring

lemma adjacent_trial_normSq (k a b : ℝ) :
    Complex.normSq (trial k a - Complex.I * trial k b) =
      2 - 2 * k * (a - b) - 2 * (a ^ 2 + b ^ 2) +
        2 * ell k * k * a * b * (a - b) + (ell k) ^ 2 * (a ^ 4 + b ^ 4) := by
  simp only [trial, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  unfold ell
  <;> ring

lemma opposite_trial_normSq (k a b : ℝ) :
    Complex.normSq (trial k a + trial k b) =
      (2 + ell k * (a ^ 2 + b ^ 2)) ^ 2 + k ^ 2 * (a + b) ^ 2 := by
  simp only [trial, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  <;> ring

lemma torqueMultiplier_sub (a b : ℝ) :
    torqueMultiplier a - torqueMultiplier b =
      (a - b) * (1 - 2 / 3 * (a ^ 2 + a * b + b ^ 2)) := by
  unfold torqueMultiplier
  ring

lemma cubic_cancellation (a b : ℝ) :
    1 - (a ^ 2 + b ^ 2) =
      (1 - 2 / 3 * (a ^ 2 + a * b + b ^ 2)) - (a - b) ^ 2 / 3 := by ring

lemma centered_remainder (a b : ℝ) :
    (a ^ 2 + a * b + b ^ 2) * (a - b) ^ 2 =
      a ^ 4 + b ^ 4 - a ^ 3 * b - a * b ^ 3 := by ring

end Kuramoto.P2
