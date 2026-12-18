import Mathlib

namespace Kuramoto.P2

/-- The final algebraic step in Lemma order. The hypotheses are its analytic
quartic inequality and the already-derived first-order cap; neither is hidden. -/
theorem order_linear_of_quartic {a p y : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hpa : p ≤ a ^ 2) (hy : 0 ≤ y)
    (hquartic : (1 - 2 * p + y ^ 2) ^ 2 ≤ 16 * a ^ 2 - 8 * p * (1 - y)) :
    2 * p + (2 - 12 * a ^ 2) * y ^ 2 ≤ 16 * a ^ 2 - 1 := by
  have hY : 0 ≤ p * (8 * (y - 1 / 2) ^ 2) := mul_nonneg hp (by positivity)
  have hcap : 0 ≤ (a ^ 2 - p) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hpa) (sq_nonneg y)
  nlinarith only [hquartic, hY, hcap, sq_nonneg (p * 2), sq_nonneg (y ^ 2)]

/-- The coefficients in v18's parameter eta agree with those from the quartic. -/
lemma order_coefficients (mu : ℝ) :
    (5 / 4 - 6 * (3 / 4 - mu) - 12 * (3 / 4 - mu) ^ 2 = 2 - 12 * (1 - mu) ^ 2) ∧
    (8 * (3 / 4 - mu) + 16 * (3 / 4 - mu) ^ 2 = 16 * (1 - mu) ^ 2 - 1) := by
  constructor <;> ring

end Kuramoto.P2
