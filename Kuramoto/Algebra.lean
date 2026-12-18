import Mathlib

/-!
# The algebraic number `q*` and the choice of rational parameters

`qPoly` is the degree 8 polynomial of the paper, Eq. (3). It has exactly one root `q*` in `(0,1)`.
For every `μ < (4 + 2q*)/(7 + q*)` there are rational `q < q*` and `w` such that the two stability
inequalities `condO`, `condE` of the split four-cluster state hold and `μ < (4 + 2q)/(7 + q)`.
-/

namespace Kuramoto

/-- The polynomial of the paper, Eq. (3). -/
def qPoly (q : ℝ) : ℝ :=
  9 * q ^ 8 + 72 * q ^ 7 + 288 * q ^ 6 + 448 * q ^ 5 + 470 * q ^ 4 + 88 * q ^ 3 - 208 * q ^ 2
    - 128 * q - 15

/-- Stability of the modes odd under the reflection of the template, in the limit `h → 0`. -/
def condO (q w : ℝ) : ℝ := 4 + 2 * w ^ 2 - w ^ 2 * (1 - q) ^ 2 - 2 * ((w - 1) + q * (w + 1)) ^ 2

/-- Stability of the modes even under the reflection of the template, in the limit `h → 0`. -/
def condE (q w : ℝ) : ℝ := 4 + 2 * w ^ 2 - (2 + 2 * q - (1 - q) * w) ^ 2

/-- `qPoly q / q²` is strictly increasing on `q > 0`. -/
lemma qPoly_mul_sq_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : qPoly a * b ^ 2 < qPoly b * a ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have h (n : ℕ) : 0 ≤ b ^ n - a ^ n := sub_nonneg.2 (pow_le_pow_left₀ ha.le hab.le n)
  have e : qPoly b * a ^ 2 - qPoly a * b ^ 2 =
      a ^ 2 * b ^ 2 * (9 * (b ^ 6 - a ^ 6) + 72 * (b ^ 5 - a ^ 5) + 288 * (b ^ 4 - a ^ 4)
        + 448 * (b ^ 3 - a ^ 3) + 470 * (b ^ 2 - a ^ 2) + 88 * (b ^ 1 - a ^ 1))
      + 128 * (a * b * (b - a)) + 15 * (b ^ 2 - a ^ 2) := by unfold qPoly; ring
  have h1 : 0 < a * b * (b - a) := by have := sub_pos.2 hab; positivity
  have h2 : 0 ≤ a ^ 2 * b ^ 2 * (9 * (b ^ 6 - a ^ 6) + 72 * (b ^ 5 - a ^ 5) + 288 * (b ^ 4 - a ^ 4)
        + 448 * (b ^ 3 - a ^ 3) + 470 * (b ^ 2 - a ^ 2) + 88 * (b ^ 1 - a ^ 1)) := by
    have := h 6; have := h 5; have := h 4; have := h 3; have := h 2; have := h 1
    positivity
  linarith [h 2]

lemma qPoly_neg_of_lt_root {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : qPoly b = 0) :
    qPoly a < 0 := by
  have := qPoly_mul_sq_lt ha hab
  rw [hb, zero_mul] at this
  have hb0 : 0 < b ^ 2 := by have := ha.trans hab; positivity
  by_contra h
  push Not at h
  nlinarith [mul_nonneg h hb0.le]

lemma root_gt_of_neg {a q : ℝ} (hq0 : 0 < q) (hq : qPoly q = 0) (ha : qPoly a < 0) (ha0 : 0 < a) :
    a < q := by
  rcases lt_trichotomy a q with h | h | h
  · exact h
  · rw [h, hq] at ha; exact absurd ha (lt_irrefl _)
  · have := qPoly_mul_sq_lt hq0 h
    rw [hq, zero_mul] at this
    have h2 : 0 < q ^ 2 := by positivity
    nlinarith [mul_pos (neg_pos.2 ha) h2]

lemma lt_root_of_pos {a q : ℝ} (hq0 : 0 < q) (hq : qPoly q = 0) (ha : 0 < qPoly a) (ha0 : 0 < a) :
    q < a := by
  rcases lt_trichotomy a q with h | h | h
  · have := qPoly_neg_of_lt_root ha0 h hq; linarith
  · rw [h, hq] at ha; exact absurd ha (lt_irrefl _)
  · exact h

theorem existsUnique_qStar : ∃! q : ℝ, (0 < q ∧ q < 1) ∧ qPoly q = 0 := by
  have hc : ContinuousOn qPoly (Set.Icc 0 1) := by unfold qPoly; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (qPoly 0) (qPoly 1) := by unfold qPoly; constructor <;> norm_num
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := intermediate_value_Icc zero_le_one hc hmem
  have h0 : q ≠ 0 := by rintro rfl; unfold qPoly at hq; norm_num at hq
  have h1 : q ≠ 1 := by rintro rfl; unfold qPoly at hq; norm_num at hq
  have hq0' : 0 < q := lt_of_le_of_ne hq0 h0.symm
  refine ⟨q, ⟨⟨hq0', lt_of_le_of_ne hq1 h1⟩, hq⟩, ?_⟩
  rintro y ⟨⟨hy0, _⟩, hy⟩
  rcases lt_trichotomy y q with h | h | h
  · have := qPoly_neg_of_lt_root hy0 h hq; linarith
  · exact h
  · have := qPoly_neg_of_lt_root hq0' h hy; linarith

/-- For `q` below the root, the choice `w = √(q² + 6q + 1)/(q + 1)` satisfies both stability
inequalities. -/
lemma exists_real_w {q : ℝ} (h1 : 1 / 3 < q) (h2 : q < 1) (hq : qPoly q < 0) :
    ∃ w : ℝ, 0 < condO q w ∧ 0 < condE q w ∧ 1 < w ∧ w < 3 / 2 := by
  set N : ℝ := q ^ 2 + 6 * q + 1 with hN
  have hNpos : 0 < N := by positivity
  have hq1 : 0 < q + 1 := by linarith
  set w : ℝ := Real.sqrt N / (q + 1) with hw
  have hw0 : 0 < w := by positivity
  have hw2 : w ^ 2 * (q + 1) ^ 2 = N := by
    rw [hw, div_pow, Real.sq_sqrt hNpos.le]; field_simp
  have hf : 0 < 4 * (1 - q ^ 2) * w - (2 * q ^ 2 * w ^ 2 + (3 * q - 1) * (q + 1)) := by
    by_contra hcon
    push Not at hcon
    have hA : 0 ≤ 4 * (1 - q ^ 2) * w * (q + 1) ^ 2 := by
      have : 0 < 1 - q ^ 2 := by nlinarith
      positivity
    have hB : 4 * (1 - q ^ 2) * w * (q + 1) ^ 2 ≤
        2 * q ^ 2 * N + (3 * q - 1) * (q + 1) ^ 3 := by
      rw [← hw2]
      have : 0 < (q + 1) ^ 2 := by positivity
      nlinarith
    have hsq := pow_le_pow_left₀ hA hB 2
    have e1 : (4 * (1 - q ^ 2) * w * (q + 1) ^ 2) ^ 2 = 16 * (1 - q ^ 2) ^ 2 * N * (q + 1) ^ 2 := by
      rw [← hw2]; ring
    have e2 : (2 * q ^ 2 * N + (3 * q - 1) * (q + 1) ^ 3) ^ 2
        - 16 * (1 - q ^ 2) ^ 2 * N * (q + 1) ^ 2 = qPoly q := by
      rw [hN]; unfold qPoly; ring
    rw [e1] at hsq
    linarith
  have he : w ^ 2 * (q + 1) ^ 2 - N = 0 := by linarith
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have : condO q w = 4 * (1 - q ^ 2) * w - (2 * q ^ 2 * w ^ 2 + (3 * q - 1) * (q + 1))
        - (w ^ 2 * (q + 1) ^ 2 - N) := by rw [hN]; unfold condO; ring
    rw [this]; linarith
  · have : condE q w = 4 * (1 - q ^ 2) * w - (2 * q ^ 2 * w ^ 2 + (3 * q - 1) * (q + 1))
        + (w ^ 2 * (q + 1) ^ 2 - N) := by rw [hN]; unfold condE; ring
    rw [this]; linarith
  · rw [hw, lt_div_iff₀ hq1, one_mul]
    apply Real.lt_sqrt_of_sq_lt
    rw [hN]; nlinarith
  · rw [hw, div_lt_iff₀ hq1]
    rw [Real.sqrt_lt' (by positivity)]
    rw [hN]; nlinarith [sq_nonneg (q - 1)]

/-- Rational parameters below the root. -/
theorem exists_rational_params {qs μ : ℝ} (h0 : 0 < qs) (h1 : qs < 1) (hqs : qPoly qs = 0)
    (hμ : μ < (4 + 2 * qs) / (7 + qs)) :
    ∃ q w : ℚ, (1 / 2 : ℝ) < q ∧ (q : ℝ) < 1 ∧ (1 : ℝ) < w ∧ (w : ℝ) < 3 / 2 ∧
      0 < condO q w ∧ 0 < condE q w ∧ μ < (4 + 2 * (q : ℝ)) / (7 + q) := by
  have hhalf : (1 / 2 : ℝ) < qs :=
    root_gt_of_neg h0 hqs (by unfold qPoly; norm_num) (by norm_num)
  have hlt1 : (4 + 2 * qs) / (7 + qs) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hμ2 : 0 < 2 - μ := by linarith
  have hq' : (7 * μ - 4) / (2 - μ) < qs := by
    rw [lt_div_iff₀ (by linarith)] at hμ
    rw [div_lt_iff₀ hμ2]; linarith
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (max_lt hhalf hq')
  have hq1 : (1 / 2 : ℝ) < q := (le_max_left _ _).trans_lt hqlo
  have hq2 : (7 * μ - 4) / (2 - μ) < q := (le_max_right _ _).trans_lt hqlo
  have hneg : qPoly q < 0 := qPoly_neg_of_lt_root (by linarith) hqhi hqs
  obtain ⟨w₀, hO, hE, hw1, hw2⟩ := exists_real_w (by linarith) (hqhi.trans h1) hneg
  have hopen : IsOpen {w : ℝ | 0 < condO q w ∧ 0 < condE q w ∧ 1 < w ∧ w < 3 / 2} := by
    have c1 : Continuous fun w : ℝ => condO q w := by unfold condO; fun_prop
    have c2 : Continuous fun w : ℝ => condE q w := by unfold condE; fun_prop
    exact (isOpen_lt continuous_const c1).and ((isOpen_lt continuous_const c2).and
      ((isOpen_lt continuous_const continuous_id').and (isOpen_lt continuous_id' continuous_const)))
  obtain ⟨w, hwO, hwE, hw1, hw2⟩ :=
    Rat.denseRange_cast.exists_mem_open hopen ⟨w₀, hO, hE, hw1, hw2⟩
  refine ⟨q, w, hq1, hqhi.trans h1, hw1, hw2, hwO, hwE, ?_⟩
  rw [div_lt_iff₀ hμ2] at hq2
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Kuramoto
