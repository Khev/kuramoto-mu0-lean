import Kuramoto.Kernel.Bernstein
import Kuramoto.Kernel.Cover

open Finset
namespace Kuramoto.Kernel.Bernstein

lemma interval_parameter {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a+(b-a)*t := by
  rcases hab.eq_or_lt with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have : x = a := by linarith [hx.1, hx.2]
    simp [this]
  · refine ⟨(x-a)/(b-a), ⟨div_nonneg (by linarith [hx.1]) (by linarith), ?_⟩, ?_⟩
    · exact (div_le_one (by linarith)).2 (by linarith [hx.2])
    · field_simp; ring

lemma clear_positive_scale {p d : ℝ} (hd : 0 < d) (hp : 0 ≤ d*p) : 0 ≤ p := by
  exact nonneg_of_mul_nonneg_right hp hd

/-- Finite certificates whose leaves prove identities and signs after positive denominator clearing.
Both closed children are mandatory at every split. -/
inductive SignCert (p : ℝ → ℝ) : ℝ → ℝ → Prop
  | leaf (a b : ℝ) (hab : a ≤ b) (n : ℕ) (controls : ℕ → ℝ)
      (scale : ℝ → ℝ) (positive : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < scale t)
      (identity : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        scale t * p (a+(b-a)*t) = eval n controls t)
      (sign : ∀ i ≤ n, 0 ≤ controls i) : SignCert p a b
  | split (a b c : ℝ) (inside : c ∈ Set.Icc a b)
      (left : SignCert p a c) (right : SignCert p c b) : SignCert p a b

theorem SignCert.sound {p : ℝ → ℝ} {a b : ℝ} (cert : SignCert p a b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 ≤ p x := by
  induction cert with
  | leaf a b hab n controls scale hscale hid hsign =>
    obtain ⟨t, ht, rfl⟩ := interval_parameter hab hx
    apply clear_positive_scale (hscale t ht)
    rw [hid t ht]; exact eval_nonneg n controls ht hsign
  | split a b c hc hl hr ihl ihr =>
    rcases le_total x c with h | h
    · exact ihl ⟨hx.1, h⟩
    · exact ihr ⟨h, hx.2⟩

/-- A rational control vector is checked using ordinary kernel-reduced `decide`. -/
def checkControls {n : ℕ} (b : Fin (n+1) → ℚ) : Bool := decide (∀ i, 0 ≤ b i)

theorem checkControls_sound {n : ℕ} (b : Fin (n+1) → ℚ) (h : checkControls b = true) :
    ∀ i, (0 : ℝ) ≤ (b i : ℝ) := by
  have hq : ∀ i, 0 ≤ b i := of_decide_eq_true h
  intro i; exact_mod_cast hq i

/-- Factoring an origin square is valid also on the vanishing slice. -/
lemma square_factor_nonneg {u Q p : ℝ} (hid : p = u^2 * Q) (hQ : 0 ≤ Q) : 0 ≤ p := by
  rw [hid]; exact mul_nonneg (sq_nonneg _) hQ

/-- The two closed triangular substitutions cover an entire nonnegative square, origin included. -/
theorem triangle_cover {cap u v : ℝ} (hu : u ∈ Set.Icc 0 cap) (hv : v ∈ Set.Icc 0 cap) :
    ∃ r ∈ Set.Icc (0 : ℝ) cap, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      (u = r ∧ v = r*s) ∨ (u = r*s ∧ v = r) := by
  rcases le_total v u with h | h
  · by_cases hz : u = 0
    · have hvz : v = 0 := by linarith [hv.1]
      refine ⟨0, ?_, 0, by norm_num, Or.inl ?_⟩
      · simpa [hz] using hu
      · simp [hz, hvz]
    · have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hz)
      refine ⟨u, hu, v/u, ⟨div_nonneg hv.1 hu.1, (div_le_one hu0).2 h⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      field_simp
  · by_cases hz : v = 0
    · have huz : u = 0 := by linarith [hu.1]
      refine ⟨0, ?_, 0, by norm_num, Or.inr ?_⟩
      · simpa [hz] using hv
      · simp [hz, huz]
    · have hv0 : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hz)
      refine ⟨v, hv, u/v, ⟨div_nonneg hu.1 hv.1, (div_le_one hv0).2 h⟩,
        Or.inr ⟨?_, rfl⟩⟩
      field_simp

lemma triangle_sign_sound (p : ℝ → ℝ → ℝ) {cap u v : ℝ}
    (hu : u ∈ Set.Icc 0 cap) (hv : v ∈ Set.Icc 0 cap)
    (hleft : ∀ r ∈ Set.Icc (0 : ℝ) cap, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p r (r*s))
    (hright : ∀ r ∈ Set.Icc (0 : ℝ) cap, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p (r*s) r) :
    0 ≤ p u v := by
  obtain ⟨r, hr, s, hs, h | h⟩ := triangle_cover hu hv
  · rw [h.1, h.2]; exact hleft r hr s hs
  · rw [h.1, h.2]; exact hright r hr s hs
end Kuramoto.Kernel.Bernstein
