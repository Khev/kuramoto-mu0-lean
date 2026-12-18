import Kuramoto.P2.CapsGraph

open Finset
namespace Kuramoto.P2.Caps
variable {V : Type} [Fintype V]

lemma D4_zero_of_cos [Nonempty V] (θ : V → ℝ)
    (hcos : ∀ u v, Real.cos (θ u - θ v) = 1) : D4 θ = 0 := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have he (v : V) : Complex.exp (((4 : ℝ) * θ v : ℝ) * Complex.I) =
      Complex.exp (((4 : ℝ) * θ u : ℝ) * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mpr
    have hc : Real.cos (4 * (θ v - θ u)) = 1 := by
      rw [show 4 * (θ v - θ u) = 2 * (2 * (θ v - θ u)) by ring,
        Real.cos_two_mul, Real.cos_two_mul, hcos]; norm_num
    have hs : Real.sin (4 * (θ v - θ u)) = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq (4 * (θ v - θ u))]
    have hz : Complex.exp (((4 * (θ v - θ u) : ℝ) : ℂ) * Complex.I) = 1 := by
      apply Complex.ext <;> simpa only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.one_re, Complex.one_im] using (by first | exact hc | exact hs)
    convert hz using 1
    congr 1
    push_cast
    ring
  have hr : orderParam θ 4 = Complex.exp (((4 : ℝ) * θ u : ℝ) * Complex.I) := by
    unfold orderParam
    simp_rw [show ∀ v, Complex.exp ((((4 : ℤ) : ℝ) * θ v : ℝ) * Complex.I) =
      Complex.exp (((4 : ℝ) * θ u : ℝ) * Complex.I) by intro v; exact he v]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have hn : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  unfold D4
  rw [hr, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- First-order cap, for every stable fractional state of normalized degree >1/2. -/
theorem state_first_order [Nonempty V] (s : Far.St V) {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1)
    (hdeg : ∀ u, mu * Fintype.card V ≤ ∑ v, s.A u v)
    (hD : 0 < D4 s.θ) : ‖orderParam s.θ 1‖ ≤ 1 - mu := by
  by_contra hn
  have hr : 1 - mu < (ofState s).r := lt_of_not_ge hn
  have hall := (ofState s).semicircle (by linarith : 0 ≤ 1 - mu)
    (by linarith : 1 - mu < 1 / 2) (ofState_degree s hdeg) hr
  have hz : D4 s.θ = 0 := D4_zero_of_cos s.θ (fun u v => by
    rw [cos_diff (s.θ u) (s.θ v) (orderParam s.θ 1).arg]
    obtain ⟨hc, hs⟩ := hall u v
    change Real.cos (s.θ u - (orderParam s.θ 1).arg) = Real.cos (s.θ v - (orderParam s.θ 1).arg) at hc
    change Real.sin (s.θ u - (orderParam s.θ 1).arg) = Real.sin (s.θ v - (orderParam s.θ 1).arg) at hs
    rw [hc, hs]
    nlinarith only [Real.sin_sq_add_cos_sq (s.θ v - (orderParam s.θ 1).arg)])
  linarith

/-- The full analytic quartic O2. Its graph hypotheses contain no moment caps. -/
theorem state_quartic [Nonempty V] (s : Far.St V) {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1)
    (hdeg : ∀ u, mu * Fintype.card V ≤ ∑ v, s.A u v) (hD : 0 < D4 s.θ) :
    (1 - 2 * ‖orderParam s.θ 1‖ ^ 2 + ‖orderParam s.θ 2‖ ^ 2) ^ 2 ≤
      16 * (1 - mu) ^ 2 - 8 * ‖orderParam s.θ 1‖ ^ 2 * (1 - ‖orderParam s.θ 2‖) := by
  have hfirst := state_first_order s hmu hmu1 hdeg hD
  have hr : (ofState s).r ^ 2 ≤ (1 - mu) ^ 2 := by
    change ‖orderParam s.θ 1‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (orderParam s.θ 1)]
  exact (ofState s).quartic (by linarith) (by linarith) (ofState_degree s hdeg)
    hr (norm_nonneg _) (ofState_second s)

/-- Linear order bound of Lemma order. -/
theorem state_order [Nonempty V] (s : Far.St V) {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1)
    (hdeg : ∀ u, mu * Fintype.card V ≤ ∑ v, s.A u v) (hD : 0 < D4 s.θ) :
    2 * ‖orderParam s.θ 1‖ ^ 2 + (2 - 12 * (1 - mu) ^ 2) * ‖orderParam s.θ 2‖ ^ 2 ≤
      16 * (1 - mu) ^ 2 - 1 := by
  have hf := state_first_order s hmu hmu1 hdeg hD
  apply order_linear_of_quartic (by linarith : 0 ≤ 1 - mu) (sq_nonneg _)
    (by nlinarith [norm_nonneg (orderParam s.θ 1)]) (norm_nonneg _)
  exact state_quartic s hmu hmu1 hdeg hD

/-- The required first-order graph cap, including normalized self-loop degree conversion. -/
theorem first_order (G : SimpleGraph V) [DecidableRel G.Adj] {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) (hG : ConnectivityGE G mu)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ) :
    ‖orderParam θ 1‖ ^ 2 ≤ (1 - mu) ^ 2 := by
  rcases isEmpty_or_nonempty V with hv | hv
  · simpa [orderParam] using sq_nonneg (1 - mu)
  have hf := state_first_order (Far.stOf G θ hθ) hmu hmu1
    (Far.stOf_deg G θ hθ hmu1 hG) hD
  change ‖orderParam θ 1‖ ≤ 1 - mu at hf
  nlinarith [norm_nonneg (orderParam θ 1)]

/-- Quartic graph cap, with all analytic hypotheses discharged. -/
theorem quartic (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) (hG : ConnectivityGE G mu)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ) :
    (1 - 2 * ‖orderParam θ 1‖ ^ 2 + ‖orderParam θ 2‖ ^ 2) ^ 2 ≤
      16 * (1 - mu) ^ 2 - 8 * ‖orderParam θ 1‖ ^ 2 * (1 - ‖orderParam θ 2‖) :=
  state_quartic (Far.stOf G θ hθ) hmu hmu1 (Far.stOf_deg G θ hθ hmu1 hG) hD

/-- Linear graph order bound, with all analytic hypotheses discharged. -/
theorem order (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {mu : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) (hG : ConnectivityGE G mu)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ) :
    2 * ‖orderParam θ 1‖ ^ 2 + (2 - 12 * (1 - mu) ^ 2) * ‖orderParam θ 2‖ ^ 2 ≤
      16 * (1 - mu) ^ 2 - 1 :=
  state_order (Far.stOf G θ hθ) hmu hmu1 (Far.stOf_deg G θ hθ hmu1 hG) hD

/-- A rational cap derived from the linear order bound; suitable for exact certificates. -/
theorem second_order_of_rational (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {mu h : ℝ} (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) (hG : ConnectivityGE G mu)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ)
    (hA : 0 < 2 - 12 * (1 - mu) ^ 2) (hh : 0 ≤ h)
    (hcap : 16 * (1 - mu) ^ 2 - 1 ≤ (2 - 12 * (1 - mu) ^ 2) * h ^ 2) :
    ‖orderParam θ 2‖ ≤ h := by
  have ho := order G hmu hmu1 hG θ hθ hD
  have hs : ‖orderParam θ 2‖ ^ 2 ≤ h ^ 2 := by
    have hmul : (2 - 12 * (1 - mu) ^ 2) * ‖orderParam θ 2‖ ^ 2 ≤
        (2 - 12 * (1 - mu) ^ 2) * h ^ 2 := by
      nlinarith only [ho, hcap, sq_nonneg ‖orderParam θ 1‖]
    exact (mul_le_mul_iff_right₀ hA).mp hmul
  nlinarith [norm_nonneg (orderParam θ 2)]

/-- Exact rho2 cap used by the 0.722 far relaxation. -/
theorem second_order_722 (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hG : ConnectivityGE G (361 / 500)) (θ : V → ℝ)
    (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ) : ‖orderParam θ 2‖ ≤ 47 / 100 := by
  apply second_order_of_rational G (mu := 361 / 500) (by norm_num) (by norm_num) hG θ hθ hD
    <;> norm_num

/-- Exact rho2 cap used by the v18 0.717 far relaxation. -/
theorem second_order_717 (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hG : ConnectivityGE G (717 / 1000)) (θ : V → ℝ)
    (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ) : ‖orderParam θ 2‖ ≤ 521 / 1000 := by
  apply second_order_of_rational G (mu := 717 / 1000) (by norm_num) (by norm_num) hG θ hθ hD
    <;> norm_num

/-- The weakened quartic row used by the far certificates, with any valid rho2 cap. -/
theorem quartic_row (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {mu h : ℝ}
    (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) (hG : ConnectivityGE G mu)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (hD : 0 < D4 θ)
    (hy : ‖orderParam θ 2‖ ≤ h) :
    0 ≤ 16 * (1 - mu) ^ 2 - (1 - 2 * ‖orderParam θ 1‖ ^ 2 + ‖orderParam θ 2‖ ^ 2) ^ 2 -
      8 * (1 - h) * ‖orderParam θ 1‖ ^ 2 := by
  have hq := quartic G hmu hmu1 hG θ hθ hD
  have hp := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg ‖orderParam θ 1‖)
  nlinarith only [hq, hp]

end Kuramoto.P2.Caps
