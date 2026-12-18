import Kuramoto.Far.Band
import Kuramoto.Far.CapR1Cert

/-!
# A cap on the first order parameter in the whole far region

`R1_lt`: in a graph of connectivity at least `0.6929`, a local minimum of the Kuramoto potential with
`D4 ≥ 0.2` has `|ρ_1|² < 1/50`.
-/

open Finset

namespace Kuramoto.Far

variable {V : Type} [Fintype V]

lemma orderParam_sq_le_one [Nonempty V] (θ : V → ℝ) (k : ℤ) : ‖orderParam θ k‖ ^ 2 ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) ?_
  unfold orderParam
  rw [norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (by positivity)
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl]

/-- The checker's conclusion, for local minima on graphs. -/
theorem exclude [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hyps : List (Int × Int × Nat)) (items : List Item) (hc : check 6929 10000 hyps items = true)
    (hh : ∀ r : ℤ → ℝ, (∀ k, r k = ‖orderParam θ k‖ ^ 2) → (∀ k, 0 ≤ r k) → (∀ k, r k ≤ 1) →
      ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * r ((h.2.2 : ℤ) - 32)) : False := by
  refine check_sound (stOf G θ hθ) (by norm_num) hyps items hc (fun u => ?_) fun h hm => ?_
  · have := stOf_deg G θ hθ (μ := 0.6929) (by norm_num) hG u
    norm_num at this ⊢
    exact this
  · rw [R_eq, stOf_rho]
    exact hh (fun k => ‖orderParam θ k‖ ^ 2) (fun _ => rfl) (fun k => by positivity)
      (orderParam_sq_le_one θ) h hm

/-- **Cap on the first harmonic.** -/
theorem R1_lt (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ConnectivityGE G 0.6929)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (h4 : 0.2 ≤ D4 θ) :
    ‖orderParam θ 1‖ ^ 2 < 1 / 50 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [orderParam]
  by_contra h
  push Not at h
  refine exclude G hG θ hθ CapR1Cert.hyps CapR1Cert.items CapR1Cert.ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h4
  rw [← hr] at h h4
  simp only [CapR1Cert.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 2, r1 1, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5]

end Kuramoto.Far
