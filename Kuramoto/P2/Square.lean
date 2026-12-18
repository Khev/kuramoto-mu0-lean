import Kuramoto.Far.Band

/-!
# States on one square (`D4 = 0`)

If all phase differences of a local minimum are multiples of `π/2`, then linked vertices have equal
phases (Lepsveridze–Zhang; the paper's Lemma "quarter").  In a graph of connectivity `μ > 1/2`
the state is then synchronous.
-/

open Finset

namespace Kuramoto.P2

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

section square
variable {θ : V → ℝ}

lemma cs_cases {x : ℝ} (h : Real.sin x * Real.cos x = 0) :
    (Real.cos x = 1 ∧ Real.sin x = 0) ∨ (Real.cos x = -1 ∧ Real.sin x = 0) ∨
    (Real.cos x = 0 ∧ Real.sin x = 1) ∨ (Real.cos x = 0 ∧ Real.sin x = -1) := by
  have h1 := Real.sin_sq_add_cos_sq x
  rcases mul_eq_zero.mp h with h0 | h0
  · rw [h0] at h1
    have : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact Or.inl ⟨by linarith, h0⟩
    · exact Or.inr (Or.inl ⟨by linarith, h0⟩)
  · rw [h0] at h1
    have : (Real.sin x - 1) * (Real.sin x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h0, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, by linarith⟩))

lemma cos_diff (a b c : ℝ) : Real.cos (a - b)
    = Real.cos (a - c) * Real.cos (b - c) + Real.sin (a - c) * Real.sin (b - c) := by
  rw [← Real.cos_sub]; congr 1; ring

lemma sin_diff (a b c : ℝ) : Real.sin (a - b)
    = Real.sin (a - c) * Real.cos (b - c) - Real.cos (a - c) * Real.sin (b - c) := by
  rw [← Real.sin_sub]; congr 1; ring

/-- no links between opposite corners -/
lemma no_opposite (h : IsLocalMin (potential G) θ)
    (hsq : ∀ u v, Real.sin (θ u - θ v) * Real.cos (θ u - θ v) = 0) {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) : Real.cos (θ v₀ - θ u₀) ≠ -1 := by
  classical
  intro hopp
  set c := θ u₀ with hc
  set η : V → ℝ := fun u => if Real.cos (θ u - c) = 1 then 1 else 0 with hη
  have h1 := hessForm_nonneg G h η
  have key : ∀ u v, (if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0) ≤ 0 := by
    intro u v
    split_ifs with huv
    · rw [cos_diff (θ u) (θ v) c]
      simp only [hη]
      rcases cs_cases (hsq u u₀) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases cs_cases (hsq v u₀) with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [← hc] at a b a' b' <;> rw [a, b, a', b'] <;> norm_num
    · exact le_rfl
  have hu : Real.cos (θ u₀ - c) = 1 := by rw [hc, sub_self, Real.cos_zero]
  have hsum : ∑ u, ∑ v, (if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0) < 0 := by
    refine sum_neg' (fun u _ => sum_nonpos fun v _ => key u v) ⟨u₀, mem_univ _, ?_⟩
    refine sum_neg' (fun v _ => key u₀ v) ⟨v₀, mem_univ _, ?_⟩
    rw [if_pos hadj, ← hc, ← neg_sub, Real.cos_neg, hopp]
    simp only [hη, hu, hopp]
    norm_num
  unfold hessForm at h1
  linarith

/-- no links between neighbouring corners (one orientation) -/
lemma no_quarter (h : IsLocalMin (potential G) θ)
    (hsq : ∀ u v, Real.sin (θ u - θ v) * Real.cos (θ u - θ v) = 0) {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) : Real.sin (θ v₀ - θ u₀) ≠ 1 := by
  classical
  intro hq
  set c := θ u₀ with hc
  set η : V → ℝ := fun u => if Real.cos (θ u - c) = 1 then 1 else
    if Real.sin (θ u - c) = 1 then -1 else 0 with hη
  set p : V → V → ℝ := fun u v => if G.Adj u v then (if η u * η v = -1 then 1 else 0) else 0 with hp
  have hcos : Real.cos (θ v₀ - c) = 0 := by
    have := hsq v₀ u₀
    rw [← hc, hq] at this; linarith
  have hu : Real.cos (θ u₀ - c) = 1 := by rw [hc, sub_self, Real.cos_zero]
  have hp0 : ∀ u v, 0 ≤ p u v := fun u v => by simp only [hp]; split_ifs <;> norm_num
  have hpos : 0 < ∑ u, ∑ v, p u v := by
    refine sum_pos' (fun u _ => sum_nonneg fun v _ => hp0 u v) ⟨u₀, mem_univ _, ?_⟩
    refine sum_pos' (fun v _ => hp0 u₀ v) ⟨v₀, mem_univ _, ?_⟩
    simp only [hp, hadj, if_true, hη, hu, hcos, hq]
    norm_num
  -- the energy along the line
  have hF : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0) = 0 := by
    have e1 : ∀ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) else 0) = 0 := by
      intro u
      have := field_eq_zero G h u
      unfold field at this
      calc
        _ = -(∑ v, if G.Adj u v then Real.sin (θ v - θ u) else 0) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun v _ => ?_
          split_ifs
          · rw [← Real.sin_neg, neg_sub]
          · simp
        _ = 0 := by rw [this, neg_zero]
    have e2 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      have : ∀ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
          = (if G.Adj u v then Real.sin (θ u - θ v) else 0) * η u := fun v => by
        split_ifs <;> simp
      rw [sum_congr rfl fun v _ => this v, ← sum_mul, e1, zero_mul]
    have e3 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) = 0 := by
      calc
        _ = -(∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * η u else 0) := by
          rw [sum_comm, ← sum_neg_distrib]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun v _ => ?_
          simp only [G.adj_comm v u]
          split_ifs
          · rw [← neg_sub (θ u) (θ v), Real.sin_neg]; ring
          · simp
        _ = 0 := by rw [e2, neg_zero]
    calc _ = ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
          - ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ = 0 := by rw [e2, e3, sub_zero]
  have hterm : ∀ (t : ℝ) (u v : V),
      (if G.Adj u v then 1 - Real.cos ((θ u + t * η u) - (θ v + t * η v)) else 0)
      = (if G.Adj u v then 1 - Real.cos (θ u - θ v) else 0)
        + Real.sin t * (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0)
        + (2 * Real.sin t - Real.sin (2 * t)) * p u v := by
    intro t u v
    by_cases huv : G.Adj u v
    · have hno := no_opposite G h hsq huv
      rw [cos_diff (θ v) (θ u) c] at hno
      have e : (θ u + t * η u) - (θ v + t * η v) = (θ u - θ v) + t * (η u - η v) := by ring
      simp only [hp, huv, if_true]
      rw [e, Real.cos_add, cos_diff (θ u) (θ v) c, sin_diff (θ u) (θ v) c]
      revert hno
      simp only [hη]
      rcases cs_cases (hsq u u₀) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases cs_cases (hsq v u₀) with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [← hc] at a b a' b' <;> rw [a, b, a', b'] <;> norm_num
      all_goals try ring_nf
    · simp [hp, huv]
  have hline : ∀ t : ℝ, potential G (fun u => θ u + t * η u)
      = potential G θ + (2 * Real.sin t - Real.sin (2 * t)) * ((1 / 2) * ∑ u, ∑ v, p u v) := by
    intro t
    have e : ∑ u, ∑ v, (if G.Adj u v then 1 - Real.cos ((θ u + t * η u) - (θ v + t * η v)) else 0)
        = ∑ u, ∑ v, (if G.Adj u v then 1 - Real.cos (θ u - θ v) else 0)
          + (2 * Real.sin t - Real.sin (2 * t)) * ∑ u, ∑ v, p u v := by
      simp only [hterm t, sum_add_distrib, ← mul_sum, hF]
      ring
    unfold potential
    rw [e]; ring
  have hmin := line_isLocalMin G h η
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ 2 * Real.sin t - Real.sin (2 * t) := by
    filter_upwards [hmin] with t ht
    rw [hline t, hline 0] at ht
    simp only [Real.sin_zero, mul_zero, sub_zero, zero_mul, add_zero] at ht
    by_contra hneg
    push Not at hneg
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set t : ℝ := -(min ε 1) / 2 with ht
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hme : min ε 1 ≤ ε := min_le_left _ _
  have h2 := hball (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_neg (by rw [ht]; linarith), ht]; linarith)
  have hs : Real.sin t < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by rw [ht]; linarith)
    (by rw [ht]; linarith [Real.pi_gt_three])
  have hcl : Real.cos t < 1 := by
    have := Real.sin_sq_add_cos_sq t
    nlinarith [Real.cos_le_one t, mul_pos_of_neg_of_neg hs hs]
  rw [Real.sin_two_mul] at h2
  nlinarith

/-- **Lemma "quarter".** In a local minimum whose phase differences are multiples of `π/2`, linked
vertices have equal phases modulo `2π`. -/
theorem square_links (h : IsLocalMin (potential G) θ)
    (hsq : ∀ u v, Real.sin (θ u - θ v) * Real.cos (θ u - θ v) = 0) {u v : V}
    (hadj : G.Adj u v) : Real.cos (θ u - θ v) = 1 := by
  have h1 := no_opposite G h hsq hadj.symm
  have h2 := no_quarter G h hsq hadj.symm
  have h3 := no_quarter G h hsq hadj
  rw [← neg_sub, Real.sin_neg] at h3
  rcases cs_cases (hsq u v) with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · exact a
  · exact absurd a h1
  · exact absurd a h2
  · exact absurd (by rw [a]; norm_num) h3

end square

end Kuramoto.P2
