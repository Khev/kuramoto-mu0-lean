import Kuramoto.Defs

/-!
# Second-derivative test modulo rotations

A strictly stable fixed point is a local minimum of the potential.
-/

open Finset

namespace Kuramoto

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma hessForm_smul (θ η : V → ℝ) (c : ℝ) :
    hessForm G θ (fun u => c * η u) = c ^ 2 * hessForm G θ η := by
  unfold hessForm
  rw [mul_left_comm]
  congr 1
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma hessForm_sub_const (θ η : V → ℝ) (c : ℝ) :
    hessForm G θ (fun u => η u - c) = hessForm G θ η := by
  unfold hessForm; simp only [sub_sub_sub_cancel_right]

lemma potential_sub_const (θ : V → ℝ) (c : ℝ) :
    potential G (fun u => θ u - c) = potential G θ := by
  unfold potential; simp only [sub_sub_sub_cancel_right]

lemma continuous_hessForm (θ : V → ℝ) : Continuous (hessForm G θ) := by
  unfold hessForm
  refine continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_)
  split_ifs <;> fun_prop

/-- Coercivity: positivity off rotations gives a quantitative bound (compactness of the sphere). -/
lemma exists_coercive (θ : V → ℝ) (u₀ : V)
    (hpos : ∀ η : V → ℝ, (∃ u v, η u ≠ η v) → 0 < hessForm G θ η) :
    ∃ lam > 0, ∀ η : V → ℝ, η u₀ = 0 → lam * ‖η‖ ^ 2 ≤ hessForm G θ η := by
  classical
  let S : Set (V → ℝ) := Metric.sphere 0 1 ∩ {η | η u₀ = 0}
  have hSc : IsCompact S :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply u₀) continuous_const)
  have hSpos : ∀ η ∈ S, 0 < hessForm G θ η := by
    rintro η ⟨h1, h2⟩
    refine hpos η ?_
    by_contra hne
    push Not at hne
    have : η = 0 := by
      funext v; rw [hne v u₀]; exact h2
    simp [this] at h1
  have key : ∃ lam > 0, ∀ η ∈ S, lam ≤ hessForm G θ η := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn hne (continuous_hessForm G θ).continuousOn
      exact ⟨_, hSpos x hx, fun η hη => hmin hη⟩
  obtain ⟨lam, hlam, hle⟩ := key
  refine ⟨lam, hlam, fun η hη => ?_⟩
  by_cases h0 : η = 0
  · subst h0; simp [hessForm]
  · have hn : 0 < ‖η‖ := norm_pos_iff.2 h0
    have hmem : (fun u => ‖η‖⁻¹ * η u) ∈ S := by
      refine ⟨?_, by simp [hη]⟩
      have : (fun u => ‖η‖⁻¹ * η u) = ‖η‖⁻¹ • η := by funext u; simp
      rw [this, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have := hle _ hmem
    rw [hessForm_smul] at this
    calc lam * ‖η‖ ^ 2 ≤ ((‖η‖⁻¹) ^ 2 * hessForm G θ η) * ‖η‖ ^ 2 := by gcongr
      _ = hessForm G θ η := by field_simp

/-- Pointwise Taylor bound for one link. -/
lemma cos_link_bound (D δ : ℝ) (h : |δ| ≤ 1) :
    Real.cos D * δ ^ 2 / 2 - |δ| ^ 3 ≤
      (1 - Real.cos (D + δ)) - (1 - Real.cos D) - Real.sin D * δ := by
  have hc := Real.cos_bound h
  have hs := Real.sin_bound h
  have h4 : |δ| ^ 4 ≤ |δ| ^ 3 := by
    calc |δ| ^ 4 = |δ| ^ 3 * |δ| := by ring
      _ ≤ |δ| ^ 3 * 1 := by gcongr
      _ = |δ| ^ 3 := mul_one _
  have h3 : 0 ≤ |δ| ^ 3 := by positivity
  set a := Real.cos δ - (1 - δ ^ 2 / 2) with ha
  set b := Real.sin δ - (δ - δ ^ 3 / 6) with hb
  have hca : |Real.cos D * a| ≤ |δ| ^ 3 * (5 / 96) := by
    rw [abs_mul]
    calc _ ≤ 1 * |a| := by gcongr; exact Real.abs_cos_le_one D
      _ ≤ _ := by rw [one_mul]; nlinarith
  have hsb : |Real.sin D * b| ≤ |δ| ^ 3 * (5 / 96) := by
    rw [abs_mul]
    have h5 : |δ| ^ 5 ≤ |δ| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) h (by norm_num)
    calc _ ≤ 1 * |b| := by gcongr; exact Real.abs_sin_le_one D
      _ ≤ _ := by rw [one_mul]; linarith
  have hsd : |Real.sin D * δ ^ 3| ≤ |δ| ^ 3 := by
    rw [abs_mul, abs_pow]
    calc _ ≤ 1 * |δ| ^ 3 := by gcongr; exact Real.abs_sin_le_one D
      _ = _ := one_mul _
  have e : (1 - Real.cos (D + δ)) - (1 - Real.cos D) - Real.sin D * δ
      = Real.cos D * δ ^ 2 / 2 - Real.cos D * a + Real.sin D * b - Real.sin D * δ ^ 3 / 6 := by
    rw [Real.cos_add, ha, hb]; ring
  rw [e]
  have := abs_le.1 hca
  have := abs_le.1 hsb
  have := abs_le.1 hsd
  linarith [this.1, this.2]

/-- Summation by parts: with a vanishing field the first-order term drops out. -/
lemma first_order_zero (θ η : V → ℝ) (hF : ∀ u, field G θ u = 0) :
    ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0) = 0 := by
  have h1 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    have := hF u
    unfold field at this
    calc _ = ∑ v, -η u * (if G.Adj u v then Real.sin (θ v - θ u) else 0) := by
          refine sum_congr rfl fun v _ => ?_
          split_ifs
          · rw [← neg_sub (θ v), Real.sin_neg]; ring
          · simp
      _ = 0 := by rw [← mul_sum, this, mul_zero]
  have h2 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    have := hF u
    unfold field at this
    calc _ = ∑ v, η u * (if G.Adj u v then Real.sin (θ v - θ u) else 0) := by
          refine sum_congr rfl fun v _ => ?_
          simp only [G.adj_comm v u]
          split_ifs
          · ring
          · simp
      _ = 0 := by rw [← mul_sum, this, mul_zero]
  calc _ = ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
        - ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) := by
        simp only [← sum_sub_distrib]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ = 0 := by rw [h1, h2, sub_zero]

/-- A strictly stable fixed point is a local minimum of the potential. -/
theorem IsStrictlyStable.isLocalMin {θ : V → ℝ} (h : IsStrictlyStable G θ) :
    IsLocalMin (potential G) θ := by
  classical
  obtain ⟨hF, hpos⟩ := h
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u₀⟩⟩
  · exact Filter.Eventually.of_forall fun x => le_of_eq (by simp [potential])
  obtain ⟨lam, hlam, hco⟩ := exists_coercive G θ u₀ hpos
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 < N := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u₀⟩
    rw [hN]; exact_mod_cast this
  -- the increment bound for η with η u₀ = 0 and small norm
  have inc : ∀ η : V → ℝ, η u₀ = 0 → ‖η‖ ≤ 1 / 2 → ‖η‖ ≤ lam / (8 * N ^ 2) →
      potential G θ ≤ potential G (fun u => θ u + η u) := by
    intro η h0 hhalf hsmall
    have hd : ∀ u v, |η u - η v| ≤ 2 * ‖η‖ := fun u v => by
      have h1 := norm_le_pi_norm η u
      have h2 := norm_le_pi_norm η v
      rw [Real.norm_eq_abs] at h1 h2
      calc |η u - η v| ≤ |η u| + |η v| := abs_sub _ _
        _ ≤ _ := by linarith
    have hsum : ∑ u, ∑ v, ((if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0) / 2
          - 8 * ‖η‖ ^ 3) ≤
        ∑ u, ∑ v, ((if G.Adj u v then 1 - Real.cos ((θ u + η u) - (θ v + η v)) else 0)
          - (if G.Adj u v then 1 - Real.cos (θ u - θ v) else 0)
          - (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0)) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      have hp : 0 ≤ ‖η‖ ^ 3 := by positivity
      split_ifs
      · have hb := cos_link_bound (θ u - θ v) (η u - η v) (by linarith [hd u v])
        have hcube : |η u - η v| ^ 3 ≤ 8 * ‖η‖ ^ 3 := by
          calc |η u - η v| ^ 3 ≤ (2 * ‖η‖) ^ 3 := by gcongr; exact hd u v
            _ = _ := by ring
        rw [show (θ u + η u) - (θ v + η v) = (θ u - θ v) + (η u - η v) by ring]
        linarith
      · linarith
    simp only [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, ← hN,
      first_order_zero G θ η hF] at hsum
    have hc := hco η h0
    unfold hessForm at hc
    unfold potential
    have hlast : 8 * N ^ 2 * ‖η‖ ^ 3 ≤ lam * ‖η‖ ^ 2 := by
      have : 8 * N ^ 2 * ‖η‖ ≤ lam := by
        rw [le_div_iff₀ (by positivity)] at hsmall; linarith
      calc 8 * N ^ 2 * ‖η‖ ^ 3 = (8 * N ^ 2 * ‖η‖) * ‖η‖ ^ 2 := by ring
        _ ≤ lam * ‖η‖ ^ 2 := by gcongr
    nlinarith
  -- conclude
  set ε : ℝ := min (1 / 2) (lam / (8 * N ^ 2)) with hε
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  refine Metric.eventually_nhds_iff.2 ⟨ε / 2, by positivity, fun y hy => ?_⟩
  set η : V → ℝ := fun u => (y u - θ u) - (y u₀ - θ u₀) with hη
  have hyn : ‖y - θ‖ < ε / 2 := by rwa [← dist_eq_norm]
  have hηn : ‖η‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hεpos.le).2 fun u => ?_
    have h1 := norm_le_pi_norm (y - θ) u
    have h2 := norm_le_pi_norm (y - θ) u₀
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h1 h2
    rw [Real.norm_eq_abs]
    calc |η u| ≤ |y u - θ u| + |y u₀ - θ u₀| := abs_sub _ _
      _ ≤ ε := by linarith
  have := inc η (by simp [hη]) (hηn.trans (min_le_left _ _)) (hηn.trans (min_le_right _ _))
  refine this.trans (le_of_eq ?_)
  rw [← potential_sub_const G y (y u₀ - θ u₀)]
  congr 1
  funext u
  simp only [hη]; ring

end Kuramoto
