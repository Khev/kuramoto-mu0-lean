import Kuramoto.Sanity
import Kuramoto.Far.Sound
import Kuramoto.Far.LeafA
import Kuramoto.Far.LeafB

/-!
# One far band, end to end

`far_band`: let `G` be a finite simple graph of connectivity at least `0.6929` and `θ` any local
minimum of the Kuramoto potential.  Then the fourth-harmonic defect `D4 θ = 1 - |ρ_4|²` is not in
`[0.7, 0.784]`.
-/

open Finset ComplexConjugate

namespace Kuramoto

variable {V : Type} [Fintype V]

/-- The `k`-th order parameter `ρ_k = (1/n) Σ_u e^{ikθ_u}`. -/
noncomputable def orderParam (θ : V → ℝ) (k : ℤ) : ℂ :=
  (∑ u, Complex.exp (((k : ℝ) * θ u : ℝ) * Complex.I)) / (Fintype.card V : ℂ)

/-- `D4 = 1 - |ρ_4|²`. -/
noncomputable def D4 (θ : V → ℝ) : ℝ := 1 - ‖orderParam θ 4‖ ^ 2

/-! ### First and second order conditions at a local minimum -/

section localmin
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma hasDerivAt_line (θ η : V → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => potential G (fun u => θ u + t * η u))
      (-∑ u, field G (fun u => θ u + t₀ * η u) u * η u) t₀ := by
  have h := hasDerivAt_potential G (fun u => θ u + t₀ * η u) η
  have h2 : HasDerivAt (fun t : ℝ => potential G (fun u => θ u + t₀ * η u + (t - t₀) * η u))
      (-∑ u, field G (fun u => θ u + t₀ * η u) u * η u) t₀ :=
    HasDerivAt.comp_sub_const (f := fun t : ℝ => potential G (fun u => θ u + t₀ * η u + t * η u))
      t₀ t₀ (by rw [sub_self]; exact h)
  convert h2 using 3
  funext u; ring

lemma line_isLocalMin {θ : V → ℝ} (h : IsLocalMin (potential G) θ) (η : V → ℝ) :
    IsLocalMin (fun t : ℝ => potential G (fun u => θ u + t * η u)) 0 := by
  have hc : Continuous fun t : ℝ => (fun u => θ u + t * η u : V → ℝ) := by fun_prop
  have h' : IsLocalMin (potential G) ((fun t : ℝ => (fun u => θ u + t * η u : V → ℝ)) 0) := by
    simpa using h
  change IsLocalMin (potential G ∘ fun t : ℝ => (fun u => θ u + t * η u : V → ℝ)) 0
  exact h'.comp_continuous hc.continuousAt

lemma field_eq_zero {θ : V → ℝ} (h : IsLocalMin (potential G) θ) (u : V) : field G θ u = 0 := by
  classical
  have h0 := (line_isLocalMin G h (Pi.single u 1)).hasDerivAt_eq_zero
    (hasDerivAt_potential G θ (Pi.single u 1))
  simpa [Pi.single_apply] using h0

lemma hessForm_nonneg {θ : V → ℝ} (h : IsLocalMin (potential G) θ) (η : V → ℝ) :
    0 ≤ hessForm G θ η := by
  by_contra hneg
  push Not at hneg
  set f : ℝ → ℝ := fun t => potential G (fun u => θ u + t * η u) with hf
  have hd : deriv f = fun t => -∑ u, field G (fun u => θ u + t * η u) u * η u := by
    funext t; exact (hasDerivAt_line G θ η t).deriv
  have hdd : deriv (deriv f) 0 = hessForm G θ η := by
    rw [hd]; exact (hasDerivAt_field_line G θ η).deriv
  have hmin := line_isLocalMin G h η
  have hd0 : deriv f 0 = 0 := hmin.deriv_eq_zero
  have hcont : ContinuousAt f 0 := (hasDerivAt_line G θ η 0).continuousAt
  have hmax : IsLocalMax f 0 := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg) hd0 hcont
  -- both a local minimum and a local maximum: locally constant, so the second derivative vanishes
  have hconst : f =ᶠ[nhds 0] fun _ => f 0 := by
    filter_upwards [hmin, hmax] with t h1 h2 using le_antisymm h2 h1
  have h1 : deriv f =ᶠ[nhds 0] deriv (fun _ : ℝ => f 0) := hconst.deriv
  have h2 := h1.deriv_eq
  simp only [deriv_const', deriv_const] at h2
  rw [hdd] at h2
  exact hneg.ne h2

end localmin

/-! ### The state of a local minimum -/

namespace Far

open Classical in
/-- The state data of a local minimum; loops are added to the graph. -/
noncomputable def stOf (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (h : IsLocalMin (potential G) θ) : St V where
  θ := θ
  A := fun u v => if u = v then 1 else if G.Adj u v then 1 else 0
  symm := fun u v => by simp only [eq_comm, G.adj_comm]
  nonneg := fun u v => by split_ifs <;> norm_num
  le_one := fun u v => by split_ifs <;> norm_num
  torque := fun u => by
    refine Eq.trans ?_ (field_eq_zero G h u)
    unfold field
    refine sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  hess := fun η => by
    have := hessForm_nonneg G h η
    have e : ∑ u, ∑ v, (if u = v then (1 : ℝ) else if G.Adj u v then 1 else 0)
        * Real.cos (θ u - θ v) * (η u - η v) ^ 2 = 2 * hessForm G θ η := by
      unfold hessForm
      rw [← mul_assoc]
      norm_num
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [e]; linarith

lemma stOf_rho (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (h : IsLocalMin (potential G) θ) (k : ℤ) : (stOf G θ h).rho k = orderParam θ k := rfl

lemma stOf_deg (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (h : IsLocalMin (potential G) θ) {μ : ℝ} (hμ : μ ≤ 1) (hG : ConnectivityGE G μ) (u : V) :
    μ * Fintype.card V ≤ ∑ v, (stOf G θ h).A u v := by
  classical
  have e : ∑ v, (stOf G θ h).A u v = 1 + G.degree u := by
    have : ∀ v, (stOf G θ h).A u v = (if u = v then (1 : ℝ) else 0) + if G.Adj u v then 1 else 0 := by
      intro v
      by_cases huv : u = v
      · subst huv; simp [stOf]
      · simp [stOf, huv]
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_ite_eq, sum_boole]
    simp only [mem_univ, ite_true]
    rw [← G.card_neighborFinset_eq_degree u, G.neighborFinset_eq_filter]
  rw [e]
  have h1 : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
  unfold ConnectivityGE at hG
  linarith

lemma R_eq (s : St V) (i : ℕ) : R s i = ‖s.rho ((i : ℤ) - 32)‖ ^ 2 := by
  unfold R
  rw [← s.conj_rho, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma R_nonneg (s : St V) (i : ℕ) : 0 ≤ R s i := by rw [R_eq]; positivity

lemma R_le_one [Nonempty V] (s : St V) (i : ℕ) : R s i ≤ 1 := by
  rw [R_eq]; exact pow_le_one₀ (norm_nonneg _) (s.norm_rho_le _)

/-- **One far band.**  In a graph of connectivity at least `0.6929` no local minimum of the Kuramoto
potential has `D4` in `[0.7, 0.784]`. -/
theorem far_band (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ConnectivityGE G 0.6929)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) : ¬ (0.7 ≤ D4 θ ∧ D4 θ ≤ 0.784) := by
  rintro ⟨h1, h2⟩
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp only [D4, orderParam, univ_eq_empty, sum_empty, zero_div, norm_zero] at h2
    norm_num at h2
  set s := stOf G θ hθ with hs
  have h4 : R s 36 = ‖orderParam θ 4‖ ^ 2 := by rw [R_eq]; norm_num [hs, stOf_rho]
  unfold D4 at h1 h2
  rw [← h4] at h1 h2
  have hd : ∀ u, (((6929 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ)) * Fintype.card V ≤ ∑ v, s.A u v := by
    intro u
    have := stOf_deg G θ hθ (μ := 0.6929) (by norm_num) hG u
    norm_num at this ⊢
    exact this
  have r0 := R_nonneg s
  have r1 := R_le_one s
  rcases le_total (R s 33) (1 / 20) with h | h
  · refine check_sound s (by norm_num) LeafA.hyps LeafA.items LeafA.ok hd ?_
    intro x hx
    simp only [LeafA.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (push_cast; linarith [r0 33, r1 33, r0 34, r1 34, r0 35, r1 35, r0 37, r1 37, r0 38, r1 38, r0 39, r1 39])
  · refine check_sound s (by norm_num) LeafB.hyps LeafB.items LeafB.ok hd ?_
    intro x hx
    simp only [LeafB.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (push_cast; linarith [r0 33, r1 33, r0 34, r1 34, r0 35, r1 35, r0 37, r1 37])

end Far

end Kuramoto
