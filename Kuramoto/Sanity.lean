import Kuramoto.Main

/-!
# Sanity checks on the definitions

These lemmas are not needed for the main theorem. They confirm that the definitions in `Defs.lean`
mean what the paper says: the potential is the sum over edges, the field is minus its gradient,
`hessForm` is its second derivative, and `muC` is the infimum of a nonempty set bounded below.
-/

open Finset

namespace Kuramoto

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The potential in the form printed in the paper, `∑_{j<k} A_jk (1 - cos(θ_j - θ_k))`. -/
theorem potential_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) :
    potential G θ = ∑ j, ∑ k with j < k, if G.Adj j k then 1 - Real.cos (θ j - θ k) else 0 := by
  set f : Fin n → Fin n → ℝ := fun j k => if G.Adj j k then 1 - Real.cos (θ j - θ k) else 0 with hf
  have hsymm : ∀ j k, f j k = f k j := fun j k => by
    simp only [hf, G.adj_comm j k, ← neg_sub (θ k) (θ j), Real.cos_neg]
  have hdiag : ∀ j, f j j = 0 := fun j => by simp [hf]
  have hsplit : ∑ j, ∑ k, f j k = ∑ j, ∑ k with j < k, f j k + ∑ j, ∑ k with k < j, f j k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hdiag]
    · simp [h, h.not_gt]
  have hswap : ∑ j, ∑ k with k < j, f j k = ∑ j, ∑ k with j < k, f j k := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hsymm]
  have : potential G θ = 1 / 2 * ∑ j, ∑ k, f j k := rfl
  rw [this, hsplit, hswap]
  simp only [hf]
  ring

/-- Along every line the potential has derivative `-∑_u field_u η_u`: the Kuramoto field is minus the
gradient of the potential. -/
theorem hasDerivAt_potential (θ η : V → ℝ) :
    HasDerivAt (fun t : ℝ => potential G (fun u => θ u + t * η u)) (-∑ u, field G θ u * η u) 0 := by
  have key : HasDerivAt (fun t : ℝ => potential G (fun u => θ u + t * η u))
      ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0) 0 := by
    unfold potential
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ => ?_)
    split_ifs
    · have h : HasDerivAt (fun t : ℝ => (θ u + t * η u) - (θ v + t * η v)) (η u - η v) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (η u)).const_add (θ u)).fun_sub
          (((hasDerivAt_id (0 : ℝ)).mul_const (η v)).const_add (θ v))
      have := (h.cos).const_sub 1
      simpa using this
    · exact hasDerivAt_const _ _
  convert key using 1
  have h1 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * (η u - η v) else 0)
      = ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
        - ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h2 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η u else 0)
      = -∑ u, field G θ u * η u := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold field
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [← neg_sub (θ v), Real.sin_neg]; ring
    · simp
  have h3 : ∑ u, ∑ v, (if G.Adj u v then Real.sin (θ u - θ v) * η v else 0)
      = ∑ u, field G θ u * η u := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    unfold field
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm v u]
    split_ifs <;> simp
  rw [h1, h2, h3]; ring

/-- `hessForm` is the second derivative of the potential along a line. -/
theorem hasDerivAt_field_line (θ η : V → ℝ) :
    HasDerivAt (fun t : ℝ => -∑ u, field G (fun u => θ u + t * η u) u * η u) (hessForm G θ η) 0 := by
  have key : HasDerivAt (fun t : ℝ => -∑ u, field G (fun u => θ u + t * η u) u * η u)
      (-∑ u, (∑ v, if G.Adj u v then Real.cos (θ v - θ u) * (η v - η u) else 0) * η u) 0 := by
    refine HasDerivAt.neg (HasDerivAt.fun_sum fun u _ => HasDerivAt.mul_const ?_ _)
    unfold field
    refine HasDerivAt.fun_sum fun v _ => ?_
    split_ifs
    · have h : HasDerivAt (fun t : ℝ => (θ v + t * η v) - (θ u + t * η u)) (η v - η u) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (η v)).const_add (θ v)).fun_sub
          (((hasDerivAt_id (0 : ℝ)).mul_const (η u)).const_add (θ u))
      simpa using h.sin
    · exact hasDerivAt_const _ _
  convert key using 1
  set g : V → V → ℝ := fun u v => if G.Adj u v then Real.cos (θ u - θ v) else 0 with hg
  have hsymm : ∀ u v, g u v = g v u := fun u v => by
    simp only [hg, G.adj_comm u v, ← neg_sub (θ v) (θ u), Real.cos_neg]
  have e1 : hessForm G θ η = (1 / 2) * ∑ u, ∑ v, g u v * (η u - η v) ^ 2 := by
    unfold hessForm
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [hg]; split_ifs <;> simp
  have e2 : -∑ u, (∑ v, if G.Adj u v then Real.cos (θ v - θ u) * (η v - η u) else 0) * η u
      = ∑ u, ∑ v, g u v * (η u - η v) * η u := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hg, ← neg_sub (θ u) (θ v), Real.cos_neg]
    split_ifs <;> ring
  have e3 : ∑ u, ∑ v, g u v * (η u - η v) * η u = -∑ u, ∑ v, g u v * (η u - η v) * η v := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [hsymm v u]; ring
  have e4 : ∑ u, ∑ v, g u v * (η u - η v) ^ 2
      = ∑ u, ∑ v, g u v * (η u - η v) * η u - ∑ u, ∑ v, g u v * (η u - η v) * η v := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e1, e2, e4]
  linarith

/-- The set defining `muC` is bounded below by `0` (the empty graph on two vertices), so together with
its nonemptiness `muC` is a genuine infimum and not a junk value. -/
theorem bddBelow_forcesSync : BddBelow {μ : ℝ | ForcesSync μ} := by
  refine ⟨0, fun μ hμ => ?_⟩
  by_contra hneg
  push Not at hneg
  have hconn : ConnectivityGE (⊥ : SimpleGraph (Fin 2)) μ := by
    unfold ConnectivityGE
    have : (0 : ℝ) ≤ ((⊥ : SimpleGraph (Fin 2)).minDegree : ℝ) := Nat.cast_nonneg _
    norm_num
    linarith
  have hmin : IsLocalMin (potential (⊥ : SimpleGraph (Fin 2))) ![0, 1] :=
    Filter.Eventually.of_forall fun x => by simp [potential]
  obtain ⟨k, hk⟩ := hμ (Fin 2) ⊥ hconn ![0, 1] hmin 0 1
  simp at hk
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy k 0 with h | h | h
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · subst h; simp at hk
  · have : (0 : ℝ) < k := by exact_mod_cast h
    nlinarith

end Kuramoto
