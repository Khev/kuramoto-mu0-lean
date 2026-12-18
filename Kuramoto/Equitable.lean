import Kuramoto.LocalMin

/-!
# Cluster states on graphs with an equitable partition

`cl : V → C` assigns vertices to clusters. If every vertex of cluster `c` has exactly `N c d`
neighbours in each other cluster `d`, and clusters are internally complete, then the Hessian splits
into the cluster modes (a form on `C → ℝ`) and the modes with zero sum on every cluster. The latter
are controlled by a crude bound as soon as all link cosines are `≥ -ε` with `ε n < n_c`.
-/

open Finset

namespace Kuramoto

section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]

/-- Sum over vertices of a cluster function times a function with zero sum on clusters. -/
lemma sum_cl_mul_zero (cl : V → C) (g : C → ℝ) (ξ : V → ℝ)
    (hξ : ∀ c, ∑ v with cl v = c, ξ v = 0) : ∑ u, g (cl u) * ξ u = 0 := by
  rw [← sum_fiberwise univ cl]
  refine sum_eq_zero fun c _ => ?_
  calc _ = ∑ u with cl u = c, g c * ξ u := by
        refine sum_congr rfl fun u hu => ?_
        rw [(mem_filter.1 hu).2]
    _ = 0 := by rw [← mul_sum, hξ c, mul_zero]

/-- Sum over vertices of a cluster function. -/
lemma sum_cl (cl : V → C) (n : C → ℕ) (hn : ∀ c, #{v | cl v = c} = n c) (g : C → ℝ) :
    ∑ u, g (cl u) = ∑ c, n c * g c := by
  rw [← sum_fiberwise univ cl]
  refine sum_congr rfl fun c _ => ?_
  calc _ = ∑ u with cl u = c, g c := by
        refine sum_congr rfl fun u hu => ?_
        rw [(mem_filter.1 hu).2]
    _ = _ := by rw [sum_const, hn c, nsmul_eq_mul]

lemma sum_sq_diff_le (ξ : V → ℝ) :
    ∑ u, ∑ v, (ξ u - ξ v) ^ 2 ≤ 2 * (Fintype.card V : ℝ) * ∑ u, ξ u ^ 2 := by
  have : ∑ u, ∑ v, (ξ u - ξ v) ^ 2
      = 2 * (Fintype.card V : ℝ) * ∑ u, ξ u ^ 2 - 2 * (∑ u, ξ u) ^ 2 := by
    calc _ = ∑ u, ∑ v, (ξ u ^ 2 - 2 * (ξ u * ξ v) + ξ v ^ 2) := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = _ := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
            nsmul_eq_mul]
          ring
  rw [this]
  nlinarith [sq_nonneg (∑ u, ξ u)]

lemma sum_same_cluster (cl : V → C) (n : C → ℕ) (hn : ∀ c, #{v | cl v = c} = n c) (ξ : V → ℝ)
    (hξ : ∀ c, ∑ v with cl v = c, ξ v = 0) :
    ∑ u, ∑ v, (if cl u = cl v then (ξ u - ξ v) ^ 2 else 0) = 2 * ∑ u, (n (cl u) : ℝ) * ξ u ^ 2 := by
  have hA : ∑ u, ∑ v, (if cl u = cl v then ξ u ^ 2 else 0) = ∑ u, (n (cl u) : ℝ) * ξ u ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← hn (cl u)]
    congr 3
    ext v; simp [eq_comm]
  have hB : ∑ u, ∑ v, (if cl u = cl v then ξ v ^ 2 else 0) = ∑ u, (n (cl u) : ℝ) * ξ u ^ 2 := by
    rw [sum_comm, ← hA]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [eq_comm]
  have hX : ∑ u, ∑ v, (if cl u = cl v then ξ u * ξ v else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    rw [← sum_filter, ← mul_sum]
    have := hξ (cl u)
    rw [show (univ.filter fun v => cl u = cl v) = univ.filter fun v => cl v = cl u by
      ext v; simp [eq_comm], this, mul_zero]
  calc _ = ∑ u, ∑ v, ((if cl u = cl v then ξ u ^ 2 else 0)
          - 2 * (if cl u = cl v then ξ u * ξ v else 0) + (if cl u = cl v then ξ v ^ 2 else 0)) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hA, hB, hX]
        ring

end

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum over the neighbours of `u` of a cluster function vanishing at the cluster of `u`. -/
lemma sum_adj_cl (cl : V → C) (N : C → C → ℕ)
    (hN : ∀ u d, d ≠ cl u → #{v | cl v = d ∧ G.Adj u v} = N (cl u) d)
    (u : V) (g : C → ℝ) (hg : g (cl u) = 0) :
    ∑ v, (if G.Adj u v then g (cl v) else 0) = ∑ d, N (cl u) d * g d := by
  rw [← sum_fiberwise univ cl]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d = cl u
  · subst hd
    rw [hg, mul_zero]
    refine sum_eq_zero fun v hv => ?_
    rw [(mem_filter.1 hv).2, hg]; simp
  · rw [← hN u d hd]
    calc _ = ∑ v with cl v = d, (if G.Adj u v then g d else 0) := by
          refine sum_congr rfl fun v hv => ?_
          rw [(mem_filter.1 hv).2]
      _ = _ := by rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]

theorem equitable_isStrictlyStable (cl : V → C) (φ : C → ℝ) (n : C → ℕ) (N : C → C → ℕ) (ε : ℝ)
    (hn : ∀ c, #{v | cl v = c} = n c)
    (hN : ∀ u d, d ≠ cl u → #{v | cl v = d ∧ G.Adj u v} = N (cl u) d)
    (hsame : ∀ u v, cl u = cl v → u ≠ v → G.Adj u v)
    (heq : ∀ c, ∑ d, (N c d : ℝ) * Real.sin (φ d - φ c) = 0)
    (hL : ∀ y : C → ℝ, (∃ c d, y c ≠ y d) →
      0 < ∑ c, (n c : ℝ) * ∑ d, (N c d : ℝ) * (Real.cos (φ c - φ d) * (y c - y d) ^ 2))
    (hε : 0 ≤ ε) (hcos : ∀ u v, G.Adj u v → -ε ≤ Real.cos (φ (cl u) - φ (cl v)))
    (hεn : ∀ c, ε * Fintype.card V < n c) :
    IsStrictlyStable G (fun v => φ (cl v)) := by
  classical
  refine ⟨fun u => ?_, fun η hη => ?_⟩
  · unfold field
    rw [sum_adj_cl G cl N hN u (fun d => Real.sin (φ d - φ (cl u))) (by simp)]
    exact heq (cl u)
  · have hnpos : ∀ c, (0 : ℝ) < n c := fun c =>
      lt_of_le_of_lt (by positivity) (hεn c)
    -- decomposition into cluster means and fluctuations
    set y : C → ℝ := fun c => (∑ v with cl v = c, η v) / n c with hy
    set ξ : V → ℝ := fun v => η v - y (cl v) with hξd
    have hξ : ∀ c, ∑ v with cl v = c, ξ v = 0 := fun c => by
      have : ∑ v with cl v = c, ξ v = ∑ v with cl v = c, (η v - y c) := by
        refine sum_congr rfl fun u hu => ?_
        simp only [hξd, (mem_filter.1 hu).2]
      rw [this, sum_sub_distrib, sum_const, hn c, nsmul_eq_mul, hy]
      have := (hnpos c).ne'
      field_simp
      ring
    have hηξ : ∀ v, η v = y (cl v) + ξ v := fun v => by simp [hξd]
    set w : V → V → ℝ := fun u v =>
      if G.Adj u v then Real.cos (φ (cl u) - φ (cl v)) else 0 with hw
    have hwsymm : ∀ u v, w u v = w v u := fun u v => by
      simp only [hw, G.adj_comm u v, ← neg_sub (φ (cl v)) (φ (cl u)), Real.cos_neg]
    -- cluster part
    have hEy : ∑ u, ∑ v, w u v * (y (cl u) - y (cl v)) ^ 2
        = ∑ c, (n c : ℝ) * ∑ d, (N c d : ℝ) * (Real.cos (φ c - φ d) * (y c - y d) ^ 2) := by
      rw [← sum_cl cl n hn]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_adj_cl G cl N hN u
        (fun d => Real.cos (φ (cl u) - φ d) * (y (cl u) - y d) ^ 2) (by simp)]
      refine sum_congr rfl fun v _ => ?_
      simp only [hw]; split_ifs <;> simp
    -- cross part
    have hcross1 : ∑ u, ∑ v, w u v * (y (cl u) - y (cl v)) * ξ u = 0 := by
      rw [← sum_cl_mul_zero cl
        (fun c => ∑ d, (N c d : ℝ) * (Real.cos (φ c - φ d) * (y c - y d))) ξ hξ]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_adj_cl G cl N hN u
        (fun d => Real.cos (φ (cl u) - φ d) * (y (cl u) - y d)) (by simp), sum_mul]
      refine sum_congr rfl fun v _ => ?_
      simp only [hw]; split_ifs <;> simp
    have hcross2 : ∑ u, ∑ v, w u v * (y (cl u) - y (cl v)) * ξ v = 0 := by
      rw [sum_comm, ← neg_eq_zero, ← hcross1, ← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [hwsymm u v]; ring
    -- fluctuation part
    have hEξ : 2 * ∑ u, ((n (cl u) : ℝ) - ε * Fintype.card V) * ξ u ^ 2
        ≤ ∑ u, ∑ v, w u v * (ξ u - ξ v) ^ 2 := by
      have h1 : ∑ u, ∑ v, ((if cl u = cl v then (ξ u - ξ v) ^ 2 else 0) - ε * (ξ u - ξ v) ^ 2)
          ≤ ∑ u, ∑ v, w u v * (ξ u - ξ v) ^ 2 := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        have hsq := sq_nonneg (ξ u - ξ v)
        by_cases hc : cl u = cl v
        · by_cases huv : u = v
          · subst huv; simp
          · simp only [hw, hsame u v hc huv, hc, ite_true, sub_self, Real.cos_zero, one_mul]
            nlinarith
        · simp only [hw, hc, ite_false]
          split_ifs with ha
          · nlinarith [hcos u v ha]
          · nlinarith
      simp only [sum_sub_distrib, sum_same_cluster cl n hn ξ hξ, ← mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left (sum_sq_diff_le ξ) hε
      simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at h1 h2 ⊢
      linarith
    -- total
    have htot : 2 * hessForm G (fun v => φ (cl v)) η
        = ∑ u, ∑ v, w u v * (y (cl u) - y (cl v)) ^ 2
          + ∑ u, ∑ v, w u v * (ξ u - ξ v) ^ 2 := by
      have : 2 * hessForm G (fun v => φ (cl v)) η
          = ∑ u, ∑ v, (w u v * (y (cl u) - y (cl v)) ^ 2 + w u v * (ξ u - ξ v) ^ 2
            + 2 * (w u v * (y (cl u) - y (cl v)) * ξ u)
            - 2 * (w u v * (y (cl u) - y (cl v)) * ξ v)) := by
        unfold hessForm
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        simp only [hw, hηξ]
        split_ifs <;> ring
      rw [this]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hcross1, hcross2]
      ring
    rw [hEy] at htot
    have hξnn : 0 ≤ 2 * ∑ u, ((n (cl u) : ℝ) - ε * Fintype.card V) * ξ u ^ 2 := by
      refine mul_nonneg (by norm_num) (sum_nonneg fun u _ => ?_)
      exact mul_nonneg (sub_nonneg.2 (hεn _).le) (sq_nonneg _)
    by_cases hyc : ∃ c d, y c ≠ y d
    · linarith [hL y hyc]
    · push Not at hyc
      have hy0 : ∑ c, (n c : ℝ) * ∑ d, (N c d : ℝ) * (Real.cos (φ c - φ d) * (y c - y d) ^ 2) = 0 := by
        refine sum_eq_zero fun c _ => ?_
        rw [sum_eq_zero fun d _ => ?_, mul_zero]
        rw [hyc c d]; simp
      obtain ⟨u, v, huv⟩ := hη
      have hne : ξ u ≠ 0 ∨ ξ v ≠ 0 := by
        by_contra h
        push Not at h
        apply huv
        rw [hηξ u, hηξ v, h.1, h.2, hyc (cl u) (cl v)]
      have hpos : ∃ u, ξ u ≠ 0 := hne.elim (fun h => ⟨u, h⟩) (fun h => ⟨v, h⟩)
      obtain ⟨p, hp⟩ := hpos
      have : 0 < ∑ u, ((n (cl u) : ℝ) - ε * Fintype.card V) * ξ u ^ 2 :=
        sum_pos' (fun u _ => mul_nonneg (sub_nonneg.2 (hεn _).le) (sq_nonneg _))
          ⟨p, mem_univ _, mul_pos (sub_pos.2 (hεn _)) (by positivity)⟩
      linarith

end Kuramoto
