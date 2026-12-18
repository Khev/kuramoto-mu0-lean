import Mathlib

/-! Exact Bernstein controls, conversion and closed interval subdivision. -/
open Finset
namespace Kuramoto.Kernel.Bernstein

noncomputable def basis (n i : ℕ) (t : ℝ) : ℝ :=
  (n.choose i : ℝ) * t^i * (1-t)^(n-i)
noncomputable def eval (n : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), b i * basis n i t

lemma basis_nonneg (n i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ basis n i t := by
  unfold basis
  have ht0 := ht.1
  have : 0 ≤ 1-t := by linarith [ht.2]
  positivity

lemma partition (n : ℕ) (t : ℝ) : ∑ i ∈ range (n+1), basis n i t = 1 := by
  calc
    _ = (t + (1-t))^n := by
      rw [add_pow]; apply sum_congr rfl; intro i _; unfold basis; ring
    _ = 1 := by simp

lemma eval_lower (n : ℕ) (b : ℕ → ℝ) {r t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hb : ∀ i ≤ n, r ≤ b i) : r ≤ eval n b t := by
  have h := sum_le_sum (s := range (n+1)) (fun i hi =>
    mul_le_mul_of_nonneg_right (hb i (by simpa using hi)) (basis_nonneg n i ht))
  rw [← mul_sum, partition, mul_one] at h
  exact h

lemma eval_nonneg (n : ℕ) (b : ℕ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hb : ∀ i ≤ n, 0 ≤ b i) : 0 ≤ eval n b t :=
  eval_lower n b ht hb

lemma eval_pos (n : ℕ) (b : ℕ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hb : ∀ i ≤ n, 0 < b i) : 0 < eval n b t := by
  have he : ∃ i ∈ range (n+1), 0 < basis n i t := by
    by_contra hn
    push Not at hn
    have hz : ∑ i ∈ range (n+1), basis n i t = 0 :=
      sum_eq_zero fun i hi => le_antisymm (hn i hi) (basis_nonneg n i ht)
    rw [partition] at hz; norm_num at hz
  obtain ⟨i, hi, hpos⟩ := he
  apply sum_pos' (fun j hj => mul_nonneg (hb j (by simpa using hj)).le (basis_nonneg n j ht))
  exact ⟨i, hi, mul_pos (hb i (by simpa using hi)) hpos⟩

/-- The monomial-to-Bernstein matrix used by unified/core.py. -/
noncomputable def convert (n : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), c k * (i.choose k : ℝ) / (n.choose k : ℝ)

lemma monomial_term {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) (hki : k ≤ i) (t : ℝ) :
    ((i.choose k : ℝ) / (n.choose k : ℝ)) * basis n i t =
      t^k * basis (n-k) (i-k) t := by
  have hn : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hc : (n.choose i : ℝ) * (i.choose k : ℝ) =
      (n.choose k : ℝ) * ((n-k).choose (i-k) : ℝ) := by
    exact_mod_cast Nat.choose_mul hki
  have he : n-k-(i-k) = n-i := by omega
  have he' : k+(i-k) = i := Nat.add_sub_of_le hki
  unfold basis
  rw [he]
  have hp : t^k * t^(i-k) = t^i := by rw [← pow_add, he']
  calc
    _ = ((n.choose i : ℝ) * (i.choose k : ℝ) / (n.choose k : ℝ)) *
        t^i * (1-t)^(n-i) := by ring
    _ = ((n-k).choose (i-k) : ℝ) * t^i * (1-t)^(n-i) := by rw [hc]; field_simp
    _ = _ := by rw [← hp]; ring

/-- Exact monomial-to-Bernstein identity, including the zero entries i < k. -/
theorem monomial_conversion {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    eval n (fun i => (i.choose k : ℝ) / (n.choose k : ℝ)) t = t^k := by
  unfold eval
  have he : n+1 = k+(n-k+1) := by omega
  rw [he, sum_range_add]
  have hz : (∑ i ∈ range k, (i.choose k : ℝ) / (n.choose k : ℝ) * basis n i t) = 0 := by
    apply sum_eq_zero; intro i hi
    have h : i < k := mem_range.mp hi
    simp [Nat.choose_eq_zero_of_lt h]
  rw [hz, zero_add]
  calc
    _ = ∑ i ∈ range (n-k+1), t^k * basis (n-k) i t := by
      apply sum_congr rfl; intro i hi
      have hil : i+k ≤ n := by have := mem_range.mp hi; omega
      simpa [Nat.add_comm] using monomial_term hk hil (Nat.le_add_left k i) t
    _ = t^k := by rw [← mul_sum, partition, mul_one]

/-- Conversion is sound for every polynomial given by its bounded monomial coefficient vector. -/
theorem conversion (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    eval n (convert n c) t = ∑ k ∈ range (n+1), c k * t^k := by
  unfold eval convert
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro k hk
  have he : (∑ i ∈ range (n+1), c k * (i.choose k : ℝ) / (n.choose k : ℝ) * basis n i t) =
      c k * eval n (fun i => (i.choose k : ℝ) / (n.choose k : ℝ)) t := by
    unfold eval; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [he, monomial_conversion (by simpa using hk)]

noncomputable def tensorEval (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), b i j * basis n i s * basis m j t

lemma tensor_nonneg (n m : ℕ) (b : ℕ → ℕ → ℝ) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hb : ∀ i ≤ n, ∀ j ≤ m, 0 ≤ b i j) : 0 ≤ tensorEval n m b s t := by
  apply sum_nonneg; intro i hi
  apply sum_nonneg; intro j hj
  exact mul_nonneg (mul_nonneg (hb i (by simpa using hi) j (by simpa using hj))
    (basis_nonneg n i hs)) (basis_nonneg m j ht)

lemma tensor_pos (n m : ℕ) (b : ℕ → ℕ → ℝ) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hb : ∀ i ≤ n, ∀ j ≤ m, 0 < b i j) : 0 < tensorEval n m b s t := by
  have he : tensorEval n m b s t = eval n (fun i => eval m (b i) t) s := by
    unfold tensorEval eval
    apply sum_congr rfl; intro i _
    rw [sum_mul]; apply sum_congr rfl; intro j _; ring
  rw [he]
  exact eval_pos n _ hs fun i hi => eval_pos m _ ht (hb i hi)
end Kuramoto.Kernel.Bernstein
