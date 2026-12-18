import Kuramoto.Kernel.FiniteLaw

open Finset
namespace Kuramoto.Kernel
variable {V D : Type} [Fintype V] [Fintype D]

lemma pair_product (a f g : V → ℝ) :
    pair a (fun i j => f i * g j) = avg a f * avg a g := by
  unfold pair avg
  rw [sum_mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

lemma pair_single (a f : V → ℝ) (ha : ∑ i, a i = 1) :
    pair a (fun i _ => f i) = avg a f := by
  have he := pair_product a f (fun _ => 1)
  simpa [avg, ha] using he

lemma pair_charge (a f : V → ℝ) (ha : ∑ i, a i = 1) :
    pair a (fun i j => f i + f j) = 2 * avg a f := by
  have he : pair a (fun _ j => f j) = pair a (fun i _ => f i) :=
    pair_swap a (fun i _ => f i)
  rw [pair_add, he, pair_single a f ha]
  ring

lemma pair_gram (a : V → ℝ) (U : D → V → ℝ) :
    pair a (fun i j => ∑ k, U k i * U k j) = ∑ k, (avg a (U k))^2 := by
  unfold pair
  simp only [mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, a i * a j * (U k i * U k j) := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = ∑ k, pair a (fun i j => U k i * U k j) := sum_comm
    _ = _ := by simp_rw [pair_product, pow_two]

/-- Gram subtraction gives a nonpositive full-product integral, with no sign oracle. -/
lemma negative_gram_nonpos (a : V → ℝ) (U : D → V → ℝ) :
    pair a (fun i j => -1 * ∑ k, U k i * U k j) ≤ 0 := by
  rw [pair_smul, pair_gram]
  have : 0 ≤ ∑ k, (avg a (U k))^2 := sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- A decomposition into charges, observable products and negative Gram factors. -/
lemma decomposition_bound (a c : V → ℝ) (ha : ∑ i, a i = 1)
    (f g : D → V → ℝ) {E : Type} [Fintype E] (U : E → V → ℝ)
    (R : V → V → ℝ)
    (h : ∀ i j, R i j = c i + c j + ∑ k, f k i * g k j - ∑ k, U k i * U k j) :
    pair a R = 2 * avg a c + ∑ k, avg a (f k) * avg a (g k) -
      ∑ k, (avg a (U k))^2 := by
  have hprod : pair a (fun i j => ∑ k, f k i * g k j) =
      ∑ k, avg a (f k) * avg a (g k) := by
    unfold pair; simp only [mul_sum]
    calc
      _ = ∑ i, ∑ k, ∑ j, a i * a j * (f k i * g k j) := by
        apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ k, pair a (fun i j => f k i * g k j) := sum_comm
      _ = _ := by simp_rw [pair_product]
  have he : R = fun i j => (c i + c j) + (∑ k, f k i * g k j) +
      -1 * ∑ k, U k i * U k j := by funext i j; rw [h]; ring
  rw [he, pair_add, pair_add, pair_charge a c ha, hprod, pair_smul, pair_gram]
  ring

lemma zero_mean_charge (a f : V → ℝ) (ha : ∑ i, a i = 1) (hf : avg a f = 0) :
    pair a (fun i j => f i + f j) = 0 := by rw [pair_charge a f ha, hf, mul_zero]

/-- A reserve that vanishes at the origin is strict whenever its certified moment is positive. -/
lemma positive_reserve {a q g : V → ℝ} (ha : ∀ i, 0 ≤ a i) {ε : ℝ}
    (hε : 0 < ε) (hq : 0 < avg a q) (hg : ∀ i, ε * q i ≤ g i) : 0 < avg a g := by
  have hle : avg a (fun i => ε * q i) ≤ avg a g :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (ha i)
  rw [avg_smul] at hle
  exact lt_of_lt_of_le (mul_pos hε hq) hle
end Kuramoto.Kernel
