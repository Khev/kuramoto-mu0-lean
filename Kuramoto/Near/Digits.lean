import Mathlib

/-! PROVED. One arithmetic test for all the signs in a signed radix expansion.
    The magnitude hypothesis is essential: it rules out inter-digit carries. -/
open Finset
namespace Kuramoto.Near
def mask (w n : ℕ) : ℕ := (2^((w+1)*n)-1)/(2^(w+1)-1)*2^w
def signs (w n : ℕ) (x : ℤ) : Bool :=
  let m := mask w n
  (x + (m:ℤ)).toNat &&& m == m

lemma mask_eq (w n : ℕ) :
    mask w n = ∑ i ∈ range n, 2^w * (2^(w+1))^i := by
  unfold mask
  rw [pow_mul, ← mul_sum, mul_comm (2^w)]
  congr 1
  have h : 1 < 2^(w+1) := one_lt_pow₀ (by norm_num) (by omega)
  have he : (2^(w+1))^n-1 = (∑ i ∈ range n, (2^(w+1))^i)*(2^(w+1)-1) := by
    exact (geom_sum_mul_of_one_le h.le n).symm
  rw [he, Nat.mul_div_cancel _ (by omega : 0 < 2^(w+1)-1)]

lemma highBit {x w : ℕ} (h : x < 2^(w+1)) : x.testBit w = true ↔ 2^w ≤ x := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hd : x / 2^w < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [pow_succ, mul_comm] at h; exact h)
  have hp : 0 < 2^w := by positivity
  rw [Nat.mod_eq_of_lt hd, ← Nat.one_le_div_iff hp]
  omega

lemma allHigh {w n : ℕ} (a : ℕ → ℕ) (ha : ∀ i < n, a i < 2^(w+1)) (j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, a i * (2^(w+1))^i).testBit ((w+1)*j+w) = true ↔ 2^w ≤ a j := by
  induction n generalizing j a with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ (2^(w+1)), pow_zero, mul_one]
    simp_rw [← mul_assoc, ← sum_mul]
    rw [mul_comm _ (2^(w+1)), Nat.testBit_two_pow_mul_add _ (ha 0 (by omega))]
    cases j with
    | zero => simpa using highBit (ha 0 (by omega))
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show (w+1)*j+(w+1)+w-(w+1) = (w+1)*j+w by omega]
      exact ih (fun i => a (i+1)) (fun i hi => ha _ (by omega)) j (by omega)

theorem signs_sound {w n : ℕ} (a : ℕ → ℤ) (ha : ∀ i < n, (a i).natAbs < 2^w)
    (hok : signs w n (∑ i ∈ range n, a i * (2^(w+1))^i) = true) :
    ∀ i < n, 0 ≤ a i := by
  let b := fun i => (a i + (2:ℤ)^w).toNat
  have hb (i) (hi : i < n) : (b i : ℤ) = a i + (2:ℤ)^w := by
    have h : ((a i).natAbs : ℤ) < 2^w := by exact_mod_cast ha i hi
    exact Int.toNat_of_nonneg (by omega)
  have hlt (i) (hi : i < n) : b i < 2^(w+1) := by
    have h : ((a i).natAbs : ℤ) < 2^w := by exact_mod_cast ha i hi
    have ht : (b i : ℤ) < 2^(w+1) := by rw [hb i hi,pow_succ]; omega
    exact_mod_cast ht
  have hsum :
      ((∑ i ∈ range n, a i * (2^(w+1))^i) + (mask w n : ℤ)).toNat =
        ∑ i ∈ range n, b i * (2^(w+1))^i := by
    rw [mask_eq]
    suffices (∑ i ∈ range n, a i * (2^(w+1))^i) +
      ((∑ i ∈ range n, 2^w * (2^(w+1))^i : ℕ) : ℤ) =
      ((∑ i ∈ range n, b i * (2^(w+1))^i : ℕ) : ℤ) by rw [this, Int.toNat_natCast]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i hi
    rw [hb i (mem_range.mp hi), add_mul]
  simp only [signs, beq_iff_eq, hsum] at hok
  intro i hi
  have ht : (mask w n).testBit ((w+1)*i+w) = true := by
    rw [mask_eq]
    exact (allHigh (fun _ => 2^w) (fun _ _ => by rw [pow_succ]; have : 0 < 2^w := (by positivity); omega) i hi).mpr le_rfl
  have he := congrArg (fun x : ℕ => x.testBit ((w+1)*i+w)) hok
  simp only [Nat.testBit_and, ht, Bool.and_true] at he
  have h : (2:ℤ)^w ≤ (b i : ℤ) := by exact_mod_cast (allHigh b hlt i hi).mp he
  rw [hb i hi] at h
  omega
end Kuramoto.Near
