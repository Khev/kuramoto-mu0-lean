import Kuramoto.Kernel.Bernstein

open Finset
namespace Kuramoto.Kernel.Bernstein

lemma basis_succ (n i : ℕ) (hi : i ≤ n) (t : ℝ) :
    basis (n+1) (i+1) t = t * basis n i t + (1-t) * basis n (i+1) t := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [basis, Nat.choose_succ_self, pow_succ]; ring
  · have he : n-i = n-(i+1)+1 := by omega
    unfold basis
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, he, pow_succ, pow_succ]
    ring

lemma basis_zero (n : ℕ) (t : ℝ) : basis (n+1) 0 t = (1-t) * basis n 0 t := by
  simp [basis, pow_succ]; ring

lemma shift_sum (n : ℕ) (f : ℕ → ℝ) (hf : f (n+1) = 0) :
    (∑ i ∈ range (n+1), f i) = f 0 + ∑ i ∈ range (n+1), f (i+1) := by
  have h1 := sum_range_succ f (n+1)
  have h2 := sum_range_succ' f (n+1)
  rw [hf, add_zero] at h1
  linarith

lemma eval_succ (n : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    eval (n+1) b t = (1-t) * eval n b t + t * eval n (fun i => b (i+1)) t := by
  have hz : b (n+1) * basis n (n+1) t = 0 := by simp [basis, Nat.choose_succ_self]
  have hs := shift_sum n (fun i => b i * basis n i t) hz
  unfold eval
  rw [sum_range_succ']
  rw [hs]
  simp only [mul_add, mul_sum]
  rw [basis_zero]
  have he : (∑ i ∈ range (n+1), b (i+1) * basis (n+1) (i+1) t) =
      ∑ i ∈ range (n+1), ((1-t) * (b (i+1) * basis n (i+1) t) +
        t * (b (i+1) * basis n i t)) := by
    apply sum_congr rfl; intro i hi
    rw [basis_succ n i (by simpa using hi)]; ring
  rw [he, sum_add_distrib]; ring

/-- The de Casteljau evaluation algorithm, defined only by affine combinations. -/
noncomputable def casteljau : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, b, _ => b 0
  | n+1, b, t => (1-t) * casteljau n b t + t * casteljau n (fun i => b (i+1)) t

lemma casteljau_eq_eval (n : ℕ) (b : ℕ → ℝ) (t : ℝ) : casteljau n b t = eval n b t := by
  induction n generalizing b with
  | zero => simp [casteljau, eval, basis]
  | succ n ih => rw [casteljau, eval_succ, ih, ih]

lemma casteljau_linear (n : ℕ) (b c : ℕ → ℝ) (u v t : ℝ) :
    casteljau n (fun i => u * b i + v * c i) t =
      u * casteljau n b t + v * casteljau n c t := by
  induction n generalizing b c with
  | zero => rfl
  | succ n ih => simp only [casteljau, ih]; ring

/-- Left subdivision controls: the left edge of the de Casteljau triangle. -/
noncomputable def leftControls (b : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℝ := casteljau i b s

/-- Exact de Casteljau subdivision at an arbitrary split s. -/
theorem casteljau_left (n : ℕ) (b : ℕ → ℝ) (s t : ℝ) :
    casteljau n (leftControls b s) t = casteljau n b (s*t) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [casteljau, ih]
    have he : (fun i => leftControls b s (i+1)) =
        (fun i => (1-s) * leftControls b s i + s * leftControls (fun j => b (j+1)) s i) := by
      funext i; rfl
    rw [he, casteljau_linear, ih, ih, casteljau]; ring

theorem left_subdivision (n : ℕ) (b : ℕ → ℝ) (s t : ℝ) :
    eval n (leftControls b s) t = eval n b (s*t) := by
  simp_rw [← casteljau_eq_eval]
  exact casteljau_left n b s t

/-- The exact closed form of left controls (the integer-scaled midpoint matrix is a corollary). -/
theorem left_controls_formula (b : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    leftControls b s i = ∑ k ∈ range (i+1), b k * (i.choose k : ℝ) * s^k * (1-s)^(i-k) := by
  rw [leftControls, casteljau_eq_eval]
  unfold eval basis
  apply sum_congr rfl; intro k _; ring

/-- Integer-scaled midpoint transform used by unified/core.py: row i has scale 2^(n-i). -/
theorem midpoint_scaled_left (n i : ℕ) (hi : i ≤ n) (b : ℕ → ℝ) :
    (2 : ℝ)^n * leftControls b (1/2) i =
      ∑ k ∈ range (i+1), b k * (i.choose k : ℝ) * (2 : ℝ)^(n-i) := by
  have he : leftControls b (1/2) i = (1/2 : ℝ)^i *
      ∑ k ∈ range (i+1), b k * (i.choose k : ℝ) := by
    rw [left_controls_formula, mul_sum]
    apply sum_congr rfl; intro k hk
    have hki : k ≤ i := by simpa using hk
    have hp : (1/2 : ℝ)^k * (1/2 : ℝ)^(i-k) = (1/2 : ℝ)^i := by
      rw [← pow_add, Nat.add_sub_of_le hki]
    norm_num only at *
    calc
      _ = (b k * (i.choose k : ℝ)) * ((1/2 : ℝ)^k * (1/2 : ℝ)^(i-k)) := by ring
      _ = _ := by rw [hp]; ring
  have hp : (2 : ℝ)^n * (1/2 : ℝ)^i = (2 : ℝ)^(n-i) := by
    conv_lhs => rw [show n = (n-i)+i from (Nat.sub_add_cancel hi).symm, pow_add]
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [he, ← mul_assoc, hp, mul_sum]
  apply sum_congr rfl; intro k _; ring

lemma casteljau_nonneg (n : ℕ) (b : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hb : ∀ i ≤ n, 0 ≤ b i) : 0 ≤ casteljau n b t := by
  rw [casteljau_eq_eval]; exact eval_nonneg n b ht hb

/-- Reversing controls reverses the interval, and supplies the right subdivision. -/
lemma reverse_eval (n : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    eval n (fun i => b (n-i)) t = eval n b (1-t) := by
  unfold eval
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi
  have hil : i ≤ n := by simpa using hi
  have he : n+1-1-i = n-i := by omega
  rw [he]
  dsimp only
  rw [Nat.sub_sub_self hil]
  unfold basis
  rw [Nat.choose_symm hil, Nat.sub_sub_self hil]
  have ht : 1-(1-t) = t := by ring
  rw [ht]; ring

/-- Right controls, expressed as a reflected left triangle. -/
noncomputable def rightControls (n : ℕ) (b : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  leftControls (fun k => b (n-k)) (1-s) (n-i)

theorem right_subdivision (n : ℕ) (b : ℕ → ℝ) (s t : ℝ) :
    eval n (rightControls n b s) t = eval n b (s+(1-s)*t) := by
  unfold rightControls
  rw [reverse_eval, left_subdivision, reverse_eval]
  congr 1; ring
end Kuramoto.Kernel.Bernstein
