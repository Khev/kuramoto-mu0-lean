import Kuramoto.Kernel.Subdivision

open Finset
namespace Kuramoto.Kernel.Bernstein

lemma tensor_columns (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t : ℝ) :
    tensorEval n m b s t = ∑ j ∈ range (m+1), eval n (fun i => b i j) s * basis m j t := by
  unfold tensorEval eval
  simp only [sum_mul]; rw [sum_comm]

lemma tensor_rows (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t : ℝ) :
    tensorEval n m b s t = ∑ i ∈ range (n+1), basis n i s * eval m (b i) t := by
  unfold tensorEval eval
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

lemma tensor_left_x (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t u : ℝ) :
    tensorEval n m (fun i j => leftControls (fun k => b k j) s i) t u =
      tensorEval n m b (s*t) u := by
  simp only [tensor_columns, left_subdivision]

lemma tensor_right_x (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t u : ℝ) :
    tensorEval n m (fun i j => rightControls n (fun k => b k j) s i) t u =
      tensorEval n m b (s+(1-s)*t) u := by
  simp only [tensor_columns, right_subdivision]

lemma tensor_left_y (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t u : ℝ) :
    tensorEval n m (fun i j => leftControls (b i) s j) u t =
      tensorEval n m b u (s*t) := by
  simp only [tensor_rows, left_subdivision]

lemma tensor_right_y (n m : ℕ) (b : ℕ → ℕ → ℝ) (s t u : ℝ) :
    tensorEval n m (fun i j => rightControls m (b i) s j) u t =
      tensorEval n m b u (s+(1-s)*t) := by
  simp only [tensor_rows, right_subdivision]

noncomputable def tensorConvert (n m : ℕ) (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  convert n (fun k => convert m (c k) j) i

/-- Exact tensor-product conversion, with both degree bounds explicit. -/
theorem tensor_conversion (n m : ℕ) (c : ℕ → ℕ → ℝ) (s t : ℝ) :
    tensorEval n m (tensorConvert n m c) s t =
      ∑ k ∈ range (n+1), ∑ l ∈ range (m+1), c k l * s^k * t^l := by
  rw [tensor_columns]
  simp only [tensorConvert, conversion, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro k hk
  have he : (∑ j ∈ range (m+1), convert m (c k) j * s^k * basis m j t) =
      s^k * eval m (convert m (c k)) t := by
    unfold eval; rw [mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [he, conversion, mul_sum]
  apply sum_congr rfl; intro l _; ring

lemma tensor_lower (n m : ℕ) (b : ℕ → ℕ → ℝ) {s t r : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hb : ∀ i ≤ n, ∀ j ≤ m, r ≤ b i j) : r ≤ tensorEval n m b s t := by
  rw [tensor_rows]
  have he : (∑ i ∈ range (n+1), basis n i s * eval m (b i) t) =
      eval n (fun i => eval m (b i) t) s := by
    unfold eval; apply sum_congr rfl; intro i _; ring
  rw [he]
  exact eval_lower n _ hs fun i hi => eval_lower m _ ht (hb i hi)
end Kuramoto.Kernel.Bernstein
