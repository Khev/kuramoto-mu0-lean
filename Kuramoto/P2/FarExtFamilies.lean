import Kuramoto.Far.Families

open Finset ComplexConjugate
namespace Kuramoto.Far.St
variable {V : Type} [Fintype V] (s : St V)

/-- Twice the diagonal-stability Gram from Appendix C. -/
noncomputable def Hdiag (f g : ℤ × ℤ) : ℝ :=
  ((s.N (g.1 - f.1 + 1) (-1) + s.N (g.1 - f.1 - 1) 1) *
    (s.rho (-f.2) * s.rho g.2)).re

/-- A stable state's cosine row sum includes a nonnegative loop contribution. -/
lemma cosine_row_nonneg (u : V) : 0 ≤ ∑ v, s.A u v * Real.cos (s.θ u - s.θ v) := by
  classical
  let B : V → V → ℝ := fun x y => s.A x y * Real.cos (s.θ x - s.θ y)
  have hB : ∀ x y, B x y = B y x := by
    intro x y
    dsimp [B]
    rw [s.symm x y, ← neg_sub (s.θ x) (s.θ y), Real.cos_neg]
  have hess := s.hess (fun v => if v = u then 1 else 0)
  have he : (∑ x, ∑ y, B x y *
      ((if x = u then (1 : ℝ) else 0) - (if y = u then 1 else 0)) ^ 2) =
      2 * ((∑ v, B u v) - B u u) := by
    have term : ∀ x y, B x y *
        ((if x = u then (1 : ℝ) else 0) - (if y = u then 1 else 0)) ^ 2 =
        (if x = u then B u y else 0) + (if y = u then B u x else 0) -
        (if x = u ∧ y = u then 2 * B u u else 0) := by
      intro x y
      by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy, hB] <;> ring
    simp_rw [term]
    simp only [sum_sub_distrib, sum_add_distrib]
    simp only [ite_and]
    simp
    ring
  change 0 ≤ ∑ x, ∑ y, B x y * _ at hess
  rw [he] at hess
  have hd : 0 ≤ B u u := by simpa [B] using s.nonneg u u
  change 0 ≤ ∑ v, B u v
  linarith

lemma psd_diag : PSDk s.Hdiag := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine psdk_of_nonneg (P := V) (fun _ => 0) (fun _ _ => 0)
      (fun _ => le_rfl) fun f g => ?_
    simp [Hdiag, N, rho]
  refine psdk_of_nonneg (P := V)
    (fun u => 2 * (∑ v, s.A u v * Real.cos (s.θ u - s.θ v)) /
      (Fintype.card V : ℝ) ^ 2)
    (fun f u => s.e f.1 u * s.rho f.2)
    (fun u => div_nonneg (mul_nonneg (by norm_num) (s.cosine_row_nonneg u))
      (by positivity)) fun f g => ?_
  rw [re_sum_real]
  unfold Hdiag
  congr 1
  have key : ∀ u, conj (s.e f.1 u * s.rho f.2) * (s.e g.1 u * s.rho g.2) =
      s.e (g.1 - f.1) u * (s.rho (-f.2) * s.rho g.2) := by
    intro u
    rw [map_mul, conj_rho, ← conj_mul_e]; ring
  simp only [key]
  set M := s.rho (-f.2) * s.rho g.2
  have term : ∀ u v,
      ((2 * (s.A u v * Real.cos (s.θ u - s.θ v)) : ℝ) : ℂ) *
        (s.e (g.1-f.1) u * M) =
      ((s.A u v : ℂ) * (s.e (g.1-f.1+1) u * s.e (-1) v) +
       (s.A u v : ℂ) * (s.e (g.1-f.1-1) u * s.e 1 v)) * M := by
    intro u v
    push_cast only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [s.cos_eq]
    simp only [sub_eq_add_neg, e_add]
    ring
  unfold N
  rw [← add_div, ← sum_add_distrib, div_mul_eq_mul_div, sum_mul, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib, sum_mul, sum_div]
  have he : ((2 * ∑ v, s.A u v * Real.cos (s.θ u - s.θ v) : ℝ) : ℂ) =
      ∑ v, ((2 * (s.A u v * Real.cos (s.θ u - s.θ v)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← mul_sum]
  push_cast only [Complex.ofReal_div, Complex.ofReal_pow]
  rw [he, div_mul_eq_mul_div, sum_mul, sum_div]
  apply sum_congr rfl
  intro v _
  rw [show ((Fintype.card V : ℝ) : ℂ) = s.nn from rfl]
  linear_combination -(term u v) / s.nn ^ 2

end Kuramoto.Far.St
