import Kuramoto.P2.CapsSemicircle
import Kuramoto.P2.Geometry

open Finset
namespace Kuramoto.P2.Caps
variable {V : Type} [Fintype V]

noncomputable def uniform (_ : V) : ℝ := (Fintype.card V : ℝ)⁻¹
lemma avg_uniform (f : V → ℝ) : avg (uniform (V := V)) f = (∑ u, f u) / Fintype.card V := by
  unfold avg uniform; rw [← mul_sum]; ring
lemma uniform_mass [Nonempty V] : ∑ u, uniform (V := V) u = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, hn]
lemma order_re (θ : V → ℝ) (k : ℤ) :
    (orderParam θ k).re = avg uniform (fun u => Real.cos ((k : ℝ) * θ u)) := by
  unfold orderParam
  rw [Complex.div_natCast_re, Complex.re_sum, avg_uniform]
  congr 1; apply sum_congr rfl; intro u _
  exact Complex.exp_ofReal_mul_I_re _
lemma order_im (θ : V → ℝ) (k : ℤ) :
    (orderParam θ k).im = avg uniform (fun u => Real.sin ((k : ℝ) * θ u)) := by
  unfold orderParam
  rw [Complex.div_natCast_im, Complex.im_sum, avg_uniform]
  congr 1; apply sum_congr rfl; intro u _
  exact Complex.exp_ofReal_mul_I_im _

lemma shift_order (θ : V → ℝ) (p : ℝ) (k : ℤ) :
    orderParam (fun u => θ u - p) k =
      Complex.exp (((-(k : ℝ) * p : ℝ) : ℂ) * Complex.I) * orderParam θ k := by
  unfold orderParam; rw [← mul_div_assoc, mul_sum]
  congr 1; apply sum_congr rfl; intro u _
  rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma norm_shift_order (θ : V → ℝ) (p : ℝ) (k : ℤ) :
    ‖orderParam (fun u => θ u - p) k‖ = ‖orderParam θ k‖ := by
  rw [shift_order, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma center_order (θ : V → ℝ) :
    orderParam (fun u => θ u - (orderParam θ 1).arg) 1 = (‖orderParam θ 1‖ : ℂ) := by
  rw [shift_order]
  have he := Complex.norm_mul_exp_arg_mul_I (orderParam θ 1)
  calc
    _ = Complex.exp (((-(1 : ℤ) : ℝ) * (orderParam θ 1).arg : ℝ) * Complex.I) *
        ((‖orderParam θ 1‖ : ℂ) * Complex.exp ((orderParam θ 1).arg * Complex.I)) := by
      rw [he]
    _ = _ := by
      rw [mul_left_comm, ← Complex.exp_add]
      have hz : (((-(1 : ℤ) : ℝ) * (orderParam θ 1).arg : ℝ) : ℂ) * Complex.I +
          ((orderParam θ 1).arg : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero, mul_one]

/-- Nonnegative diagonal of the Hessian, with harmless nonnegative self-loops restored. -/
lemma state_diag (s : Far.St V) (u : V) : 0 ≤ ∑ v, s.A u v * Real.cos (s.θ u - s.θ v) := by
  classical
  let H (i j : V) := s.A i j * Real.cos (s.θ i - s.θ j)
  have hsym (i j : V) : H i j = H j i := by
    dsimp [H]; rw [s.symm i j, ← Real.cos_neg (s.θ i - s.θ j)]; congr 2; ring
  let η : V → ℝ := Pi.single u 1
  have he : (∑ i, ∑ j, H i j * (η i - η j) ^ 2) =
      2 * (∑ j, H u j) - 2 * H u u := by
    have hp (i j : V) : H i j * (η i - η j) ^ 2 =
        (if i = u then H u j else 0) + (if j = u then H i u else 0) -
        (if i = u then if j = u then 2 * H u u else 0 else 0) := by
      by_cases hi : i = u <;> by_cases hj : j = u <;>
        simp [η, hi, hj, eq_comm]
      ring
    simp_rw [hp, sum_sub_distrib, sum_add_distrib, sum_ite_irrel]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_const_zero, hsym]
    ring
  have hh := s.hess η
  change 0 ≤ ∑ i, ∑ j, H i j * _ at hh
  rw [he] at hh
  have hd : 0 ≤ H u u := by simpa [H] using s.nonneg u u
  change 0 ≤ ∑ v, H u v
  linarith

lemma state_test (s : Far.St V) (p : ℝ) : 0 ≤ ∑ u, ∑ v, s.A u v *
    (Real.cos (s.θ u - s.θ v) - Real.cos (s.θ u - s.θ v) ^ 2) := by
  have hc := s.hess (fun u => Real.cos (s.θ u - p))
  have hs := s.hess (fun u => Real.sin (s.θ u - p))
  have hp (u v : V) : s.A u v * Real.cos (s.θ u - s.θ v) *
      (Real.cos (s.θ u - p) - Real.cos (s.θ v - p)) ^ 2 +
      s.A u v * Real.cos (s.θ u - s.θ v) *
      (Real.sin (s.θ u - p) - Real.sin (s.θ v - p)) ^ 2 =
      2 * (s.A u v * (Real.cos (s.θ u - s.θ v) - Real.cos (s.θ u - s.θ v) ^ 2)) := by
    rw [cos_diff (s.θ u) (s.θ v) p]
    have hu := Real.sin_sq_add_cos_sq (s.θ u - p)
    have hv := Real.sin_sq_add_cos_sq (s.θ v - p)
    linear_combination s.A u v * (Real.cos (s.θ u - p) * Real.cos (s.θ v - p) +
      Real.sin (s.θ u - p) * Real.sin (s.θ v - p)) * (hu + hv)
  have he := congrArg (fun f : V → V → ℝ => ∑ u, ∑ v, f u v) (funext fun u => funext fun v => hp u v)
  simp only [sum_add_distrib, ← mul_sum] at he
  linarith

/-- Every stable fractional state yields the centered scalar model; no analytic cap is assumed. -/
noncomputable def ofState [Nonempty V] (s : Far.St V) : Model V where
  x := uniform
  c := fun u => Real.cos (s.θ u - (orderParam s.θ 1).arg)
  s := fun u => Real.sin (s.θ u - (orderParam s.θ 1).arg)
  P := s.A
  r := ‖orderParam s.θ 1‖
  xpos := fun u => by unfold uniform; positivity
  mass := uniform_mass
  unit := fun u => by nlinarith only [Real.sin_sq_add_cos_sq (s.θ u - (orderParam s.θ 1).arg)]
  Psymm := s.symm
  Pnonneg := s.nonneg
  Ple := s.le_one
  rnonneg := norm_nonneg _
  mean_c := by
    have h := congrArg Complex.re (center_order s.θ)
    simpa only [order_re, Int.cast_one, one_mul, Complex.ofReal_re] using h
  mean_s := by
    have h := congrArg Complex.im (center_order s.θ)
    simpa only [order_im, Int.cast_one, one_mul, Complex.ofReal_im] using h
  torque := fun u => by
    have hp (v : V) : Real.cos (s.θ u - (orderParam s.θ 1).arg) *
        Real.sin (s.θ v - (orderParam s.θ 1).arg) -
        Real.sin (s.θ u - (orderParam s.θ 1).arg) * Real.cos (s.θ v - (orderParam s.θ 1).arg) =
        Real.sin (s.θ v - s.θ u) := by rw [sin_diff (s.θ v) (s.θ u) (orderParam s.θ 1).arg]; ring
    simp_rw [hp]; rw [avg_uniform, s.torque, zero_div]
  diag := fun u => by
    simp_rw [← cos_diff (s.θ u) _ (orderParam s.θ 1).arg]
    rw [avg_uniform]; exact div_nonneg (state_diag s u) (by positivity)
  test := by
    simp_rw [← cos_diff _ _ (orderParam s.θ 1).arg, avg_uniform]
    rw [← sum_div, div_div]
    exact div_nonneg (state_test s 0) (by positivity)

lemma ofState_second [Nonempty V] (s : Far.St V) :
    ‖orderParam s.θ 2‖ ^ 2 = (ofState s).C2 ^ 2 + (ofState s).S2 ^ 2 := by
  have hn := norm_shift_order s.θ (orderParam s.θ 1).arg 2
  have hr := order_re (fun u => s.θ u - (orderParam s.θ 1).arg) 2
  have hi := order_im (fun u => s.θ u - (orderParam s.θ 1).arg) 2
  have hrc : (orderParam (fun u => s.θ u - (orderParam s.θ 1).arg) 2).re = (ofState s).C2 := by
    rw [hr]; dsimp [Model.C2, ofState]
    congr 1; funext u
    rw [show ((2 : ℤ) : ℝ) = 2 by norm_num, Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (s.θ u - (orderParam s.θ 1).arg)]
  have hic : (orderParam (fun u => s.θ u - (orderParam s.θ 1).arg) 2).im = (ofState s).S2 := by
    rw [hi]; dsimp [Model.S2, ofState]; congr 1; funext u
    norm_num only [Int.cast_ofNat]; rw [Real.sin_two_mul]; ring
  rw [← hn, Complex.sq_norm, Complex.normSq_apply, hrc, hic]; ring

lemma ofState_degree [Nonempty V] (s : Far.St V) {mu : ℝ}
    (hdeg : ∀ u, mu * Fintype.card V ≤ ∑ v, s.A u v) (u : V) :
    (ofState s).q u ≤ 1 - mu := by
  rw [Model.degree_complement]
  change 1 - avg uniform (s.A u) ≤ _
  rw [avg_uniform]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hh := (le_div_iff₀ hn).mpr (hdeg u)
  linarith

end Kuramoto.P2.Caps
