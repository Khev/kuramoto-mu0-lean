import LeanFar.Legacy

/-! PROVED: universal finite-law Fourier estimates used by the centered fiber model. -/
open Finset ComplexConjugate
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma norm_sum_sq_le (f : V → ℂ) :
    ‖∑ i, f i‖^2 ≤ (Fintype.card V:ℝ) * ∑ i, ‖f i‖^2 := by
  have h1 := norm_sum_le (s := (univ:Finset V)) (f := f)
  have h2 := sum_mul_sq_le_sq_mul_sq (univ:Finset V) (fun i => ‖f i‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h2
  have hp : 0 ≤ ∑ i, ‖f i‖ := sum_nonneg fun i _ => norm_nonneg _
  nlinarith [norm_nonneg (∑ i, f i)]

lemma sum_e_eq (k : ℤ) : ∑ i, s.e k i = s.nn * s.rho k := by
  rw [Far.St.rho]
  field_simp [s.nn_ne]

lemma variance_sum (k : ℤ) :
    ∑ i, ‖s.e k i-s.rho k‖^2 =
      (Fintype.card V:ℝ)*(1-‖s.rho k‖^2) := by
  have hre : ∑ i, (s.e k i).re = (Fintype.card V:ℝ)*(s.rho k).re := by
    simpa [Complex.mul_re,Far.St.nn] using congrArg Complex.re (sum_e_eq s k)
  have him : ∑ i, (s.e k i).im = (Fintype.card V:ℝ)*(s.rho k).im := by
    simpa [Complex.mul_im,Far.St.nn] using congrArg Complex.im (sum_e_eq s k)
  have hunit (i : V) : (s.e k i).re^2+(s.e k i).im^2 = 1 := by
    simpa [Complex.normSq_apply,Complex.normSq_eq_norm_sq,s.norm_e,pow_two] using
      (Complex.normSq_eq_norm_sq (s.e k i))
  have hex (i : V) : ‖s.e k i-s.rho k‖^2 =
      1 - 2*(s.e k i).re*(s.rho k).re - 2*(s.e k i).im*(s.rho k).im +
        ((s.rho k).re^2+(s.rho k).im^2) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    nlinarith only [hunit i]
  simp_rw [hex]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← sum_mul,← mul_sum,hre,him]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma covariance_four_sum (k : ℤ) :
    ∑ i, s.e k i*(s.e 4 i-s.rho 4) = s.nn*(s.rho (k+4)-s.rho k*s.rho 4) := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Far.St.e_add]
  rw [sum_e_eq,sum_e_eq]
  ring

/-- A weak covariance estimate, sufficient for the fiber amplitude iteration. -/
lemma covariance_four_sq (k : ℤ) :
    ‖s.rho (k+4)-s.rho k*s.rho 4‖^2 ≤ D4 s.θ := by
  have hs := norm_sum_sq_le (fun i => s.e k i*(s.e 4 i-s.rho 4))
  simp only [norm_mul,s.norm_e,one_mul] at hs
  rw [variance_sum,covariance_four_sum,norm_mul] at hs
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have hnn : ‖s.nn‖ = (Fintype.card V:ℝ) := by simp [Far.St.nn]
  rw [hnn] at hs
  have hr : D4 s.θ = 1-‖s.rho 4‖^2 := rfl
  rw [hr]
  nlinarith only [hs,sq_pos_of_pos hn]

lemma covariance_four (k : ℤ) :
    ‖s.rho (k+4)-s.rho k*s.rho 4‖ ≤ Real.sqrt (D4 s.θ) := by
  have hD := (P2.D4_bounds s.θ).1
  have hsq := Real.sq_sqrt hD
  have hs := covariance_four_sq s k
  nlinarith [Real.sqrt_nonneg (D4 s.θ),norm_nonneg (s.rho (k+4)-s.rho k*s.rho 4)]

/-- Every signed harmonic advances by four at a cost at most sqrt(D4). -/
lemma step_four (k : ℤ) :
    ‖s.rho (k+4)‖ ≤ ‖s.rho k‖+Real.sqrt (D4 s.θ) := by
  calc
    ‖s.rho (k+4)‖ = ‖(s.rho (k+4)-s.rho k*s.rho 4)+s.rho k*s.rho 4‖ := by ring_nf
    _ ≤ ‖s.rho (k+4)-s.rho k*s.rho 4‖+‖s.rho k*s.rho 4‖ := norm_add_le _ _
    _ ≤ Real.sqrt (D4 s.θ)+‖s.rho k‖ := by
      apply add_le_add (covariance_four s k)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (s.norm_rho_le _)
    _ = _ := by ring



lemma norm_sum_mul_sq_le (f g : V → ℂ) :
    ‖∑ i, f i*g i‖^2 ≤ (∑ i, ‖f i‖^2)*(∑ i, ‖g i‖^2) := by
  have h1 := norm_sum_le (s := (univ:Finset V)) (f := fun i => f i*g i)
  simp only [norm_mul] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq (univ:Finset V) (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hp : 0 ≤ ∑ i, ‖f i‖*‖g i‖ := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (∑ i, f i*g i)]

lemma covariance_sum (a b : ℤ) :
    ∑ i, (s.e a i-s.rho a)*(s.e b i-s.rho b) =
      s.nn*(s.rho (a+b)-s.rho a*s.rho b) := by
  have ht (i : V) : (s.e a i-s.rho a)*(s.e b i-s.rho b) =
      s.e (a+b) i - s.e a i*s.rho b - s.rho a*s.e b i+s.rho a*s.rho b := by
    rw [s.e_add]
    ring
  simp_rw [ht]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul]
  rw [sum_e_eq,sum_e_eq,sum_e_eq]
  dsimp [Far.St.nn]
  ring

/-- Full moment covariance inequality; also proves the raw triple-determinant family. -/
lemma covariance_sq (a b : ℤ) :
    ‖s.rho (a+b)-s.rho a*s.rho b‖^2 ≤ (1-‖s.rho a‖^2)*(1-‖s.rho b‖^2) := by
  have hs := norm_sum_mul_sq_le (fun i => s.e a i-s.rho a) (fun i => s.e b i-s.rho b)
  rw [covariance_sum,variance_sum,variance_sum,norm_mul] at hs
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have hnn : ‖s.nn‖ = (Fintype.card V:ℝ) := by simp [Far.St.nn]
  rw [hnn] at hs
  have ht : (Fintype.card V:ℝ)^2*‖s.rho (a+b)-s.rho a*s.rho b‖^2 ≤
      (Fintype.card V:ℝ)^2*((1-‖s.rho a‖^2)*(1-‖s.rho b‖^2)) := by
    nlinarith only [hs]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp ht

lemma norm_rho_neg (k : ℤ) : ‖s.rho (-k)‖ = ‖s.rho k‖ := by
  rw [← s.conj_rho,Complex.norm_conj]

lemma iterate_four (a : ℤ) (n : ℕ) :
    ‖s.rho (a+4*(n:ℤ))‖ ≤ ‖s.rho a‖+(n:ℝ)*Real.sqrt (D4 s.θ) := by
  induction n with
  | zero => simpa using le_refl ‖s.rho a‖
  | succ n ih =>
    have hs := step_four s (a+4*(n:ℤ))
    have hk : a+4*((n+1:ℕ):ℤ) = (a+4*(n:ℤ))+4 := by push_cast; ring
    rw [hk]
    push_cast
    linarith

lemma iterate_four_signed (a t : ℤ) :
    ‖s.rho (a+4*t)‖ ≤ ‖s.rho a‖+(t.natAbs:ℝ)*Real.sqrt (D4 s.θ) := by
  cases t with
  | ofNat n => exact iterate_four s a n
  | negSucc n =>
    have hs := iterate_four s (-a) (n+1)
    have hk : -a+4*((n+1:ℕ):ℤ) = -(a+4*(Int.negSucc n)) := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    rw [hk,norm_rho_neg,norm_rho_neg] at hs
    exact hs

/-- This supplies the isolated-mark upper bound in the exact fiber compiler. -/
lemma anchor_bound (a t : ℤ) {A eps : ℝ} (ha : ‖s.rho a‖ ≤ A)
    (he : Real.sqrt (D4 s.θ) ≤ eps) :
    ‖s.rho (a+4*t)‖ ≤ A+(t.natAbs:ℝ)*eps := by
  exact (iterate_four_signed s a t).trans (add_le_add ha
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

lemma normalized_interval {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hab : a < b) :
    |(x-(a+b)/2)/((b-a)/2)| ≤ 1 := by
  rw [abs_le]
  have hp : (0:ℝ) < (b-a)/2 := by linarith
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith
  · apply (div_le_iff₀ hp).mpr
    linarith

lemma neutral_reconstruct {x a b : ℝ} (hab : a < b) :
    x = (a+b)/2+((b-a)/2)*((x-(a+b)/2)/((b-a)/2)) := by
  have hp : (b-a)/2 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  <;> ring

#print axioms anchor_bound
#print axioms normalized_interval
#print axioms covariance_four
#print axioms step_four
end Kuramoto.Mu0.LeanFar
