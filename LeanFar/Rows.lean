import LeanFar.Caps
import LeanFar.Fiber
import LeanFar.Grouped

/-! PROVED: necessary polynomial, marked torque and phase/state Gram families.
These lemmas require no frequency cutoff or phase-support restriction. -/
open Finset ComplexConjugate
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

noncomputable def invariant (k : ℤ) : ℝ := ‖s.rho k‖^2
lemma invariant_nonneg (k : ℤ) : 0 ≤ invariant s k := sq_nonneg _
lemma invariant_le_one (k : ℤ) : invariant s k ≤ 1 := by
  exact pow_le_one₀ (norm_nonneg _) (s.norm_rho_le k)

/-- Neutral marked pairs equal the invariant exactly, with repeated marks allowed. -/
lemma neutral_pair (k : ℤ) : s.rho (-k)*s.rho k = (invariant s k:ℂ) := by
  rw [← s.conj_rho,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

noncomputable def marks (ks : List ℤ) : ℂ := (ks.map s.rho).prod
lemma marks_nil : marks s [] = 1 := rfl
lemma marks_cons (k : ℤ) (ks : List ℤ) : marks s (k::ks) = s.rho k*marks s ks := rfl
lemma marks_append (a b : List ℤ) : marks s (a++b) = marks s a*marks s b := by
  simp [marks,List.map_append,List.prod_append]
lemma marks_conj (ks : List ℤ) : conj (marks s ks) = marks s (ks.map Neg.neg) := by
  induction ks with
  | nil => simp [marks]
  | cons k ks ih => simp only [marks_cons,map_mul,s.conj_rho,ih,List.map_cons]
lemma marks_norm (ks : List ℤ) : ‖marks s ks‖ ≤ 1 := by
  induction ks with
  | nil => simp [marks]
  | cons k ks ih =>
    rw [marks_cons,norm_mul]
    exact (mul_le_mul (s.norm_rho_le k) ih (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma marked_torque (k : ℤ) (z : ℂ) :
    ((s.N (k+1) (-1))*z).re-((s.N (k-1) 1)*z).re = 0 := by
  rw [s.torque_eq]
  ring

/-- Arbitrary complex state features give a phase Gram; no common-charge premise is needed
for a single state, before any rotation averaging. -/
lemma phase_psd {F : Type} (q : F → ℂ) :
    Far.PSDk (fun f g => (conj (q f)*q g).re) := by
  apply Far.psdk_of_nonneg (P := Unit) (fun _ => (1:ℝ)) (fun f _ => q f)
    (fun _ => zero_le_one)
  intro f g
  simp

lemma state_psd {F : Type} (q : F → ℝ) : Far.PSDk (fun f g => q f*q g) := by
  have hp := phase_psd (fun f => (q f:ℂ))
  simpa using hp

/-- Nonnegative scalar localizers preserve all real PSD quadratic forms. -/
lemma localize_psd {F : Type} {H : F → F → ℝ} (hp : Far.PSDk H)
    {r : ℝ} (hr : 0 ≤ r) : Far.PSDk (fun f g => r*H f g) := hp.smul hr

lemma secant {R a b : ℝ} (ha : a ≤ R) (hb : R ≤ b) :
    0 ≤ (a+b)*R-R^2-a*b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

lemma rectangle {R S a b c d : ℝ} (ha : a ≤ R) (hb : R ≤ b)
    (hc : c ≤ S) (hd : S ≤ d) :
    0 ≤ (R-a)*(S-c) ∧ 0 ≤ (b-R)*(d-S) ∧
    0 ≤ (R-a)*(d-S) ∧ 0 ≤ (b-R)*(S-c) :=
  ⟨mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
   mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd),
   mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd),
   mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)⟩


/-- The real covariance-square row is literally a squared complex norm. -/
lemma covariance_square_row (a b : ℤ) :
    0 ≤ invariant s (a+b)-2*(s.rho a*s.rho b*conj (s.rho (a+b))).re+
      invariant s a*invariant s b := by
  have hn := Complex.normSq_nonneg (s.rho (a+b)-s.rho a*s.rho b)
  have hm : invariant s a*invariant s b = ‖s.rho a*s.rho b‖^2 := by
    simp only [invariant,norm_mul,mul_pow]
  rw [hm]
  dsimp [invariant]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im] at hn ⊢
  nlinarith only [hn]

/-- Every raw phase triple-determinant inequality follows from finite-law covariance. -/
lemma triple_determinant (a b : ℤ) :
    0 ≤ 1-invariant s a-invariant s b-invariant s (a+b)+
      2*(s.rho a*s.rho b*conj (s.rho (a+b))).re := by
  have hc := covariance_sq s a b
  have hm : ‖s.rho a*s.rho b‖^2 = invariant s a*invariant s b := by
    simp only [invariant,norm_mul,mul_pow]
  have he : ‖s.rho (a+b)-s.rho a*s.rho b‖^2 =
      invariant s (a+b)-2*(s.rho a*s.rho b*conj (s.rho (a+b))).re+
        invariant s a*invariant s b := by
    rw [← hm]
    dsimp [invariant]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [he] at hc
  change _ ≤ (1-invariant s a)*(1-invariant s b) at hc
  nlinarith only [hc]

#print axioms triple_determinant
#print axioms phase_psd
#print axioms state_psd
#print axioms marked_torque
end Kuramoto.Mu0.LeanFar
