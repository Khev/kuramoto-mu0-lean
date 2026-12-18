import Kuramoto.P2.NearMainPartitionMoments

/-! PROVED: graph-phase trigonometry for same, forward, backward and opposite
Fin 4 cuts. Forward includes the 3 → 0 wraparound. -/
namespace Kuramoto.P2.NearMain
open ComplexConjugate
variable {V : Type} [Fintype V]

lemma exp_real_difference (a b : ℝ) :
    Complex.exp (((a-b:ℝ):ℂ)*Complex.I) =
      Complex.exp ((a:ℂ)*Complex.I)*conj (Complex.exp ((b:ℂ)*Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma corner_forward_factor (j k : Fin 4) (hk : k = j+1) :
    Complex.I^(j:ℕ)*conj (Complex.I^(k:ℕ)) = -Complex.I := by
  subst k
  fin_cases j <;> norm_num [Fin.add_def, pow_succ]

lemma corner_opposite_factor (j k : Fin 4) (hk : k = j+2) :
    Complex.I^(j:ℕ)*conj (Complex.I^(k:ℕ)) = -1 := by
  subst k
  fin_cases j <;> norm_num [Fin.add_def, pow_succ]

lemma corner_same_factor (j : Fin 4) :
    Complex.I^(j:ℕ)*conj (Complex.I^(j:ℕ)) = 1 := by
  fin_cases j <;> norm_num [pow_succ]

namespace PhasePartition
variable {θ : V → ℝ} {h : ℝ} (P : PhasePartition θ h)

lemma exp_difference (a b : V) :
    Complex.exp (((θ a-θ b:ℝ):ℂ)*Complex.I) =
      (Complex.I^(P.corner a:ℕ)*conj (Complex.I^(P.corner b:ℕ)))*
        Complex.exp (((P.t a-P.t b:ℝ):ℂ)*Complex.I) := by
  have he : θ a-θ b = (θ a-P.shift-P.mean)-(θ b-P.shift-P.mean) := by ring
  rw [he, exp_real_difference, P.exp_centered, P.exp_centered, map_mul, exp_real_difference]
  ring

lemma cos_same (a b : V) (hc : P.corner b = P.corner a) :
    Real.cos (θ a-θ b) = Real.cos (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [hc, corner_same_factor, one_mul] at he
  simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re he

lemma sin_same (a b : V) (hc : P.corner b = P.corner a) :
    Real.sin (θ a-θ b) = Real.sin (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [hc, corner_same_factor, one_mul] at he
  simpa only [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im he

lemma cos_forward (a b : V) (hc : P.corner b = P.corner a+1) :
    Real.cos (θ a-θ b) = Real.sin (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [corner_forward_factor _ _ hc] at he
  simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, neg_zero, neg_mul, zero_mul, one_mul, zero_sub, neg_neg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using congrArg Complex.re he

lemma sin_forward (a b : V) (hc : P.corner b = P.corner a+1) :
    Real.sin (θ a-θ b) = -Real.cos (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [corner_forward_factor _ _ hc] at he
  simpa only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, neg_zero, neg_mul, zero_mul, one_mul, add_zero, zero_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im he

lemma cos_opposite (a b : V) (hc : P.corner b = P.corner a+2) :
    Real.cos (θ a-θ b) = -Real.cos (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [corner_opposite_factor _ _ hc, neg_one_mul] at he
  simpa only [Complex.neg_re, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re he

lemma sin_opposite (a b : V) (hc : P.corner b = P.corner a+2) :
    Real.sin (θ a-θ b) = -Real.sin (P.t a-P.t b) := by
  have he := P.exp_difference a b
  rw [corner_opposite_factor _ _ hc, neg_one_mul] at he
  simpa only [Complex.neg_im, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im he

lemma sin_backward (a b : V) (hc : P.corner b = P.corner a-1) :
    Real.sin (θ a-θ b) = Real.cos (P.t a-P.t b) := by
  have hf : P.corner a = P.corner b+1 := by rw [hc]; omega
  have he := P.sin_forward b a hf
  rw [show θ a-θ b = -(θ b-θ a) by ring, Real.sin_neg, he, neg_neg,
    show P.t b-P.t a = -(P.t a-P.t b) by ring, Real.cos_neg]

lemma cos_backward (a b : V) (hc : P.corner b = P.corner a-1) :
    Real.cos (θ a-θ b) = -Real.sin (P.t a-P.t b) := by
  have hf : P.corner a = P.corner b+1 := by rw [hc]; omega
  have he := P.cos_forward b a hf
  rw [show θ a-θ b = -(θ b-θ a) by ring, Real.cos_neg, he,
    show P.t b-P.t a = -(P.t a-P.t b) by ring, Real.sin_neg]

lemma t_difference (a b : V) : P.t a-P.t b = P.u a-P.u b := by unfold t; ring

end PhasePartition
end Kuramoto.P2.NearMain
