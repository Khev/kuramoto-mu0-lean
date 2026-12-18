import Kuramoto.Mu0.Law

/-! PROVED: FRONTEND §3.1 for arbitrary finite fields, with signed charge J.
Vector fields have finitely many real coordinates. No continuity or support
hypothesis on a field is imposed. -/
open Finset
namespace Kuramoto.Mu0
variable {V : Type} [Fintype V]

lemma pairAvg_add (f g : V → V → ℝ) :
    pairAvg (fun i j => f i j+g i j) = pairAvg f+pairAvg g := by
  simp only [pairAvg, avg_add]
lemma pairAvg_mul (c : ℝ) (f : V → V → ℝ) :
    pairAvg (fun i j => c*f i j) = c*pairAvg f := by
  simp only [pairAvg, avg_mul]
lemma pairAvg_mono {f g : V → V → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairAvg f ≤ pairAvg g := avg_mono fun i => avg_mono (h i)
lemma pairAvg_swap (f : V → V → ℝ) :
    pairAvg (fun i j => f j i) = pairAvg f := by
  rw [pairAvg_eq, pairAvg_eq, sum_comm]
lemma pairAvg_sum {κ : Type} [Fintype κ] (f : κ → V → V → ℝ) :
    pairAvg (fun i j => ∑ k, f k i j) = ∑ k, pairAvg (f k) := by
  simp only [pairAvg_eq]
  rw [← sum_div]
  congr 1
  calc (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ k, ∑ j, f k i j := by
         apply sum_congr rfl; intro i _; rw [sum_comm]
       _ = ∑ k, ∑ i, ∑ j, f k i j := by rw [sum_comm]

lemma degree_pair (s : Far.St V) (β : V → ℝ) :
    pairAvg (fun i j => s.A i j*(β i+β j)) = 2*avg (fun i => β i*degree s i) := by
  have hfirst : pairAvg (fun i j => s.A i j*β i) = avg (fun i => β i*degree s i) := by
    unfold pairAvg degree
    congr 1
    funext i
    simp_rw [mul_comm (s.A i _) (β i)]
    exact avg_mul _ _
  have hsecond : pairAvg (fun i j => s.A i j*β j) = avg (fun i => β i*degree s i) := by
    rw [← pairAvg_swap]
    simpa only [s.symm] using hfirst
  simp_rw [mul_add]
  rw [pairAvg_add, hfirst, hsecond]; ring

lemma torque_pair (s : Far.St V) (τ : V → ℝ) :
    pairAvg (fun i j => s.A i j*((τ i-τ j)*Real.sin (s.θ j-s.θ i))) = 0 := by
  have hfirst : pairAvg (fun i j => s.A i j*(τ i*Real.sin (s.θ j-s.θ i))) = 0 := by
    have he : (fun i j => s.A i j*(τ i*Real.sin (s.θ j-s.θ i))) =
        fun i j => τ i*(s.A i j*Real.sin (s.θ j-s.θ i)) := by funext i j; ring
    rw [he]
    simp only [pairAvg, avg_mul]
    change avg (fun i => τ i*torque s i) = 0
    simp_rw [law_torque, mul_zero]
    simp [avg]
  have he : pairAvg (fun i j => s.A i j*(τ j*Real.sin (s.θ j-s.θ i))) = 0 := by
    rw [← pairAvg_swap]
    have hf : (fun i j => s.A j i*(τ i*Real.sin (s.θ i-s.θ j))) =
        fun i j => (-1:ℝ)*(s.A i j*(τ i*Real.sin (s.θ j-s.θ i))) := by
      funext i j
      rw [s.symm j i, show s.θ i-s.θ j = -(s.θ j-s.θ i) by ring, Real.sin_neg]
      ring
    rw [hf, pairAvg_mul, hfirst, mul_zero]
  have hf : (fun i j => s.A i j*((τ i-τ j)*Real.sin (s.θ j-s.θ i))) =
      fun i j => s.A i j*(τ i*Real.sin (s.θ j-s.θ i))+
        (-1:ℝ)*(s.A i j*(τ j*Real.sin (s.θ j-s.θ i))) := by funext i j; ring
  rw [hf, pairAvg_add, pairAvg_mul, hfirst, he]; ring

noncomputable def kernel {κ : Type} [Fintype κ] (s : Far.St V)
    (β τ : V → ℝ) (v : V → κ → ℝ) (i j : V) : ℝ :=
  β i+β j+(τ i-τ j)*Real.sin (s.θ j-s.θ i)+
    (∑ k, (v i k-v j k)^2)*Real.cos (s.θ j-s.θ i)

lemma kernel_identity {κ : Type} [Fintype κ] (s : Far.St V)
    (β τ : V → ℝ) (v : V → κ → ℝ) :
    pairAvg (fun i j => s.A i j*kernel s β τ v i j) =
      2*avg (fun i => β i*degree s i)+2*∑ k, hessian s (fun i => v i k) := by
  have hf : (fun i j => s.A i j*kernel s β τ v i j) = fun i j =>
      s.A i j*(β i+β j)+s.A i j*((τ i-τ j)*Real.sin (s.θ j-s.θ i))+
        ∑ k, s.A i j*Real.cos (s.θ j-s.θ i)*(v i k-v j k)^2 := by
    funext i j
    unfold kernel
    rw [mul_add, ← mul_sum]
    ring
  rw [hf, pairAvg_add, pairAvg_add, degree_pair, torque_pair, add_zero, pairAvg_sum]
  congr 1
  simp only [hessian, mul_sum, ← mul_assoc]
  norm_num

lemma kernel_lower {κ : Type} [Fintype κ] (s : Far.St V) {m : ℝ}
    (hd : DegreeGE s m) (β τ : V → ℝ) (v : V → κ → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    2*m*avg β ≤ pairAvg (fun i j => s.A i j*kernel s β τ v i j) := by
  rw [kernel_identity]
  have hb : m*avg β ≤ avg (fun i => β i*degree s i) := by
    rw [← avg_mul]
    apply avg_mono; intro i
    nlinarith [mul_nonneg (hβ i) (sub_nonneg.mpr (hd i))]
  have hh : 0 ≤ ∑ k, hessian s (fun i => v i k) := sum_nonneg fun k _ => law_hessian s _
  linarith

/-- Pointwise removal of bounded links requires a nonnegative majorant. -/
lemma link_majorant {P K R : ℝ} (hP : 0 ≤ P) (hP1 : P ≤ 1)
    (hR : 0 ≤ R) (hKR : K ≤ R) : P*K ≤ R := by
  by_cases hK : 0 ≤ K
  · exact (mul_le_of_le_one_left hK hP1).trans hKR
  · have : P*K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP (le_of_not_ge hK)
    exact this.trans hR

/-- The common signed-kernel inequality, FRONTEND (3), with finite Euclidean fields. -/
theorem signed_kernel {κ : Type} [Fintype κ] (s : Far.St V) {m : ℝ}
    (hd : DegreeGE s m) (β τ : V → ℝ) (v : V → κ → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (J R : V → V → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hKR : ∀ i j, kernel s β τ v i j+J i j ≤ R i j) :
    m*avg β+(1/2)*pairAvg (fun i j => s.A i j*J i j) ≤ (1/2)*pairAvg R := by
  have hlo := kernel_lower s hd β τ v hβ
  have hup := pairAvg_mono (fun i j =>
    link_majorant (s.nonneg i j) (s.le_one i j) (hR i j) (hKR i j))
  simp_rw [mul_add] at hup
  rw [pairAvg_add] at hup
  linarith

end Kuramoto.Mu0
