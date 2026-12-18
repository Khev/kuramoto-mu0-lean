import Kuramoto.Near.U1GramData
import Kuramoto.Near.Mixed
/-! PROVED. The real LDL pivots give an explicit four-coordinate Gram factor. -/
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000

def gramQ (V r t : ℝ) (i j : Fin 4) : ℝ :=
  ![![q00 V r t,q01 V r t,q02 V r t,q03 V r t],
    ![q01 V r t,q11 V r t,q12 V r t,q13 V r t],
    ![q02 V r t,q12 V r t,q22 V r t,q23 V r t],
    ![q03 V r t,q13 V r t,q23 V r t,q33 V r t]] i j

def gramFactor (V r t : ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  ![![Real.sqrt (2*q00 V r t),0,0,0],
    ![q01 V r t/q00 V r t*Real.sqrt (2*q00 V r t),
      Real.sqrt (2*s11 V r t),0,0],
    ![q02 V r t/q00 V r t*Real.sqrt (2*q00 V r t),
      s12 V r t/s11 V r t*Real.sqrt (2*s11 V r t),
      Real.sqrt (2*t22 V r t),0],
    ![q03 V r t/q00 V r t*Real.sqrt (2*q00 V r t),
      s13 V r t/s11 V r t*Real.sqrt (2*s11 V r t),
      t23 V r t/t22 V r t*Real.sqrt (2*t22 V r t),
      Real.sqrt (2*lastPivot V r t)]] i

theorem gram_factor {V r t : ℝ} (hh : Assumptions V r t) (i j : Fin 4) :
    (∑ k, gramFactor V r t i k*gramFactor V r t j k) = 2*gramQ V r t i j := by
  obtain ⟨h0,h1,h2,h3⟩ := gram_pivots hh
  have h0s := Real.sq_sqrt (by positivity : 0 ≤ 2*q00 V r t)
  have h1s := Real.sq_sqrt (by positivity : 0 ≤ 2*s11 V r t)
  have h2s := Real.sq_sqrt (by positivity : 0 ≤ 2*t22 V r t)
  have h3s := Real.sq_sqrt (by positivity : 0 ≤ 2*lastPivot V r t)
  ring_nf at h0s h1s h2s h3s
  have d11 := s11_eq V r t
  have d12 := s12_eq V r t
  have d13 := s13_eq V r t
  have d22 := s22_eq V r t
  have d23 := s23_eq V r t
  have d33 := s33_eq V r t
  have e22 := t22_eq V r t
  have e23 := t23_eq V r t
  have e33 := t33_eq V r t
  have f33 := lastPivot_eq V r t
  fin_cases i <;> fin_cases j <;>
    simp only [gramFactor,gramQ,Fin.sum_univ_four,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ,Fin.reduceFinMk,Function.comp_apply,
      zero_mul,mul_zero,zero_add,add_zero]
  all_goals
    ring_nf
    try simp only [h0s,h1s,h2s,h3s]
    try field_simp [h0.ne',h1.ne',h2.ne']
    try ring
  all_goals
    have c11 : q01 V r t^2/q00 V r t+s11 V r t=q11 V r t := by rw [d11];ring
    have c12 : q01 V r t*q02 V r t/q00 V r t+s12 V r t=q12 V r t := by rw [d12];ring
    have c13 : q01 V r t*q03 V r t/q00 V r t+s13 V r t=q13 V r t := by rw [d13];ring
    have c22 : q02 V r t^2/q00 V r t+s12 V r t^2/s11 V r t+t22 V r t=q22 V r t := by rw [e22,d22];ring
    have c23 : q02 V r t*q03 V r t/q00 V r t+s12 V r t*s13 V r t/s11 V r t+t23 V r t=q23 V r t := by rw [e23,d23];ring
    have c33 : q03 V r t^2/q00 V r t+s13 V r t^2/s11 V r t+t23 V r t^2/t22 V r t+lastPivot V r t=q33 V r t := by rw [f33,e33,d33];ring
    field_simp [h0.ne',h1.ne',h2.ne'] at c11 c12 c13 c22 c23 c33
    first | nlinarith only [c11] | nlinarith only [c12] | nlinarith only [c13] | nlinarith only [c22] | nlinarith only [c23] | nlinarith only [c33]


def gramComponent (V r t : ℝ) (x : Fin 4 → ℝ) (k : Fin 4) :=
  ∑ i, x i*gramFactor V r t i k

theorem gram_bilinear {V r t : ℝ} (hh : Assumptions V r t) (x y : Fin 4 → ℝ) :
    (∑ k, gramComponent V r t x k*gramComponent V r t y k) =
      2*∑ i, ∑ j, gramQ V r t i j*x i*y j := by
  simp only [gramComponent,sum_mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ k, ∑ j, x i*gramFactor V r t i k*(y j*gramFactor V r t j k)) =
    ∑ j, ∑ k, x i*gramFactor V r t i k*(y j*gramFactor V r t j k) by
      intro i; rw [sum_comm]]
  simp_rw [show ∀ i j k, x i*gramFactor V r t i k*(y j*gramFactor V r t j k) =
    x i*y j*(gramFactor V r t i k*gramFactor V r t j k) by intros; ring,
    ← mul_sum,gram_factor hh]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem gram_nonnegative {V r t : ℝ} (hh : Assumptions V r t) (x : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, gramQ V r t i j*x i*x j := by
  have h : 0 ≤ ∑ k, gramComponent V r t x k*gramComponent V r t x k :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [gram_bilinear hh] at h
  linarith only [h]
end
end Kuramoto.Near.Ultra.AngularData
