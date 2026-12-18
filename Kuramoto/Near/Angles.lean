import Kuramoto.Near.Join
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section

structure Arc where
  c : ℝ
  s : ℝ
  lo : 707/1000 ≤ c
  norm : s^2+c^2 = 1
namespace Arc
variable (a b : Arc)
def q := a.s^2*a.c^2
def A := a.s^2/a.c
def T := -(a.s/a.c)
def C := a.c*b.c+a.s*b.s
def S := a.c*b.s-a.s*b.c
lemma pos : 0 < a.c := by linarith [a.lo]
lemma le1 : a.c ≤ 1 := by nlinarith [a.norm,sq_nonneg a.s]
lemma qp : 0 ≤ a.q := by unfold q; positivity
lemma Ap : 0 ≤ a.A := div_nonneg (sq_nonneg _) a.pos.le
lemma s2 : a.s^2 ≤ 201/100*a.q := by
  unfold q
  have h : 1 ≤ 201/100*a.c^2 := by nlinarith [a.lo]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a.s)]
lemma Ab : a.A ≤ (284/100)*a.q := by
  unfold A q
  rw [div_le_iff₀ a.pos]
  have h : 1 ≤ 284/100*a.c^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 707/1000) a.lo 3
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a.s)]
lemma cb : 1-a.c ≤ (118/100)*a.q := by
  have hc : 1 ≤ 118/100*(1+a.c)*a.c^2 := by
    have he := mul_le_mul (show 1+707/1000 ≤ 1+a.c by linarith [a.lo])
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 707/1000) a.lo 2)
      (sq_nonneg _) (by linarith [a.lo])
    linarith
  unfold q
  rw [show a.s^2 = (1-a.c)*(1+a.c) by nlinarith [a.norm]]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr a.le1)]
lemma Cu : a.C b ≤ 1 := by
  unfold C; nlinarith only [a.norm,b.norm,sq_nonneg (a.s-b.s),sq_nonneg (a.c-b.c)]
lemma Sl : -1 ≤ a.S b := by
  unfold S; nlinarith only [a.norm,b.norm,sq_nonneg (a.s-b.c),sq_nonneg (a.c+b.s)]
lemma Su : a.S b ≤ 1 := by
  unfold S; nlinarith only [a.norm,b.norm,sq_nonneg (a.s+b.c),sq_nonneg (a.c-b.s)]
lemma loss : 1-a.C b ≤ (11/5)*(a.q+b.q) := by
  unfold C
  nlinarith only [mul_nonneg (sub_nonneg.mpr a.le1) (sub_nonneg.mpr b.le1),
    a.cb,b.cb, a.s2,b.s2,a.qp,b.qp,sq_nonneg (a.s+b.s)]
lemma same_eq : (a.T-b.T)*a.S b = a.A*b.c+b.A*a.c-2*a.s*b.s := by
  unfold T S A
  have := a.pos.ne'
  have := b.pos.ne'
  field_simp; ring
lemma same_pos : 0 ≤ (a.T-b.T)*a.S b := by
  have h : a.T-b.T = a.S b/(a.c*b.c) := by
    unfold T S
    have := a.pos.ne'
    have := b.pos.ne'
    field_simp; ring
  rw [h,div_mul_eq_mul_div,← pow_two]
  exact div_nonneg (sq_nonneg _) (mul_pos a.pos b.pos).le
lemma same_bound : (a.T-b.T)*a.S b ≤ 284/100*(a.q+b.q)-2*a.s*b.s := by
  rw [a.same_eq]
  linarith [a.Ab,b.Ab,mul_le_of_le_one_right a.Ap b.le1,mul_le_of_le_one_right b.Ap a.le1]
lemma opp_bound : (a.T-b.T)*(-a.S b)+2*(-a.C b) ≤ -2 := by
  have he : 2*a.c*b.c ≤ 1+a.C b := by
    unfold C; nlinarith only [a.norm,b.norm,sq_nonneg (a.c-b.c),sq_nonneg (a.s+b.s)]
  have hu : a.S b^2+a.C b^2 = 1 := by
    unfold S C
    linear_combination (a.s^2+a.c^2)*b.norm+a.norm
  have hf : (a.T-b.T)*a.S b = (a.S b)^2/(a.c*b.c) := by
    unfold S T
    have := a.pos.ne'
    have := b.pos.ne'
    field_simp; ring
  have h2 : 2*(1-a.C b) ≤ (a.T-b.T)*a.S b := by
    rw [hf,le_div_iff₀ (mul_pos a.pos b.pos)]
    nlinarith only [hu,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (a.Cu b))]
  linarith
lemma adj_eq : (a.T-b.T)*a.C b-a.S b = a.s*b.A-b.s*a.A := by
  unfold T A C S
  have := a.pos.ne'
  have := b.pos.ne'
  field_simp; ring
lemma adj_bound : |(a.T-b.T)*a.C b-a.S b| ≤ 284/100*(a.q*|b.s|+b.q*|a.s|) := by
  rw [a.adj_eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a.Ap,abs_of_nonneg b.Ap]
  linarith [mul_le_mul_of_nonneg_left a.Ab (abs_nonneg b.s),
            mul_le_mul_of_nonneg_left b.Ab (abs_nonneg a.s)]
end Arc
end
end Kuramoto.Near.Bounds
