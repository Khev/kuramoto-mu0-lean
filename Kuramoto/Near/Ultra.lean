import Kuramoto.Near.Small
/-! PROVED. U1 algebra, with qStar itself and an exact rational
    function of that root for the positive quadratic root w. -/
namespace Kuramoto.Near.Ultra
open Mu0
noncomputable section
set_option maxHeartbeats 3000000

def N (q : ℝ) := 5*q^4+20*q^3+8*q^2-1
def w : ℝ := N qStar / (4*(1-qStar)*(qStar+1)^3)
def ell := 1+qStar-(1-qStar)*w/2
def la := (1-qStar)*w/2
def lb := -(1+qStar)+(1-qStar)/w
def b := (1+(1-qStar)*ell/w)/(1+qStar)^2
def a := 1-b
def h := a*ell
def c := b*la
def d := b*lb
def G := h-c-d
def x := 2/(7+qStar)
def z := 1-3*x
def J : ℝ := 7/10

lemma q_bounds : 650569166944798/10^15 < qStar ∧ qStar < 650569166944800/10^15 :=
  ⟨root_gt_of_neg qStar_spec.1.1 qStar_spec.2 (by norm_num [qPoly]) (by norm_num),
   lt_root_of_pos qStar_spec.1.1 qStar_spec.2 (by norm_num [qPoly]) (by norm_num)⟩

lemma w_bounds : 139827813402044/10^14 < w ∧ w < 139827813402048/10^14 := by
  have h0 := qStar_spec.1.1
  have h1 := sub_pos.mpr qStar_spec.1.2
  obtain ⟨hl,hr⟩ := q_bounds
  unfold w N
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ (139827813402044:ℝ)/10^14 *
          (4*(1-(650569166944798:ℝ)/10^15)*((650569166944800:ℝ)/10^15+1)^3) := by gcongr
      _ < 5*((650569166944798:ℝ)/10^15)^4+20*((650569166944798:ℝ)/10^15)^3+
          8*((650569166944798:ℝ)/10^15)^2-1 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 5*((650569166944800:ℝ)/10^15)^4+20*((650569166944800:ℝ)/10^15)^3+
          8*((650569166944800:ℝ)/10^15)^2-1 := by gcongr
      _ < (139827813402048:ℝ)/10^14 *
          (4*(1-(650569166944800:ℝ)/10^15)*((650569166944798:ℝ)/10^15+1)^3) := by norm_num
      _ ≤ _ := by gcongr

lemma wp : 0 < w := by linarith [w_bounds.1]
lemma Np : 0 < N qStar := by
  have he := wp
  have := qStar_spec.1.1; have := sub_pos.mpr qStar_spec.1.2
  rw [w,lt_div_iff₀ (by positivity),zero_mul] at he; exact he

lemma quadratic : (1-(1-qStar)^2/2)*w^2 + 2*(1-qStar^2)*w + 2-2*(1+qStar)^2 = 0 := by
  have h1 := sub_pos.mpr qStar_spec.1.2
  have h0 := qStar_spec.1.1
  apply Eq.trans (b:=-(qStar^2-2*qStar-1)*
    (9*qStar^8+72*qStar^7+288*qStar^6+448*qStar^5+470*qStar^4+88*qStar^3-
      208*qStar^2-128*qStar-15)/(32*(1-qStar)^2*(qStar+1)^6))
  · unfold w N; field_simp; ring
  · rw [qStar_octic];ring

lemma norm1 : 2+w^2 = 2*ell^2 := by
  unfold ell; linear_combination quadratic

lemma norm2 : 2+w^2 = 2*la^2+w^2*lb^2 := by
  have h1 := sub_pos.mpr qStar_spec.1.2
  have h0 := qStar_spec.1.1
  have hn := Np
  apply sub_eq_zero.mp
  apply Eq.trans (b:=-(3*qStar^2+2*qStar+1)*
    (9*qStar^8+72*qStar^7+288*qStar^6+448*qStar^5+470*qStar^4+88*qStar^3-
      208*qStar^2-128*qStar-15)/(32*(1-qStar)^2*(qStar+1)^6))
  · unfold la lb w; field_simp; unfold N; ring
  · rw [qStar_octic];ring

lemma denom : 2*lb^2+4*(1+qStar)*lb-(2-2*qStar)*(ell+la+lb)/w = -2*(1+qStar)^2 := by
  have hw := wp
  unfold lb la ell; field_simp; ring
lemma b_eq :
    b = -(2+(2-2*qStar)*ell/w)/(2*lb^2+4*(1+qStar)*lb-(2-2*qStar)*(ell+la+lb)/w) := by
  have h0 := qStar_spec.1.1; have hw := wp
  rw [denom]; unfold b; field_simp

lemma splitA : 1+a*ell^2+b*la^2-2*(1+qStar)*a*ell+(1-qStar)*G*w/2 = 0 := by
  have h1 := sub_pos.mpr qStar_spec.1.2
  have h0 := qStar_spec.1.1
  have hn := Np
  apply Eq.trans (b:=-(9*qStar^8+72*qStar^7+288*qStar^6+448*qStar^5+470*qStar^4+
    88*qStar^3-208*qStar^2-128*qStar-15)/(8*(qStar+1)^2*N qStar))
  · unfold G h c d a b ell la lb w; field_simp; unfold N; ring
  · rw [qStar_octic];ring
lemma splitB : 1+b*lb^2+2*(1+qStar)*b*lb+(1-qStar)*G/w = 0 := by
  have h0 := qStar_spec.1.1; have hw := wp
  unfold G h c d a b ell la lb; field_simp; ring

lemma xz : 0 < x-z := by
  have h0 := qStar_spec.1.1
  unfold z x; field_simp; linarith [qStar_spec.1.2]
lemma threshold : mu0 = x+2*z := by
  have h0 := qStar_spec.1.1
  unfold z x mu0; field_simp; ring
def ra := 1/4+h^2/a+c^2/b
def rb := 1/4+d^2/b
def rc := 3/4+2*c*d/b
def kap := 2*h+(J-G*w)/2-2*(h-c)
def cube := (1+w)*(ra+rb*w^2+rc*w)
def kb := (cube-ra-x*kap/(x-z))/w^3
def delta := w^3*kb-cube
lemma cubic : x*kap+(x-z)*(delta+ra) = 0 := by
  unfold delta kb
  rw [mul_div_cancel₀ _ (pow_pos wp 3).ne']
  have := xz; field_simp;ring
end
end Kuramoto.Near.Ultra
