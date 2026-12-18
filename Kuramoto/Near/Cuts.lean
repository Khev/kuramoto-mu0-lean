import Kuramoto.Near.Angles
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section

def I (k j : Fin 4) : ℝ := if j=k then 1 else 0
def opp (j k : Fin 4) : ℝ := if k-j=2 then 1 else 0
def adj (j : Fin 4) : ℝ := 1-I 0 j-I 2 j
def sign (j : Fin 4) := I 1 j-I 3 j
def v (j : Fin 4) (i : Fin 2) : ℝ :=
  if i = 0 then I 1 j + I 2 j else I 2 j + I 3 j
def d (j : Fin 4) : ℝ := if j=0 then 0 else if j=2 then 2 else 1
lemma distance (j k : Fin 4) : (∑ i, (v j i-v k i)^2) = d (k-j) := by
  rw [Fin.sum_univ_two]
  fin_cases j <;> fin_cases k <;> simp only [Fin.sub_def] <;> norm_num [v,I,d]

def ds (j k : Fin 4) (a b : Arc) := (turn (k-j) (a.C b) (a.S b)).2
def dc (j k : Fin 4) (a b : Arc) := (turn (k-j) (a.C b) (a.S b)).1
lemma turn_pair (j k : Fin 4) (a b : Arc) :
    let U := turn j a.c a.s
    let V := turn k b.c b.s
    U.1*V.2-U.2*V.1 = ds j k a b ∧ U.1*V.1+U.2*V.2 = dc j k a b := by
  fin_cases j <;> fin_cases k <;> unfold ds dc <;> simp only [Fin.sub_def] <;>
    norm_num [turn, Arc.C, Arc.S] <;> (try constructor) <;> ring

def tanR (j k : Fin 4) (a b : Arc) :=
  I j k*(284/100*(a.q+b.q)-2*a.s*b.s)+284/100*(a.q*|b.s|+b.q*|a.s|)
lemma tan_bound (j k : Fin 4) (a b : Arc) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*((a.T-b.T)*ds j k a b + d (k-j)*dc j k a b) + 2*(p*opp j k) ≤ tanR j k a b := by
  have hn : 0 ≤ 284/100*(a.q*|b.s|+b.q*|a.s|) := by
    have := a.qp
    have := b.qp
    positivity
  have hr := abs_le.mp (a.adj_bound b)
  have hb : I j k = if k-j = 0 then (1:ℝ) else 0 := by simp [I,sub_eq_zero]
  unfold tanR opp ds dc
  rw [hb]
  generalize k-j = t
  fin_cases t <;> norm_num [turn,d]
  · linarith [mul_le_of_le_one_left (a.same_pos b) hu,a.same_bound b]
  · exact link_majorant hp hu (by linarith only [hn]) (by linarith [hr.2])
  · linarith [mul_le_mul_of_nonneg_left (a.opp_bound b) hp]
  · exact link_majorant hp hu (by linarith only [hn]) (by linarith [hr.1])

def inc (j k : Fin 4) (a b : Arc) :=
  I 0 j * I 0 k + I 2 j * adj k + 11/5 * (I 0 j*a.q*adj k+I 0 j*(adj k*b.q))
lemma incident_bound (j k : Fin 4) (a b : Arc) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*(I 0 j+I 0 k+(sign j-sign k)*ds j k a b) ≤
      inc j k a b + inc k j b a + 2*(p*opp j k) := by
  have hl := mul_le_mul_of_nonneg_left (a.Sl b) hp
  have hr := mul_le_mul_of_nonneg_left (a.Su b) hp
  have hs : p*(1-a.C b) ≤ 11/5*(a.q+b.q) :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (a.Cu b)) hu).trans (a.loss b)
  have ht := mul_le_mul_of_nonneg_left (a.Cu b) hp
  fin_cases j <;> fin_cases k <;> unfold ds inc opp sign adj <;>
    simp only [Fin.sub_def] <;> norm_num [I,turn] <;> linarith

lemma opposite_bound (j k : Fin 4) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*(I 2 j+I 2 k) ≤ I 2 j*(1-I 0 k) + I 2 k*(1-I 0 j) + p*opp j k := by
  fin_cases j <;> fin_cases k <;> unfold opp <;> simp only [Fin.sub_def] <;>
    norm_num [I] <;> linarith
lemma project (j : Fin 4) (a : Arc) :
    I 0 j-I 2 j-118/100*a.q-|a.s| ≤ (turn j a.c a.s).1 := by
  fin_cases j <;> norm_num [turn,I] <;>
    linarith [a.qp, a.le1, a.cb, abs_nonneg a.s, le_abs_self a.s, neg_le_abs a.s]
lemma adj_bounds (j : Fin 4) : 0 ≤ adj j ∧ adj j ≤ 1 := by
  fin_cases j <;> norm_num [adj,I]
end
end Kuramoto.Near.Bounds
