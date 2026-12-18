import Kuramoto.Near.M1FieldBounds
namespace Kuramoto.Near.Central.Certificate
open RPoly Finset Mu0 Kuramoto.Near.Tree

def radiusP : P := [-829/1000,829/500]
def denP : P := add [1] (scale (1/4) (square radiusP))
def cosP : P := add [1] (scale (-1/4) (square radiusP))
def pnum : P := mul (mul cosP radiusP) (add (square cosP) (scale (-1) (square radiusP)))
def difference : P := add (mul radiusP (fourthP denP)) (scale (-1) pnum)
def penalty : P := scale (5/4) (mul (square radiusP) (fourthP denP))
def plus : P := add penalty difference
def minus : P := add penalty (scale (-1) difference)
theorem plus_checked : check plus (left tip tip) = true := by decide +kernel
theorem minus_checked : check minus (left tip tip) = true := by decide +kernel

noncomputable section
def pvalue (x : ℝ) := chartC x*x*((chartC x)^2-x^2)/(chartD x)^4
lemma deviation {x : ℝ} (hx : |x| ≤ 829/1000) : |x-pvalue x| ≤ 5/4*x^2 := by
  obtain ⟨t,ht,he⟩ := Kernel.Bernstein.interval_parameter (by norm_num : (-829/1000:ℝ) ≤ 829/1000) (by simpa only [Set.mem_Icc,neg_div] using (abs_le.mp hx) : x ∈ Set.Icc (-829/1000:ℝ) (829/1000))
  have ex : ev radiusP t = x := by simp only [radiusP,ev];push_cast;linarith only [he]
  have ed : ev denP t = chartD x := by simp [denP,square,ev_add,ev_scale,ev_mul,ev,ex,chartD];ring
  have ec : ev cosP t = chartC x := by simp [cosP,square,ev_add,ev_scale,ev_mul,ev,ex,chartC];ring
  have ep : ev pnum t = chartC x*x*((chartC x)^2-x^2) := by
    simp only [pnum,square,ev_mul,ev_add,ev_scale,ex,ec];push_cast;ring
  have e4 : ev (fourthP denP) t = (chartD x)^4 := by
    simp [fourthP,square,ev_mul,ed];ring
  have hp := RPoly.sound plus_checked ht
  have hm := RPoly.sound minus_checked ht
  simp only [plus,minus,penalty,difference,ev_add,ev_scale,ev_mul,square,e4,ex,ep] at hp hm
  norm_num only [Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_one_mul] at hp hm
  have hd := pow_pos (chartD_pos x) 4
  rw [abs_le]
  constructor
  · have h : pvalue x ≤ x+5/4*x^2 := by
      rw [pvalue,div_le_iff₀ hd]
      nlinarith only [hp]
    linarith only [h]
  · have h : x-5/4*x^2 ≤ pvalue x := by
      rw [pvalue,le_div_iff₀ hd]
      nlinarith only [hm]
    linarith only [h]

lemma shifted_error (i : Fin 4) (x p : ℝ) (u : Four)
    (hp : |x-p| ≤ 5/4*x^2) (hu : (∑ j, (u j)^2) ≤ (6/5)^2*x^4) :
    (∑ j : Fin 4, ((if j=i then x else 0)-((if j=i then p else 0)-u j))^2) ≤ (5/2)^2*x^4 := by
  let e := fun j : Fin 4 => if j=i then x-p else 0
  have h (j : Fin 4) : (e j+u j)^2 ≤ 49/25*(e j)^2+49/24*(u j)^2 := by
    nlinarith only [sq_nonneg (24*e j-25*u j)]
  have hs := sum_le_sum (s:=univ) (fun j _ => h j)
  have he : (∑ j, (e j)^2) = (x-p)^2 := by simp [e]
  simp only [sum_add_distrib,← mul_sum,he] at hs
  have he' : (x-p)^2 ≤ (25/16)*x^4 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg (x-p)) hp 2
    rw [sq_abs] at hsq
    nlinarith only [hsq]
  have hfull : (∑ j : Fin 4, ((if j=i then x else 0)-((if j=i then p else 0)-u j))^2) =
      ∑ j, (e j+u j)^2 := by
    apply sum_congr rfl;intro j hj
    unfold e;split_ifs <;> ring
  rw [hfull]
  nlinarith only [hs,he',hu,show 0 ≤ x^4 by positivity]
variable {V : Type} [Fintype V] {θ : V → ℝ}
def retainedY (P : FullSheets θ) (a : V) (u : Four) : Four :=
  fun j => Bounds.I j (P.corner a)*P.p a-u j

lemma actual_error (P : FullSheets θ) (a : V) (u : Four)
    (hu : (∑ j, (u j)^2) ≤ (6/5)^2*(X P a)^4) :
    (∑ j, (chartVec P a j-retainedY P a u j)^2) ≤ (5/2)^2*(X P a)^4 := by
  have hp : pvalue (chart (P.u a)) = P.p a := (chart_p (P.abs_u a)).symm
  have h := deviation (chart_bound (P.abs_u a)).le
  rw [hp] at h
  have h4 : (X P a)^4 = (chart (P.u a))^4 := by
    unfold X
    rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
  rw [h4] at hu ⊢
  convert shifted_error (P.corner a) (chart (P.u a)) (P.p a) u h hu using 1
  apply sum_congr rfl;intro j hj
  simp only [chartVec,retainedY,z,Bounds.I]
  simp only [eq_comm (a:=P.corner a) (b:=j)]
  split_ifs <;> simp only [one_mul,zero_mul]

end
end Kuramoto.Near.Central.Certificate
