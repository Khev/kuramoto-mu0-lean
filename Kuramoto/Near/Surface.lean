import Kuramoto.Near.Blend
import Kuramoto.Near.Middle
namespace Kuramoto.Near.Middle
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] [Nonempty V] {s : Far.St V}

def maxcoord (j : Fin 4) (x : Vec) := if j=1 then x.1 else x.2.1
def totalWC (x : Vec) := 1-x.1-x.2.1
def debit (j : Fin 4) (x : Vec) := maxcoord j x*(m-maxcoord j x) - (totalWC x)^2/2

/-- The tilt contributes only to the affine part. The two width endpoints
    may have different affine costs, including the W14 correction. -/
structure Surface where
  aff : Central.Bill
  fee : ℝ
def Surface.val (p : Surface) (j : Fin 4) (x : Vec) :=
  p.aff.eval x + p.fee * debit j x

lemma average_sq (t f : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    (∑ i, t i * f i)^2 ≤ ∑ i, t i * (f i)^2 := by
  let u := ∑ i, t i * f i
  have h : 0 ≤ ∑ i, t i*(f i^2-2*f i*u+u^2) :=
    sum_nonneg fun i _ => mul_nonneg (ht i) (by linarith only [sq_nonneg (f i-u)])
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_assoc,
    mul_right_comm (t _) 2,← sum_mul,hs] at h
  unfold u at h
  linarith only [h]

lemma max_mix (t : I → ℝ) (x : I → Vec) (j : Fin 4) :
    maxcoord j (∑ i, t i • x i) = ∑ i, t i * maxcoord j (x i) := by
  by_cases h : j = 1 <;> simp [maxcoord,h,Prod.fst_sum,Prod.snd_sum]

lemma wc_mix (t : I → ℝ) (x : I → Vec) (hs : ∑ i, t i = 1) :
    totalWC (∑ i, t i • x i) = ∑ i, t i * totalWC (x i) := by
  simp [totalWC,Prod.fst_sum,Prod.snd_sum,mul_sub,sum_sub_distrib,hs]

lemma debit_mix (t : I → ℝ) (x : I → Vec) (j : Fin 4)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    ∑ i, t i * debit j (x i) ≤ debit j (∑ i, t i • x i) := by
  unfold debit
  rw [max_mix,wc_mix t x hs]
  have a := average_sq t (fun i => maxcoord j (x i)) ht hs
  have b := average_sq t (fun i => totalWC (x i)) ht hs
  simp only [mul_sub,sum_sub_distrib,mul_div_assoc',← sum_div,← mul_assoc,← sum_mul]
  simp only [pow_two] at a
  simp only [← mul_assoc] at a
  linarith only [a,b]

lemma Surface.mix (t : I → ℝ) (x : I → Vec) (j : Fin 4) (p : Surface) (hp : 0 ≤ p.fee)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    ∑ i, t i * p.val j (x i) ≤ p.val j (∑ i, t i • x i) := by
  have he : p.aff.eval (∑ i, t i • x i) = ∑ i, t i*p.aff.eval (x i) := by
    simp only [Central.Bill.eval,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    simp_rw [mul_left_comm p.aff.a (t _),mul_left_comm p.aff.b (t _),mul_left_comm p.aff.d (t _)]
    simp only [← sum_mul,hs,one_mul]
  simp only [val,he,mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (t _) p.fee,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (debit_mix t x j ht hs) hp)

def lo (b : Box) : ℝ := (b.lo/10000:ℝ)^2
def hi (b : Box) : ℝ := (b.hi/10000:ℝ)^2

lemma interpolate {b : Box} {x : Vec} {h : ℝ} (hc : b.Contains x h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ h^2 = (1-t)*lo b+t*hi b := by
  obtain ⟨ha,hb,_⟩ := hc
  have hn : 0 ≤ h := by linarith [Nat.cast_nonneg (α:=ℝ) b.lo]
  have ha' : lo b ≤ h^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hb' : h^2 ≤ hi b := pow_le_pow_left₀ hn (by linarith) 2
  rcases (ha'.trans hb').eq_or_lt with e|e
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  refine ⟨(h^2-lo b)/(hi b-lo b),div_nonneg (sub_nonneg.mpr ha') (sub_pos.mpr e).le,
    (div_le_one (sub_pos.mpr e)).mpr (by linarith),?_⟩
  have := sub_ne_zero.mpr e.ne'
  field_simp; ring
end
end Kuramoto.Near.Middle
