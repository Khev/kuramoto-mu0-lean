import Mathlib

/-! PROVED: Appendix D.6 absorption, including zero variance and zero stray mass.
All geometric inputs are explicit; this module does not claim a graph exclusion. -/
namespace Kuramoto.P2.NearMain

lemma cross_absorbed {B E S V J z : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hdet : S ≤ 4*B*E)
    (hz : z^2 ≤ S*V*J) : z ≤ B*V+E*J := by
  have hp := mul_nonneg (sub_nonneg.mpr hdet) (mul_nonneg hV hJ)
  have hsum : 0 ≤ B*V+E*J := by positivity
  have hsq : z^2 ≤ (B*V+E*J)^2 := by
    nlinarith only [hp, hz, sq_nonneg (B*V-E*J)]
  nlinarith only [hsq, hsum, sq_nonneg (z-(B*V+E*J))]

lemma sqrt_cross_absorbed {B E S V J : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hS : 0 ≤ S) (hV : 0 ≤ V) (hJ : 0 ≤ J) (hdet : S ≤ 4*B*E) :
    Real.sqrt (S*V*J) ≤ B*V+E*J := by
  apply cross_absorbed hB hE hV hJ hdet
  rw [Real.sq_sqrt (by positivity)]

/-- The final coercivity step, with the D4 comparison included. -/
theorem absorption {Q D V J b B E S C d z : ℝ}
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hC : 0 < C) (hd : 0 ≤ d)
    (hb : C^2*b ≤ 4*J) (hD : D ≤ 16*V+4*b)
    (hB : 0 ≤ B-16*d) (hE : 0 ≤ E-16*d/C^2)
    (hdet : S ≤ 4*(B-16*d)*(E-16*d/C^2))
    (hz : z^2 ≤ S*V*J) (hQ : Q ≤ -B*V-E*J+z) : Q ≤ -d*D := by
  have hc2 : 0 < C^2 := sq_pos_of_pos hC
  have ha := cross_absorbed hB hE hV hJ hdet hz
  have hj : 4*b ≤ 16*J/C^2 := by
    apply (le_div_iff₀ hc2).mpr
    nlinarith only [hb]
  have hid : (E-16*d/C^2)*J = E*J-d*(16*J/C^2) := by ring
  have hm := mul_nonneg hd (sub_nonneg.mpr hj)
  have hmD := mul_nonneg hd (sub_nonneg.mpr hD)
  nlinarith only [ha, hQ, hid, hm, hmD]

/-- Sum the error estimates before applying the determinant test. -/
lemma collect_errors {Q V J b c K gamma beta C s z : ℝ}
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hb : 0 ≤ b) (hbu : b ≤ beta)
    (hK : 0 ≤ K) (hC : 0 < C) (hs : 0 ≤ s)
    (hmass : C^2*b ≤ 4*J)
    (hsum : s ≤ 2*J/C^2)
    (hQ : Q ≤ -c*V-2*gamma*J+z+8*Real.sqrt 2*b*s+K*b*V+4*b^2) :
    Q ≤ -(c-K*beta)*V-
      (2*gamma-16*(Real.sqrt 2+1)*beta/C^2)*J+z := by
  have hc2 : 0 < C^2 := sq_pos_of_pos hC
  have hbeta : 0 ≤ beta := hb.trans hbu
  have h1 : 8*Real.sqrt 2*b*s ≤ 16*Real.sqrt 2*beta*J/C^2 := by
    calc
      _ ≤ 8*Real.sqrt 2*beta*(2*J/C^2) := by gcongr
      _ = _ := by ring
  have h2 : 4*b^2 ≤ 16*beta*J/C^2 := by
    have hm := mul_nonneg hb (sub_nonneg.mpr hmass)
    have hm' := mul_nonneg hJ (sub_nonneg.mpr hbu)
    apply (le_div_iff₀ hc2).mpr
    nlinarith only [hm, hm']
  have h3 : K*b*V ≤ K*beta*V := by gcongr
  have hid : -(c-K*beta)*V-(2*gamma-16*(Real.sqrt 2+1)*beta/C^2)*J+z =
      -c*V-2*gamma*J+z+16*Real.sqrt 2*beta*J/C^2+K*beta*V+16*beta*J/C^2 := by ring
  rw [hid]
  linarith only [hQ, h1, h2, h3]

/-- Cauchy--Schwarz for the actual finite weighted cross term, with no square roots
in its hypotheses and no division by the stray mass. -/
lemma weighted_cross_sq {ι : Type*} (s : Finset ι) (x a r : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i*a i*r i)^2 ≤
      (∑ i ∈ s, x i*a i^2)*(∑ i ∈ s, x i*r i^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hx i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hx i hi) (sq_nonneg _))
  intro i hi
  exact le_of_eq (by ring)

lemma weighted_cross {ι : Type*} (s : Finset ι) (x a r : ι → ℝ)
    {S V J : ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (ha : (∑ i ∈ s, x i*a i^2) ≤ S)
    (hr : (∑ i ∈ s, x i*r i^2) ≤ J) :
    (Real.sqrt V * ∑ i ∈ s, x i*a i*r i)^2 ≤ S*V*J := by
  have ha0 : 0 ≤ ∑ i ∈ s, x i*a i^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hx i hi) (sq_nonneg _)
  have hr0 : 0 ≤ ∑ i ∈ s, x i*r i^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hx i hi) (sq_nonneg _)
  have hS : 0 ≤ S := ha0.trans ha
  have hp := weighted_cross_sq s x a r hx
  have hprod : (∑ i ∈ s, x i*a i^2)*(∑ i ∈ s, x i*r i^2) ≤ S*J := by gcongr
  rw [mul_pow, Real.sq_sqrt hV]
  nlinarith only [mul_nonneg hV (sub_nonneg.mpr (hp.trans hprod))]

end Kuramoto.P2.NearMain
