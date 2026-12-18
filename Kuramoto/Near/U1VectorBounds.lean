import Kuramoto.Near.U1PartnerCosts
import Kuramoto.Near.U1Opposite
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000

def norm2 (v : Fin 2 → ℝ) := ∑ k, v k^2
def dot2 (v w : Fin 2 → ℝ) := ∑ k, v k*w k
lemma norm2_nonnegative (v : Fin 2 → ℝ) : 0 ≤ norm2 v := sum_nonneg fun _ _ => sq_nonneg _
lemma dot2_bound {v w : Fin 2 → ℝ} {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hv : norm2 v ≤ L^2) (hw : norm2 w ≤ D^2) : |dot2 v w| ≤ L*D := by
  have he := sum_mul_sq_le_sq_mul_sq univ v w
  have hm := mul_le_mul hv hw (norm2_nonnegative w) (by positivity : (0:ℝ) ≤ L^2)
  apply le_of_sq_le_sq _ (mul_nonneg hL hD)
  rw [sq_abs,mul_pow]
  exact he.trans hm
lemma norm2_sub (v w : Fin 2 → ℝ) : norm2 (fun k => v k-w k) ≤ 2*norm2 v+2*norm2 w := by
  unfold norm2
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  nlinarith only [sq_nonneg (v 0+w 0),sq_nonneg (v 1+w 1)]
lemma distance_expansion (v r p : Fin 2 → ℝ) :
    norm2 (fun k => v k-p k)=norm2 (fun k => v k-r k)-
      2*dot2 (fun k => v k-r k) (fun k => p k-r k)+norm2 (fun k => p k-r k) := by
  simp only [norm2,dot2,Fin.sum_univ_two]
  ring
lemma distance_lower_general (v w ri rj : Fin 2 → ℝ) :
    norm2 (fun k => ri k-rj k)/3-norm2 (fun k => v k-ri k)-norm2 (fun k => w k-rj k) ≤
      norm2 (fun k => v k-w k) := by
  have h (k : Fin 2) : (ri k-rj k)^2 ≤
      3*(v k-w k)^2+3*(v k-ri k)^2+3*(w k-rj k)^2 := by
    nlinarith only [sq_nonneg ((v k-w k)+(v k-ri k)),
      sq_nonneg ((v k-w k)-(w k-rj k)),sq_nonneg ((v k-ri k)+(w k-rj k))]
  have he := add_le_add (h 0) (h 1)
  simp only [norm2,Fin.sum_univ_two]
  linarith only [he]

/-- Coarser partner scalar errors allow both Q and D partners without changing the budgets. -/
lemma extended_error_budget {τ βc τc l2 uz z2 y : ℝ}
    (hβ : βc ≤ 100*y^2) (hτc : |τc+y| ≤ 100*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|) :
    βc+|τc+y|+z2+(1+|τ|+l2)*y^2+2*|uz| *|y| ≤ 246*y^2 := by
  have h1 : (1+|τ|+l2)*y^2 ≤ 19*y^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith only [hτ,hL]
  have h2 : 2*|uz| *|y| ≤ 18*y^2 := by
    have h := mul_le_mul_of_nonneg_right hU (abs_nonneg y)
    nlinarith only [h,sq_abs y]
  linarith only [hβ,hτc,hZ,h1,h2]

lemma extended_large_cost {β τ βc τc l2 uz z2 D y t : ℝ}
    (ht : 1/10 < |t|) (hy : |y| ≤ 1) (hL0 : 0 ≤ l2) (hZ0 : 0 ≤ z2)
    (hβ : βc ≤ 100*y^2) (hτc : |τc+y| ≤ 100*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|) :
    Star.partnerKernel β τ βc τc l2 uz z2 D y ≤
      Star.referenceKernel β τ l2 D+600*|t| *|y|+6000*y^2 := by
  have he := Star.partner_error (β:=β) (τ:=τ) (βc:=βc) (τc:=τc) (uz:=uz) (D:=D) hL0 hZ0 hy
  have hb := extended_error_budget hβ hτc hZ hτ hL hU
  have hl := Star.linear_global (D:=D) hτ hL0 hL hU
  have hp := mul_le_mul_of_nonneg_right ht.le (abs_nonneg y)
  nlinarith only [he,hb,hl,hp,sq_nonneg y,mul_nonneg (abs_nonneg t) (abs_nonneg y)]

lemma extended_small_cost {β τ βc τc l2 uz z2 D y t : ℝ}
    (hy : |y| ≤ 1) (hL0 : 0 ≤ l2) (hZ0 : 0 ≤ z2)
    (hβ : βc ≤ 100*y^2) (hτc : |τc+y| ≤ 100*y^2) (hZ : z2 ≤ 9*y^2)
    (hτ : |τ| ≤ 9) (hL : l2 ≤ 9) (hU : |uz| ≤ 9*|y|)
    (hg : |(1-l2)*Real.sin D+τ*Real.cos D| ≤ 20*|t|)
    (hu : |uz*Real.cos D| ≤ 20*(|t| *|y|)) :
    Star.partnerKernel β τ βc τc l2 uz z2 D y ≤
      Star.referenceKernel β τ l2 D+200*|t| *|y|+6000*y^2 := by
  have he := Star.partner_error (β:=β) (τ:=τ) (βc:=βc) (τc:=τc) (uz:=uz) (D:=D) hL0 hZ0 hy
  have hb := extended_error_budget hβ hτc hZ hτ hL hU
  have h1 : ((1-l2)*Real.sin D+τ*Real.cos D)*y ≤ 20*|t| *|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg y)
  have h2 : -2*uz*Real.cos D ≤ 40*(|t| *|y|) := by
    have h' := neg_le_abs (uz*Real.cos D)
    nlinarith only [hu,h']
  unfold Star.linearPartner at he
  nlinarith only [he,hb,h1,h2,mul_nonneg (abs_nonneg t) (abs_nonneg y),sq_nonneg y]
end
end Kuramoto.Near.Ultra.AngularData
