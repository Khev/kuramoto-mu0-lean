import LeanFar.Legacy
import Kuramoto.P2.CapsBounds

/-! PROVED: analytic starting cap rows for every positive-defect fractional state. -/
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma analytic_first (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    ‖s.rho 1‖^2 ≤ (3071/10000:ℝ)^2 := by
  have hf := P2.Caps.state_first_order s (mu := (6929/10000:ℝ))
    (by norm_num) (by norm_num) (degree_sum s hd) hD
  change ‖s.rho 1‖ ≤ 1-(6929/10000:ℝ) at hf
  nlinarith [norm_nonneg (s.rho 1)]

lemma analytic_quartic (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    (1-2*‖s.rho 1‖^2+‖s.rho 2‖^2)^2 ≤
      16*(3071/10000:ℝ)^2 - 8*‖s.rho 1‖^2*(1-‖s.rho 2‖) := by
  have hf := P2.Caps.state_quartic s (mu := (6929/10000:ℝ))
    (by norm_num) (by norm_num) (degree_sum s hd) hD
  simpa only [rho_order, show (1-(6929/10000:ℝ)) = (3071/10000:ℝ) by norm_num] using hf

lemma analytic_order (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    2*‖s.rho 1‖^2+(2-12*(3071/10000:ℝ)^2)*‖s.rho 2‖^2 ≤
      16*(3071/10000:ℝ)^2-1 := by
  have hf := P2.Caps.state_order s (mu := (6929/10000:ℝ))
    (by norm_num) (by norm_num) (degree_sum s hd) hD
  simpa only [rho_order, show (1-(6929/10000:ℝ)) = (3071/10000:ℝ) by norm_num] using hf

/-- The exact second initial cap used by highmid.invariant_caps, prior to SDP projection. -/
lemma analytic_second (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    ‖s.rho 2‖^2 ≤ (16*(3071/10000:ℝ)^2-1)/(2-12*(3071/10000:ℝ)^2) := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2-12*(3071/10000:ℝ)^2)).mpr
  have ho := analytic_order s hd hD
  nlinarith only [ho,sq_nonneg ‖s.rho 1‖]

lemma analytic_quartic_row (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ)
    {h : ℝ} (hy : ‖s.rho 2‖ ≤ h) :
    0 ≤ 16*(3071/10000:ℝ)^2-(1-2*‖s.rho 1‖^2+‖s.rho 2‖^2)^2-
      8*(1-h)*‖s.rho 1‖^2 := by
  have hq := analytic_quartic s hd hD
  have hp := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg ‖s.rho 1‖)
  nlinarith only [hq,hp]

#print axioms analytic_first
#print axioms analytic_second
#print axioms analytic_quartic_row
end Kuramoto.Mu0.LeanFar
