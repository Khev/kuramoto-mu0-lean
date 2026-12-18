import Kuramoto.P3.EdgeDynamics

/-! PROVED. A static rigid trace certificate gives the nonlinear weight for
the finite Kuramoto edge sum. No displaced-point estimates are inputs. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3.EdgeFrame
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (F : EdgeFrame ι X Z)

noncomputable def corrected (s : ℝ) (x : X) (z : Z) := F.energy x z + s*F.reg x
noncomputable def logJacRate (x : X) (z : Z) (S : X →L[ℝ] Z) := -(F.traceXX x z+F.traceXZ x z S)

private lemma fiber_young {K P U d q : ℝ} (hk : 0 < K)
    (h : U ≤ P+q*d-(2/K)*d^2) : U ≤ P+K*q^2-d^2/K := by
  have hh := sq_nonneg (K*q-d)
  field_simp [ne_of_gt hk] at h ⊢
  nlinarith only [h,hh,sq_nonneg (K*q+d)]

/-- The only nonlinear input on the rigid plane is the pair of static rigid
inequalities. The full flow, slice corrections, and time derivative are computed. -/
theorem nonlinear_network_weight (hb : F.rowsBounded) (hf : F.squareRows) (he : F.gx 0 0=0)
    {lam κ C R : ℝ} (hlam : 0 < lam) (hκ : 0 ≤ κ) (hgap : κ < 3/4) (hR : 0 < R)
    (hspec : ∀ z, lam*‖z‖^2 ≤ F.stiffForm z)
    (hrigid : ∀ x : X, ‖x‖ ≤ R → F.energy x 0 * ‖x‖ ≤ C*‖F.gx x 0‖^2 ∧
        F.energy x 0 * F.traceXX x 0 ≤ κ*‖F.gx x 0‖^2) :
    ∃ s > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (x : ℝ → X) (z : ℝ → Z) (t : ℝ) (S : X →L[ℝ] Z),
      ‖x t‖ ≤ ρ → ‖z t‖ ≤ ρ → ‖S‖ ≤ s → 0 < F.energy (x t) (z t) →
      HasDerivAt x (-F.gx (x t) (z t)) t → HasDerivAt z (-F.gz (x t) (z t)) t →
      ∃ D, HasDerivAt (fun u => F.corrected s (x u) (z u)) D t ∧
        0 ≤ F.corrected s (x t) (z t)*F.logJacRate (x t) (z t) S-(3/4:ℝ)*D := by
  let N : ℝ := 8*(Fintype.card ι : ℝ)
  let K := max 1 (max N (max C (8/lam)))
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 1 ≤ K := le_max_left _ _
  have hk : 0 < K := by linarith
  have hNK : N ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hCK : C ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hlamK : 8/lam ≤ K := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨s, hs, hs1, hb1, hb2, hb3⟩ := stiff_weight_budget_exists hK hκ hgap
  let b := s/(4*K^2)
  have hbpos : 0 < b := div_pos hs (by positivity)
  let ρ := min R (min s (min (b^2) (lam/(4*K))))
  have hρ : 0 < ρ := lt_min hR (lt_min hs (lt_min (sq_pos_of_pos hbpos) (by positivity)))
  have rR : ρ ≤ R := min_le_left .. 
  have rs : ρ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have rb : ρ ≤ b^2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have rlam : ρ ≤ lam/(4*K) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨s,hs,ρ,hρ,?_⟩
  intro x z t S hx hz hS hU hxd hzd
  let r := ‖x t‖
  let d := ‖z t‖
  let a := ‖F.gx (x t) 0‖
  let v := ‖F.gx (x t) (z t)‖
  let q := ‖F.gz (x t) (z t)‖
  let P := F.energy (x t) 0
  let U := F.energy (x t) (z t)
  let T := F.traceXX (x t) 0
  let L := F.logJacRate (x t) (z t) S
  have ha : 0 ≤ a := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hrad : 4*K^2*Real.sqrt r ≤ s := by
    have h0 : Real.sqrt r ≤ b := (Real.sqrt_le_iff).mpr ⟨hbpos.le,hx.trans rb⟩
    exact (le_div_iff₀' (by positivity : 0 < 4*K^2)).mp h0
  have hsum : N*(r+d) ≤ lam/2 := by
    have hc := (le_div_iff₀ (by positivity : 0 < 4*K)).mp rlam
    have h0 := mul_le_mul_of_nonneg_left hx hk.le
    have h1 := mul_le_mul_of_nonneg_left hz hk.le
    have h2 := mul_le_mul_of_nonneg_right hNK (add_nonneg hr hd)
    change r ≤ ρ at hx
    change d ≤ ρ at hz
    change K*r ≤ K*ρ at h0
    change K*d ≤ K*ρ at h1
    linarith
  have hback : U ≤ P+K*q^2-d^2/K := by
    apply fiber_young hk
    have h0 := F.fiber_upper hb (x t) (z t)
    change U ≤ P+q*d-F.stiffForm (z t)/2+4*(Fintype.card ι : ℝ)*(r+d)*d^2 at h0
    have h1 := hspec (z t)
    change lam*d^2 ≤ F.stiffForm (z t) at h1
    have h2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg d)
    dsimp only [N] at h2
    have h3 : 2/K ≤ lam/4 := (div_le_iff₀ hk).mpr (by nlinarith only [(div_le_iff₀ hlam).mp hlamK])
    nlinarith only [h0,h1,h2,mul_le_mul_of_nonneg_right h3 (sq_nonneg d)]
  have htrace : |L+T| ≤ K*(d+s*(r+d)) := by
    have h0 := F.trace_shift hb (x t) (z t)
    have h1 := F.trace_slope hb hf (x t) (z t) S
    have h2 := mul_le_mul_of_nonneg_left hS (show 0 ≤ N*(r+d) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hNK (show 0 ≤ d+s*(r+d) by positivity)
    have ha0 := (abs_le.mp h0)
    have ha1 := (abs_le.mp h1)
    change -(N*d) ≤ F.traceXX (x t) (z t)-T ∧ _ at ha0
    change -(N*(r+d)*‖S‖) ≤ F.traceXZ (x t) (z t) S ∧ _ at ha1
    change |-(F.traceXX (x t) (z t)+F.traceXZ (x t) (z t) S)+T| ≤ _
    apply abs_le.mpr
    constructor <;> nlinarith only [ha0.1,ha0.2,ha1.1,ha1.2,h2,h3]
  obtain ⟨B',hB,hBd⟩ := F.reg_hasDerivAt_bound hb hf he hxd
  obtain ⟨hp1,hp2⟩ := hrigid (x t) (hx.trans rR)
  have hEn := F.energy_hasDerivAt hxd hzd
  simp only [inner_neg_right,real_inner_self_eq_norm_sq] at hEn
  refine ⟨_,hEn.add (hB.const_mul s),?_⟩
  apply stiff_weight_of_fiber_bounds (t := Real.sqrt r) (d := d) (v := v) (q := q)
    (a := a) (P := P) (U := U) (T := T) hK hκ hs.le hs1 hb1 hb2 hb3
    (Real.sqrt_nonneg _) hrad (by simpa [Real.sq_sqrt hr] using hx.trans rs) hd (hz.trans rs)
    ha (norm_nonneg _) (norm_nonneg _)
  · rw [Real.sq_sqrt hr]
    exact (F.rigid_force_quadratic hb hf he _).trans (mul_le_mul_of_nonneg_right hNK (sq_nonneg _))
  · rw [Real.sq_sqrt hr]
    exact hp1.trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg _))
  · rw [Real.sq_sqrt hr]
    exact (F.rigid_trace_bound hb hf _).trans (mul_le_mul_of_nonneg_right hNK hr)
  · exact hp2
  · exact hU.le
  · exact hback
  · rw [Real.sq_sqrt hr]
    exact (F.mixed_force hb hf _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNK (add_nonneg hr hd)) hd)
  · rwa [Real.sq_sqrt hr]
  · rw [Real.sq_sqrt hr]; rfl
  · rw [norm_neg] at hBd
    change |B'| ≤ 3*N*a*v at hBd
    have h0 := mul_le_mul_of_nonneg_right hNK (show 0 ≤ 3*a*v by positivity)
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self B').trans hBd) hs.le
    have h2 := mul_le_mul_of_nonneg_left h0 hs.le
    change -(v^2) + -(q^2) + s*B' ≤ _
    nlinarith only [h1,h2]
  · intro h0
    have hr0 : r=0 := by nlinarith only [Real.sq_sqrt hr,h0]
    have hx0 : x t=0 := norm_eq_zero.mp hr0
    simp [P,hx0,energy,angle]

#print axioms nonlinear_network_weight
end Kuramoto.P3.EdgeFrame
