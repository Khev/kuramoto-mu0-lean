import Kuramoto.P3.SingularChart

/-! PROVED. Opposite signed pieces give an isotropic direction.
The cubic, its directional derivative, and the next slope are each affine
on a suitable family of lines. -/
open MeasureTheory Metric Filter Set Finset
open scoped ENNReal Topology
namespace Kuramoto.P3.RigidProfile
variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : RigidProfile I X) (D : P.Directions)

noncomputable def polar (v x : X) := ∑ i, 2 * P.sign i * P.mass i * P.rel i v * P.rel i x

lemma quad_expand (x v : X) (t : ℝ) :
    P.quad (x+t • v) = P.quad x + t*P.polar v x + t^2*P.quad v := by
  simp only [quad,polar,map_add,map_smul,smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _; ring

lemma polar_expand (x v w : X) (t : ℝ) :
    P.polar v (x+t • w)=P.polar v x + t*P.polar v w := by
  simp only [polar,map_add,map_smul,smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _; ring

include D in
lemma isotropic (hm : ∀ i, 0 < P.mass i)
    {i j : I} (hi : P.sign i=1) (hj : P.sign j= -1) :
    ∃ v w, P.quad v=0 ∧ P.polar v w≠0 := by
  classical
  have hn : i≠j := by intro h; subst j; linarith
  let u := Real.sqrt (P.mass j)
  let r := Real.sqrt (P.mass i)
  let v := u • D.ydir i + r • D.ydir j
  have hv (k) : P.rel k v = (if k=i then u else 0) + (if k=j then r else 0) := by
    simp [v,D.yy,mul_ite]
  refine ⟨v,D.ydir i,?_,?_⟩
  · have h (k) : P.sign k*P.mass k*(P.rel k v)^2 =
        (if k=i then P.mass i*u^2 else 0)+(if k=j then -P.mass j*r^2 else 0) := by
      by_cases hk : k=i
      · subst k; simp [hv,hn,hi]
      by_cases hk' : k=j
      · subst k; simp [hv,hk,hj]
      simp [hv,hk,hk']
    simp only [quad,h,sum_add_distrib]
    simp [u,r,Real.sq_sqrt (hm i).le,Real.sq_sqrt (hm j).le,mul_comm]
  · have hu : 0 < u := Real.sqrt_pos.mpr (hm j)
    simp [polar,D.yy,mul_ite,hv,hn,hi,hu.ne',(hm i).ne']

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure]

include D in
lemma cubic_integral (hm : ∀ i, 0 < P.mass i)
    {i j : I} (hi : P.sign i=1) (hj : P.sign j= -1) (R : ℝ) :
    (∫⁻ x in ball (0:X) R, singular (P.cubic x) ∂μ) < ∞ := by
  obtain ⟨v,w,hv,hw⟩ := P.isotropic D hm hi hj
  apply singular_of_affine μ (g := P.quad) _ D.bdir _ _ R
  · unfold cubic quad; fun_prop
  · intro x t; simp [cubic,quad,D.bb,D.yb]; ring
  refine singular_of_affine μ (g := P.polar v) ?_ v ?_ ?_
  · unfold quad; fun_prop
  · intro x t; rw [P.quad_expand,hv]; ring
  refine singular_of_affine μ (g := fun _ => P.polar v w) ?_ w ?_ ?_
  · unfold polar; fun_prop
  · intro x t; exact P.polar_expand x v w t
  intro S
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (singular_finite hw) measure_ball_lt_top

include D in
theorem singular_integral (hm : ∀ i, 0 < P.mass i)
    {i j : I} (hi : P.sign i=1) (hj : P.sign j= -1) :
    ∃ r > (0:ℝ), (∫⁻ x in ball (0:X) r, singular (P.val x) ∂μ) < ∞ := by
  have hc : ContDiff ℝ 1 (P.change D) := by unfold change b y; fun_prop
  have h0 : P.change D 0=0 := by simp [change,b,y]
  simpa only [P.change_cubic D] using
    local_pullback μ hc h0 (P.change_deriv D) (g := fun x => singular (P.cubic x))
      (P.cubic_integral D μ hm hi hj 1)

end Kuramoto.P3.RigidProfile
