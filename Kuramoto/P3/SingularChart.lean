import Kuramoto.P3.SingularLines
import Kuramoto.P3.RigidProfile

/-! PROVED. Pull back the integrable majorant through the exact sine chart. -/
open MeasureTheory Metric Filter Set Finset
open scoped ENNReal Topology
namespace Kuramoto.P3
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

lemma local_pullback {F : X → X} (hF : ContDiff ℝ 1 F) (h0 : F 0=0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ X) 0)
    {g : X → ℝ≥0∞} (hg : (∫⁻ x in ball (0:X) 1, g x ∂μ) < ∞) :
    ∃ r > (0:ℝ), (∫⁻ x in ball (0:X) r, g (F x) ∂μ) < ∞ := by
  let e := ContinuousLinearEquiv.refl ℝ X
  have hs : HasStrictFDerivAt F (e : X →L[ℝ] X) 0 :=
    hF.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  let A := hs.toOpenPartialHomeomorph F
  have hin : ∀ᶠ x in 𝓝 (0:X), x ∈ A.source :=
    A.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source
  have him : ∀ᶠ x in 𝓝 (0:X), F x ∈ ball (0:X) 1 :=
    hF.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact ball_mem_nhds _ zero_lt_one)
  let d := fderiv ℝ F
  have hc : Continuous (fun x => |(d x).det|) :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  have hdet : ∀ᶠ x in 𝓝 (0:X), 1/2 < |(d x).det| := by
    apply continuousAt_const.eventually_lt hc.continuousAt
    dsimp only [d]
    rw [hd.fderiv]
    change 1/2 < |LinearMap.det (LinearMap.id : X →ₗ[ℝ] X)|
    rw [LinearMap.det_id]; norm_num
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hin.and (him.and hdet))
  let B := ball (0:X) r
  have hi : InjOn F B := A.injOn.mono (fun _ hx => (hsub hx).1)
  have hB : F '' B ⊆ ball (0:X) 1 := image_subset_iff.mpr (fun _ hx => (hsub hx).2.1)
  have h1 : (∫⁻ x in F '' B, g x ∂μ) < ∞ := (lintegral_mono_set hB).trans_lt hg
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ measurableSet_ball
      (fun x _ => (hF.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hi] at h1
  have h2 : (∫⁻ x in B, ENNReal.ofReal (1/2) * g (F x) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ h1
    exact setLIntegral_mono' measurableSet_ball fun x hx =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsub hx).2.2.le) _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
  refine ⟨r,hr,?_⟩
  by_contra! he
  rw [top_le_iff.mp he,ENNReal.mul_top (by positivity)] at h2
  exact lt_irrefl _ h2

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
namespace RigidProfile
variable {I : Type*} [Fintype I] (P : RigidProfile I X)

structure Directions (P : RigidProfile I X) where
  bdir : X
  ydir : I → X
  bb : P.beta bdir=1
  yb : ∀ i, P.rel i bdir=0
  by' : ∀ i, P.beta (ydir i)=0
  yy : ∀ i j, ∀ [Decidable (i=j)], P.rel i (ydir j)=if i=j then 1 else 0

noncomputable def change (D : P.Directions) (x : X) :=
  x + (P.b x-P.beta x) • D.bdir + ∑ i, (P.y x i-P.rel i x) • D.ydir i

noncomputable def quad (x : X) := ∑ i, P.sign i*P.mass i*(P.rel i x)^2
noncomputable def cubic (x : X) := P.beta x*P.quad x

lemma change_cubic (D : P.Directions) (x : X) : P.cubic (P.change D x)=P.val x := by
  classical
  have hb : P.beta (P.change D x) = P.b x := by
    simp [change,D.bb,D.by']
  have hy (i) : P.rel i (P.change D x)=P.y x i := by
    simp [change,D.yb,D.yy,mul_ite]
  simp only [cubic,hb,quad,hy,val,Q]

lemma change_deriv (D : P.Directions) :
    HasFDerivAt (P.change D) (ContinuousLinearMap.id ℝ X) 0 := by
  have hb : HasFDerivAt P.b P.beta 0 := by
    unfold b; simpa using (P.beta.hasFDerivAt (x := 0)).sin
  have hy (i : I) : HasFDerivAt (fun x => P.y x i) (P.rel i) 0 := by
    have ht := (((P.rel i).hasFDerivAt (x := 0)).const_mul (2:ℝ)⁻¹).sin.const_mul 2
    simpa [y,div_eq_inv_mul,smul_smul] using ht
  have hb' := (hb.sub P.beta.hasFDerivAt).smul_const D.bdir
  have hy' := HasFDerivAt.fun_sum (u := univ) fun i _ =>
    ((hy i).sub (P.rel i).hasFDerivAt).smul_const (D.ydir i)
  unfold change; simpa [Pi.sub_def,Pi.add_def] using
    ((hasFDerivAt_id (𝕜 := ℝ) (0:X)).add hb').add hy'

end RigidProfile
end Kuramoto.P3
