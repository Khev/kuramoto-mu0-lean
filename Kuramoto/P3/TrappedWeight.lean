import Kuramoto.P3.HorizontalChart
open Finset Set Filter
open scoped RealInnerProductSpace Topology
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma near_trap (θ : V → ℝ) (a : rigid (D.label G)) {T ρ : ℝ} (ht : 0 ≤ T) (hr : 0 < ρ)
    (hball : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ ρ/2 ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ ρ/2) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ b) t‖ ≤ ρ ∧
      ‖D.stiffPath G (D.horizontal G θ b) t‖ ≤ ρ := by
  let C := rowProjection (D.cRow G)
  let W := rowProjection (D.wRow G)
  let M := ‖C‖+‖W‖+1
  let F := Real.exp (2*(Fintype.card V:ℝ)*T)
  have hM : 0 < M := by dsimp [M]; positivity
  have hF : 0 < F := Real.exp_pos _
  let g := D.horizontal G θ
  have hnear : ∀ᶠ b in 𝓝 a, ‖g b-g a‖ < (ρ/2)/(M*F) :=
    ((D.horizontal_derivative G θ a).continuousAt.sub_const (g a)).norm.eventually_lt continuousAt_const (by simp [g]; positivity)
  filter_upwards [hnear] with b hb
  intro t h
  have hd : ‖flow G (g b) t-flow G (g a) t‖ ≤ ‖g b-g a‖*F := by
    have hd0 := flow_dist_le G (g b) (g a) t
    simp only [dist_eq_norm] at hd0; apply hd0.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg h.1]; exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : (V → ℝ) →L[ℝ] Y)
      (hL : ‖L‖ ≤ M) (h0 : ‖L (flow G (g a) t-p)‖ ≤ ρ/2) : ‖L (flow G (g b) t-p)‖ ≤ ρ := by
    have he : flow G (g b) t-p=(flow G (g b) t-flow G (g a) t)+(flow G (g a) t-p) := by abel
    rw [he,map_add]; apply (norm_add_le ..).trans
    have hh := (L.le_opNorm _).trans (mul_le_mul hL hd (norm_nonneg _) hM.le)
    have h' := (lt_div_iff₀ (mul_pos hM hF)).1 hb
    nlinarith only [hh,h0,h']
  have h0 := hball t h
  simp only [rigidPath,stiffPath,projectShift_eq] at h0 ⊢
  exact ⟨small C (by dsimp [M]; linarith [norm_nonneg W]) h0.1,
    small W (by dsimp [M]; linarith [norm_nonneg C]) h0.2⟩

variable {n : Type} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 800000 in
lemma LocalNetworkWeight.horizontal_tangent {τ s ρ : ℝ} (hw : D.LocalNetworkWeight G τ s ρ)
    (hs : 0 ≤ s) (hr : 0 < ρ) (e : Module.Basis n ℝ (rigid (D.label G)))
    (θ : V → ℝ) (a : rigid (D.label G)) {T : ℝ} (ht : 0 ≤ T)
    (hball : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ ρ/2 ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ ρ/2) :
    ∃ S, D.HasSlope G (D.horizontal G θ) a T S ∧ ‖S‖ ≤ s ∧ (D.sliceMatrix G e (D.horizontal G θ) a T).det≠0 := by
  let g := D.horizontal G θ
  let P := rowProjection (D.cRow G)
  let Q := rowProjection (D.wRow G)
  let J := spaceDerivative G (g a) T
  let A := P.comp (J.comp (D.liftRigid G))
  let B := Q.comp (J.comp (D.liftRigid G))
  have hA : HasFDerivAt (fun b => D.rigidPath G (g b) T) A a :=
    shifted_derivative G _ _ (D.horizontal_derivative G θ a) T
  have hB : HasFDerivAt (fun b => D.stiffPath G (g b) T) B a :=
    shifted_derivative G _ _ (D.horizontal_derivative G θ a) T
  have hg : ∀ᶠ b in 𝓝 a, ‖D.stiffPath G (g b) T-D.stiffPath G (g a) T‖ ≤ s*‖D.rigidPath G (g b) T-D.rigidPath G (g a) T‖ := by
    filter_upwards [D.near_trap G θ a ht hr hball] with b hb
    apply hw.trapped _ _ T ht
    · intro t h
      exact ⟨(hb t h).1,(hball t h).1.trans (by linarith),(hb t h).2,(hball t h).2.trans (by linarith)⟩
    · simp only [g,(D.horizontal_start G θ b).2,(D.horizontal_start G θ a).2,sub_self,norm_zero]; positivity
  have hcone := derivative_of_cone hA hB hg
  have hi : Function.Injective A := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.toLinearMap)
    rw [LinearMap.ker_eq_bot']; intro v hv
    have hv' : A v=0 := hv
    have h1 : B v=0 := norm_le_zero_iff.mp (by simpa [hv'] using hcone v)
    have h2 : J (D.liftRigid G v)=0 := by
      apply D.kernel_proj G hv' h1
      change (∑ i,spaceDerivative G (g a) T (D.liftRigid G v) i)=0
      rw [variation_mean]
      simpa only [D.liftRigid_apply] using v.property.1
    have h3 := spaceDerivative_injective G (g a) T (show J (D.liftRigid G v)=J 0 by simpa using h2)
    simpa only [P,D.project_lift,map_zero] using congrArg P h3
  let E := (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv
  let S := B.comp E.symm.toContinuousLinearMap
  have hE (v) : E v=A v := rfl
  have hfact : B=S.comp A := by apply ContinuousLinearMap.ext; intro v; change B v=B (E.symm (E v)); rw [E.symm_apply_apply]
  refine ⟨S,?_,?_,?_⟩
  · unfold HasSlope
    change fderiv ℝ (fun b => D.stiffPath G (g b) T) a=S.comp (fderiv ℝ (fun b => D.rigidPath G (g b) T) a)
    rw [hA.fderiv,hB.fderiv]; exact hfact
  · apply S.opNorm_le_bound hs; intro v
    have hh := hcone (E.symm v); rwa [← hE,E.apply_symm_apply] at hh
  · unfold sliceMatrix; rw [hA.fderiv,LinearMap.det_toMatrix]
    intro hzero; exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) (LinearMap.ker_eq_bot.mpr hi)

/-- The weighted projected volume of a horizontal slice has positive
orientation and nonnegative derivative along its actual evolution. -/
theorem LocalNetworkWeight.horizontal_growth {τ s ρ : ℝ} (hw : D.LocalNetworkWeight G τ s ρ)
    (hs : 0 ≤ s) (hr : 0 < ρ) (e : Module.Basis n ℝ (rigid (D.label G)))
    (θ : V → ℝ) (a : rigid (D.label G)) {T : ℝ} (ht : 0 ≤ T)
    (hball : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ ρ/2 ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ ρ/2)
    (hu : potential G p < potential G (flow G (D.horizontal G θ a) T)) :
    let j := fun t => (D.sliceMatrix G e (D.horizontal G θ) a t).det
    let E := D.energyPath G τ (D.horizontal G θ a)
    0 < j T ∧ 0 ≤ deriv (fun t => j t*(E t)^(-(3/4:ℝ))) T := by
  let g := D.horizontal G θ
  let j := fun t => (D.sliceMatrix G e g a t).det
  have hex (t) (h : t ∈ Icc 0 T) := hw.horizontal_tangent D G hs hr e θ a h.1 (fun u hu => hball u ⟨hu.1,hu.2.trans h.2⟩)
  have hc : ContinuousOn j (Icc 0 T) := by
    intro t h
    obtain ⟨S,hS,_,_⟩ := hex t h
    exact ((D.frame G).sliceJac_hasDerivAt e _ _ S (D.sliceMatrix_ode G e _ a (D.horizontal_derivative G θ a).differentiableAt t S hS)).continuousAt.continuousWithinAt
  have j0 : j 0=1 := by
    have hh : (fun b => D.rigidPath G (g b) 0)=fun b => D.rigidPath G θ 0+b := funext (fun b => (D.horizontal_start G θ b).1)
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) a).const_add (D.rigidPath G θ 0)).fderiv
    simp only [id_eq] at hd
    simp only [j,sliceMatrix,hh]; rw [hd]; simp
  have jp : 0 < j T := by
    by_contra! hh
    obtain ⟨u,hu,hzero⟩ := intermediate_value_Icc' ht hc (show 0 ∈ Icc (j T) (j 0) from ⟨hh,by rw [j0]; norm_num⟩)
    exact (hex u hu).choose_spec.2.2 hzero
  obtain ⟨S,hS,hSn,_⟩ := hex T (right_mem_Icc.mpr ht)
  have h := hball T (right_mem_Icc.mpr ht)
  exact ⟨jp,hw.actual_jacobian D G e g a (D.horizontal_derivative G θ a).differentiableAt T S hS
    (h.1.trans (by linarith)) (h.2.trans (by linarith)) hSn hu jp.le⟩

#print axioms LocalNetworkWeight.horizontal_growth
end Kuramoto.P3.CornerColor
