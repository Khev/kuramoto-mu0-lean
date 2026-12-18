import Kuramoto.P3.GraphFrame
import Kuramoto.P3.NetworkWeight
/-! PROVED. Application to the existing SimpleGraph flow with physical chart
rows. A rigid-only certificate and linear chart data suffice. -/
open Finset Set
open scoped RealInnerProductSpace
namespace Kuramoto.P3

variable {V : Type} [Fintype V] [LinearOrder V]
    {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma stiff_gap {ι : Type*} [Fintype ι] (F : EdgeFrame ι X Z)
    (hpos : ∀ z : Z, z ≠ 0 → 0 < F.stiffForm z) :
    ∃ l > (0 : ℝ), ∀ z, l*‖z‖^2 ≤ F.stiffForm z := by
  rcases subsingleton_or_nontrivial Z with h|h
  · refine ⟨1,zero_lt_one,fun z => ?_⟩
    simp [Subsingleton.elim z 0,EdgeFrame.stiffForm]
  · have hc : Continuous F.stiffForm := by unfold EdgeFrame.stiffForm; fun_prop
    have hs : (Metric.sphere (0:Z) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:Z) 1).exists_isMinOn hs hc.continuousOn
    have hne : z ≠ 0 := by intro hh; simp [hh] at hz
    refine ⟨_,hpos z hne,fun w => ?_⟩
    by_cases h0 : w=0
    · simp [h0,EdgeFrame.stiffForm]
    · have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0:Z) 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) h0
      have h1 : F.stiffForm z ≤ F.stiffForm (‖w‖⁻¹ • w) := hm hu
      have he : F.stiffForm (‖w‖⁻¹ • w) = ‖w‖⁻¹^2 * F.stiffForm w := by
        simp only [EdgeFrame.stiffForm,mul_sum,real_inner_smul_right,mul_pow]
        apply sum_congr rfl
        intro i _; ring
      rw [he] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)
      have h3 : ‖w‖⁻¹^2 * F.stiffForm w * ‖w‖^2 = F.stiffForm w := by
        field_simp [norm_ne_zero_iff.mpr h0]
      rwa [h3] at h2

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (C : V → X) (W : V → Z)

lemma graphFrame_stiff_pos (hf : IsFlat G p) (hs : IsSquare p)
    (hkern : ∀ z : Z, (∀ i j, G.Adj i j → Real.cos (p i-p j)=1 →
      inner ℝ (W i-W j) z=0) → z=0) (z : Z) (hne : z≠0) :
    0 < (graphFrame G p C W).stiffForm z := by
  by_contra! hnt
  apply hne
  apply hkern
  have hpos (e : V×V) : 0 ≤ Real.cos ((graphFrame G p C W).phase e)*
      (inner ℝ ((graphFrame G p C W).stiff e) z)^2 := by
    obtain ⟨i,j⟩ := e
    by_cases h : i<j ∧ G.Adj i j
    · rcases flat_square_edge_cos G hf hs h.2 with h1|h1 <;> simp [graphFrame,h,h1] <;> positivity
    · simp [graphFrame,h]
  have he := le_antisymm hnt (sum_nonneg (fun i _ => hpos i))
  have hz := (sum_eq_zero_iff_of_nonneg (fun e _ => hpos e)).mp he
  have hh (i j : V) (h : i<j ∧ G.Adj i j) (hc : Real.cos (p i-p j)=1) :
      inner ℝ (W i-W j) z=0 := by
    have h0 := hz (i,j) (mem_univ _)
    simpa [graphFrame,h,hc] using h0
  intro i j ha hc
  rcases lt_trichotomy i j with hl|he|hl
  · exact hh i j ⟨hl,ha⟩ hc
  · simp [he]
  · have hc' : Real.cos (p j-p i)=1 := by rwa [← neg_sub (p i) (p j), Real.cos_neg]
    have hr := hh j i ⟨hl,G.adj_symm ha⟩ hc'
    rw [← neg_sub (W j) (W i),inner_neg_left,hr,neg_zero]

noncomputable def projectShift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : V → Y) (p θ : V → ℝ) : Y := ∑ i, (θ i-p i) • A i

lemma projectShift_flow_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : V → Y) (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun v => projectShift A p (flow G θ v))
      (∑ i, field G (flow G θ t) i • A i) t := by
  apply HasDerivAt.fun_sum
  intro i _
  exact (((hasDerivAt_pi.mp (flow_hasDerivAt G θ t)) i).sub_const (p i)).smul_const (A i)

private lemma field_eq_of_diffs (u v : V → ℝ) (hh : ∀ i j, u i-u j=v i-v j) :
    field G u=field G v := by funext i; simp only [field,hh]

/-- The graph displacement can be reconstructed up to the conserved rotation.
All assumptions on the stiffness are linear, at the base point. Only two
inequalities on the rigid plane are required. The conclusion uses the actual
network flow and the full nonlinear energy. -/
theorem graph_flow_weight_of_rigid (hf : IsFlat G p) (hsq : IsSquare p)
    (hc : ∀ i, ‖C i‖ ≤ 1) (hw : ∀ i, ‖W i‖ ≤ 1)
    (hconst : ∀ i j, G.Adj i j → Real.cos (p i-p j)=1 → C i=C j)
    (hkern : ∀ z : Z, (∀ i j, G.Adj i j → Real.cos (p i-p j)=1 →
      inner ℝ (W i-W j) z=0) → z=0)
    (hchart : ∀ (θ : V → ℝ) i j,
       phaseInChart p C W (projectShift C p θ) (projectShift W p θ) i-
       phaseInChart p C W (projectShift C p θ) (projectShift W p θ) j=θ i-θ j)
    {κ M R : ℝ} (hκ : 0 ≤ κ) (hgap : κ < 3/4) (hR : 0 < R)
    (hrigid : ∀ x : X, ‖x‖ ≤ R →
       (graphFrame G p C W).energy x 0*‖x‖ ≤ M*‖(graphFrame G p C W).gx x 0‖^2 ∧
       (graphFrame G p C W).energy x 0*(graphFrame G p C W).traceXX x 0 ≤
          κ*‖(graphFrame G p C W).gx x 0‖^2) :
    ∃ s > (0:ℝ), ∃ ρ > (0:ℝ), ∀ (θ : V → ℝ) (t : ℝ) (S : X →L[ℝ] Z),
      let F := graphFrame G p C W
      let x := fun u => projectShift C p (flow G θ u)
      let z := fun u => projectShift W p (flow G θ u)
      let E := fun u => potential G (flow G θ u)-potential G p+s*F.reg (x u)
      ‖x t‖ ≤ ρ → ‖z t‖ ≤ ρ → ‖S‖ ≤ s → potential G p < potential G (flow G θ t) →
      ∃ D, HasDerivAt E D t ∧ 0 ≤ E t*F.logJacRate (x t) (z t) S-(3/4:ℝ)*D := by
  let F := graphFrame G p C W
  obtain ⟨l,hl,hform⟩ := stiff_gap F (graphFrame_stiff_pos G p C W hf hsq hkern)
  have he : F.gx 0 0=0 := by
    rw [show F.gx 0 0 = _ from graphFrame_gx G p C W 0 0]
    have h0 : phaseInChart p C W 0 0=p := by funext i; simp [phaseInChart]
    have heq : ∀ i, field G p i=0 := hf.1
    simp [h0,heq]
  obtain ⟨s,hs,ρ,hρ,hmain⟩ := F.nonlinear_network_weight (graphFrame_rows G p C W hc hw)
    (graphFrame_square_rows G p C W hf hsq hconst) he hl hκ hgap hR hform hrigid
  refine ⟨s,hs,ρ,hρ,?_⟩
  intro θ t S
  dsimp only
  let x := fun u => projectShift C p (flow G θ u)
  let z := fun u => projectShift W p (flow G θ u)
  have hdiff (u) := hchart (flow G θ u)
  have hfield (u) := field_eq_of_diffs G _ _ (hdiff u)
  have hE (u) : F.energy (x u) (z u)=potential G (flow G θ u)-potential G p := by
    rw [show F.energy (x u) (z u)=_ from graphFrame_energy G p C W _ _]
    simp only [potential,hdiff,x,z]
  have hxd : HasDerivAt x (-F.gx (x t) (z t)) t := by
    rw [show F.gx (x t) (z t)=_ from graphFrame_gx G p C W _ _,neg_neg]
    simpa only [x,z,hfield] using projectShift_flow_derivative G p C θ t
  have hzd : HasDerivAt z (-F.gz (x t) (z t)) t := by
    rw [show F.gz (x t) (z t)=_ from graphFrame_gz G p C W _ _,neg_neg]
    simpa only [x,z,hfield] using projectShift_flow_derivative G p W θ t
  intro hx hz hS hpos
  obtain ⟨D,hD,hineq⟩ := hmain x z t S hx hz hS (by rw [hE]; linarith) hxd hzd
  exact ⟨D,by simpa only [EdgeFrame.corrected,hE] using hD,
    by simpa only [EdgeFrame.corrected,hE] using hineq⟩

#print axioms graph_flow_weight_of_rigid
end Kuramoto.P3
