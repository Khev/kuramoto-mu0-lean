import Kuramoto.P3.CensusWeight
/-! PROVED. The nonlinear network inequality from static data only. -/
open Finset Set
open scoped RealInnerProductSpace
namespace Kuramoto.P3

variable {I X Z : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

private lemma rigid_linear_bound (P : RigidProfile I X) (hm : ∀ i, 0 < P.mass i)
    (hinj : ∀ x, P.beta x=0 → (∀ i, P.rel i x=0) → x=0) :
    ∃ M ≥ (0 : ℝ), ∀ x : X, ‖x‖ ≤ M*(|P.beta x|+Real.sqrt (∑ i, P.mass i*(P.rel i x)^2)) := by
  let f := fun x : X => |P.beta x|+Real.sqrt (∑ i, P.mass i*(P.rel i x)^2)
  have hnon (x : X) : 0 ≤ ∑ i, P.mass i*(P.rel i x)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpos (x : X) (hx : x≠0) : 0 < f x := by
    by_contra! h
    have h0 : |P.beta x|=0 := le_antisymm (by dsimp [f] at h; linarith [Real.sqrt_nonneg (∑ i,P.mass i*(P.rel i x)^2)]) (abs_nonneg _)
    have h1 : Real.sqrt (∑ i, P.mass i*(P.rel i x)^2)=0 := by
      dsimp [f] at h; exact le_antisymm (by linarith) (Real.sqrt_nonneg _)
    have h2 : ∑ i, P.mass i*(P.rel i x)^2=0 := by nlinarith only [h1,Real.sq_sqrt (hnon x)]
    apply hx (hinj x (abs_eq_zero.mp h0) _)
    intro i
    have h3 := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hm i).le (sq_nonneg (P.rel i x)))).mp h2 i (mem_univ i)
    simpa [(hm i).ne'] using h3
  rcases subsingleton_or_nontrivial X with h|h
  · exact ⟨0,le_rfl,fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0:X) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
    have hypos := hpos y (by intro h; simp [h] at hy)
    refine ⟨(f y)⁻¹, (inv_pos.mpr hypos).le,fun x => ?_⟩
    by_cases hx : x=0
    · simp [hx]
    · have hr := norm_pos_iff.mpr hx
      have hx' : ‖x‖⁻¹ • x ∈ Metric.sphere (0:X) 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx
      have h1 : f y ≤ f (‖x‖⁻¹ • x) := hmin hx'
      have hs (a : ℝ) (ha : 0 ≤ a) : f (a • x)=a*f x := by
        dsimp [f]
        simp only [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ha,mul_pow]
        have he : (∑ i, P.mass i*(a^2*(P.rel i x)^2))=a^2*∑ i,P.mass i*(P.rel i x)^2 := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
        rw [he,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha,mul_add]
      rw [hs _ (inv_nonneg.mpr hr.le)] at h1
      change ‖x‖ ≤ (f y)⁻¹*f x
      rw [inv_mul_eq_div] at h1 ⊢
      exact (le_div_iff₀ hypos).mpr (by linarith only [(le_div_iff₀ hr).mp h1])

/-- Purely static certificate accompanying the graph and its orthonormal
relative-phase chart. Its census is an equality of finite multisets. -/
structure SquareWeightData {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (C : V → X) (W : V → Z)
    (A : SquarePieces I X) : Prop where
  rowC : ∀ i, ‖C i‖ ≤ 1
  rowW : ∀ i, ‖W i‖ ≤ 1
  internal : ∀ i j, G.Adj i j → Real.cos (p i-p j)=1 → C i=C j
  kernel : ∀ z : Z, (∀ i j, G.Adj i j → Real.cos (p i-p j)=1 → inner ℝ (W i-W j) z=0) → z=0
  reconstruct : ∀ (θ : V → ℝ) i j,
    phaseInChart p C W (projectShift C p θ) (projectShift W p θ) i-
    phaseInChart p C W (projectShift C p θ) (projectShift W p θ) j=θ i-θ j
  census : A.Census (graphFrame G p C W)
  balance : ∑ i, A.sign i*(A.count i : ℝ)=0
  metric : A.massMetric
  rowD : ∀ i, ‖A.row i-A.rowD‖^2=A.invSize i+A.invD
  rowB : ∀ i, ‖A.rowB-A.row i‖^2=A.invSize i+A.invB
  separates : ∀ x, A.profile.beta x=0 → (∀ i, A.profile.rel i x=0) → x=0
  count_pos : ∀ i, 0 < A.count i
  inv_pos : ∀ i, 0 < A.invSize i
  invB_pos : 0 < A.invB
  invD_pos : 0 < A.invD
  coeff : ∀ i, A.sign i*(∑ j, A.sign j*((A.count j : ℝ)*A.invSize j)) ≤ (13/9)*((A.count i : ℝ)*A.invSize i)

theorem square_network_weight {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (C : V → X) (W : V → Z)
    (A : SquarePieces I X) (hf : IsFlat G p) (hsq : IsSquare p)
    (data : SquareWeightData G p C W A) :
    ∃ s > (0:ℝ), ∃ ρ > (0:ℝ), ∀ (θ : V → ℝ) (t : ℝ) (S : X →L[ℝ] Z),
      let F := graphFrame G p C W
      let x := fun u => projectShift C p (flow G θ u)
      let z := fun u => projectShift W p (flow G θ u)
      let E := fun u => potential G (flow G θ u)-potential G p+s*F.reg (x u)
      ‖x t‖ ≤ ρ → ‖z t‖ ≤ ρ → ‖S‖ ≤ s → potential G p < potential G (flow G θ t) →
      ∃ D, HasDerivAt E D t ∧ 0 ≤ E t*F.logJacRate (x t) (z t) S-(3/4:ℝ)*D := by
  have hm (i) : 0 < A.profile.mass i := by
    change 0 < (A.count i : ℝ); exact_mod_cast data.count_pos i
  have hk (i) : 0 < A.profile.rate i := mul_pos (hm i) (data.inv_pos i)
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset I) A.profile.rate univ_nonempty
  obtain ⟨M,hM,hlin⟩ := rigid_linear_bound A.profile hm data.separates
  have hsign (i) : |A.profile.sign i| ≤ 1 := by
    cases h : A.positive i <;> simp [SquarePieces.profile,SquarePieces.sign,h]
  have hcoeff (i) : A.profile.sign i*A.profile.imbalance 0 ≤ (13/9)*A.profile.rate i := by
    simpa [SquarePieces.profile,RigidProfile.imbalance] using data.coeff i
  obtain ⟨K,R,hR,hbound⟩ := A.profile.local_rigid_bounds (hk i) (fun j => hi j (mem_univ j))
    hM hlin hsign (fun j => (hm j).le) data.invB_pos data.invD_pos hcoeff
  apply graph_flow_weight_of_rigid G p C W hf hsq data.rowC data.rowW data.internal data.kernel
    data.reconstruct (κ := 53/72) (M := K) (by norm_num) (by norm_num) hR
  intro x hx
  have hrows := graphFrame_square_rows G p C W hf hsq data.internal
  rw [A.energy_profile data.census hrows data.balance,
      A.sqGrad_profile data.census hrows data.balance data.metric,
      A.trace_profile data.census hrows data.balance data.rowD data.rowB]
  exact hbound x hx

#print axioms square_network_weight
end Kuramoto.P3
