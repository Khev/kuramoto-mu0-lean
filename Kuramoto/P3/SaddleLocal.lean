import Kuramoto.P3.BlockCone

/-! # Local saddle neighborhoods from spectral charts
PROVED: all analytic steps from an expanding/nonexpanding splitting of the
actual derivative to nullity of the ordinary basin. A spectral-chart existence
premise is still explicit in the final theorem; it is not an extra axiom.
-/
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

noncomputable def chartLinearization (e : (V → ℝ) ≃L[ℝ] A × B) (p : V → ℝ) :
    (A × B) →L[ℝ] A × B :=
  e.toContinuousLinearMap.comp ((fieldLinearization G p).comp e.symm.toContinuousLinearMap)

lemma chart_remainder_small (e : (V → ℝ) ≃L[ℝ] A × B) (p : V → ℝ)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), LipschitzOnWith ε
      (fun q => e (field G (e.symm q))-chartLinearization G e p q) (Metric.ball (e p) r) := by
  have hfield : HasStrictFDerivAt (field G) (fieldLinearization G p) (e.symm (e p)) := by
    simpa using field_hasStrictFDerivAt G p
  have hf : HasStrictFDerivAt (fun q => e (field G (e.symm q)))
      (chartLinearization G e p) (e p) :=
    e.hasStrictFDerivAt.comp (e p) (hfield.comp (e p) e.symm.hasStrictFDerivAt)
  have hz : HasStrictFDerivAt
      (fun q => e (field G (e.symm q))-chartLinearization G e p q)
      (0 : (A × B) →L[ℝ] A × B) (e p) := by
    simpa only [sub_self, Pi.sub_def] using hf.sub (chartLinearization G e p).hasStrictFDerivAt
  obtain ⟨s, hs, hl⟩ := hz.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, hl.mono hsub⟩

section Measure
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  (μ : Measure A) (ν : Measure B) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  [SigmaFinite ν] [NullSingletonClass ν]

include μ ν in
/-- All neighborhood shrinking, nonlinear error control, cone dynamics, and
nullity are proved here from the two spectral quadratic inequalities. -/
theorem local_null_trap_of_spectral_chart
    (p : V → ℝ) (e : (V → ℝ) ≃L[ℝ] A × B) {lam : ℝ} (hlam : 0 < lam)
    (hstable : ∀ d, inner ℝ d.1 (chartLinearization G e p d).1 ≤ 0)
    (hunstable : ∀ d, lam*‖d.2‖^2 ≤ inner ℝ d.2 (chartLinearization G e p d).2) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ p ∈ U ∧ volume (forwardTrap G U) = 0 := by
  let ε : ℝ≥0 := ⟨lam/8, by positivity⟩
  have hε : 0 < ε := by change (0:ℝ) < lam/8; positivity
  obtain ⟨r, hr, hl⟩ := chart_remainder_small G e p ε hε
  let K := e ⁻¹' Metric.closedBall (e p) (r/2)
  let U := e ⁻¹' Metric.ball (e p) (r/2)
  have hK : IsClosed K := Metric.isClosed_closedBall.preimage e.continuous
  have hsub : ∀ x ∈ K, e x ∈ Metric.ball (e p) r := by
    intro x hx
    change dist (e x) (e p) ≤ r/2 at hx
    change dist (e x) (e p) < r
    linarith
  have hc : FieldCone G e K lam (lam-4*(ε:ℝ)) := by
    intro x hx y hy
    have hh := hl.norm_sub_le (hsub x hx) (hsub y hy)
    have he :
        (e (field G (e.symm (e x)))-chartLinearization G e p (e x))-
          (e (field G (e.symm (e y)))-chartLinearization G e p (e y)) =
        (e (field G x)-e (field G y))-chartLinearization G e p (e x-e y) := by
      simp only [e.symm_apply_apply, map_sub]
      abel
    rw [he] at hh
    exact block_cone_of_small_error (chartLinearization G e p) hlam ε.coe_nonneg
      hstable hunstable (e x-e y) (e (field G x)-e (field G y)) hh
  have hb : ∀ x ∈ K, ∀ y ∈ K, ‖(e x).2-(e y).2‖^2 ≤ r^2 := by
    intro x hx y hy
    have hx' : dist (e x) (e p) ≤ r/2 := hx
    have hy' : dist (e p) (e y) ≤ r/2 := by
      have hy0 : dist (e y) (e p) ≤ r/2 := hy
      rwa [dist_comm] at hy0
    have hd : ‖e x-e y‖ ≤ r := by
      rw [← dist_eq_norm]
      have := dist_triangle (e x) (e p) (e y)
      linarith
    have hs : ‖(e x).2-(e y).2‖ ≤ ‖e x-e y‖ := norm_snd_le (e x-e y)
    nlinarith [norm_nonneg ((e x).2-(e y).2), norm_nonneg (e x-e y)]
  have hσ : 0 < lam-4*(ε:ℝ) := by change 0 < lam-4*(lam/8); linarith
  have hn := forwardTrap_null_of_fieldCone G μ ν e hK hlam hσ hc hb
  refine ⟨U, Metric.isOpen_ball.preimage e.continuous, ?_, ?_⟩
  · change dist (e p) (e p) < r/2
    simp only [dist_self]
    linarith
  · exact measure_mono_null (forwardTrap_mono G (preimage_mono Metric.ball_subset_closedBall)) hn

end Measure

/-- The remaining premise is finite-dimensional spectral chart existence,
with no local dynamical, nullity, or differentiability premise concealed in it. -/
theorem ordinary_basin_null_of_spectral_charts
    (hsplit : ∀ p : V → ℝ, IsOrdinarySaddle G p → ∃ m k : ℕ,
      ∃ e : (V → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (k+1))),
      ∃ lam : ℝ, 0 < lam ∧
        (∀ d, inner ℝ d.1 (chartLinearization G e p d).1 ≤ 0) ∧
        (∀ d, lam*‖d.2‖^2 ≤ inner ℝ d.2 (chartLinearization G e p d).2)) :
    volume (OrdinaryBasin G) = 0 := by
  apply ordinary_basin_null_of_local_traps G
  intro p hp
  obtain ⟨m, k, e, lam, hlam, hs, hu⟩ := hsplit p hp
  exact local_null_trap_of_spectral_chart G volume volume p e hlam hs hu

end Kuramoto.P3
