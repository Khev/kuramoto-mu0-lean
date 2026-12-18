import Kuramoto.P3.Cone
import Kuramoto.P3.SaddleCover

/-! # From a local field cone to a null forward trap
PROVED: the local dynamical separation, its Fubini consequence in arbitrary
linear coordinates, and transport back to the phase coordinates. Construction
of these coordinates from the Kuramoto Hessian is a separate obligation.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Coordinates are ordered `(nonexpanding, expanding)`, to match Fubini's
fibers in the second factor. This condition concerns differences of the actual
vector field at two points, not a variational equation for the time map. -/
def FieldCone (e : (V → ℝ) ≃L[ℝ] A × B) (U : Set (V → ℝ)) (lam σ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U,
    lam*(‖(e x).2-(e y).2‖^2-‖(e x).1-(e y).1‖^2)+
      σ*(‖(e x).2-(e y).2‖^2+‖(e x).1-(e y).1‖^2) ≤
    2*inner ℝ ((e x).2-(e y).2) ((e (field G x)).2-(e (field G y)).2)-
      2*inner ℝ ((e x).1-(e y).1) ((e (field G x)).1-(e (field G y)).1)

theorem forwardTrap_cone_separation
    (e : (V → ℝ) ≃L[ℝ] A × B) {U : Set (V → ℝ)} {lam σ M : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hc : FieldCone G e U lam σ)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ‖(e x).2-(e y).2‖^2 ≤ M)
    {x y : V → ℝ} (hx : x ∈ forwardTrap G U) (hy : y ∈ forwardTrap G U)
    (hne : x ≠ y) : ‖(e x).2-(e y).2‖ < ‖(e x).1-(e y).1‖ := by
  have hd (z : V → ℝ) (t : ℝ) : HasDerivAt
      (fun t => e (flow G z t)) (e (field G (flow G z t))) t :=
    e.hasFDerivAt.comp_hasDerivAt t (flow_hasDerivAt G z t)
  have hu (t : ℝ) : HasDerivAt
      (fun t => (e (flow G x t)).2-(e (flow G y t)).2)
      ((e (field G (flow G x t))).2-(e (field G (flow G y t))).2) t := by
    simpa [Function.comp_def, Pi.sub_def] using
      ((ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt t (hd x t)).sub
        ((ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt t (hd y t))
  have hv (t : ℝ) : HasDerivAt
      (fun t => (e (flow G x t)).1-(e (flow G y t)).1)
      ((e (field G (flow G x t))).1-(e (field G (flow G y t))).1) t := by
    simpa [Function.comp_def, Pi.sub_def] using
      ((ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt t (hd x t)).sub
        ((ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt t (hd y t))
  have hne' : (e x).2-(e y).2 ≠ 0 ∨ (e x).1-(e y).1 ≠ 0 := by
    by_contra h
    push Not at h
    have he : e x = e y := Prod.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1)
    exact hne (e.injective he)
  have hh := bounded_difference_cone_separation hlam hσ hu hv
    (fun t ht => hc _ (hx t ht) _ (hy t ht))
    (fun t ht => by
      have hh := hb _ (hx t ht) _ (hy t ht)
      nlinarith [sq_nonneg ‖(e (flow G x t)).1-(e (flow G y t)).1‖])
    (by simpa only [flow_zero] using hne')
  simpa only [flow_zero] using hh

section Measure
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  (μ : Measure A) (ν : Measure B) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  [SigmaFinite ν] [NullSingletonClass ν]

/-- Nullity in a product Haar measure transfers through any linear chart;
no normalization or unproved Jacobian formula is hidden in this step. -/
lemma linear_chart_preimage_null (e : (V → ℝ) ≃L[ℝ] A × B)
    {s : Set (A × B)} (hs : MeasurableSet s) (hz : μ.prod ν s = 0) :
    volume (e ⁻¹' s) = 0 := by
  have hac := Measure.absolutelyContinuous_isAddHaarMeasure
    (Measure.map e (volume : Measure (V → ℝ))) (μ.prod ν)
  have hn := hac hz
  rwa [Measure.map_apply e.continuous.measurable hs] at hn

include μ ν in
/-- The complete local dynamical and measure argument, conditional only on
the static field-cone estimate and boundedness in the supplied chart. -/
theorem forwardTrap_null_of_fieldCone
    (e : (V → ℝ) ≃L[ℝ] A × B) {U : Set (V → ℝ)} {lam σ M : ℝ}
    (hU : IsClosed U) (hlam : 0 < lam) (hσ : 0 < σ)
    (hc : FieldCone G e U lam σ)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ‖(e x).2-(e y).2‖^2 ≤ M) :
    volume (forwardTrap G U) = 0 := by
  let s := e '' forwardTrap G U
  have hs : MeasurableSet s :=
    (e.toHomeomorph.isClosedMap _ (isClosed_forwardTrap G hU)).measurableSet
  have hn : μ.prod ν s = 0 := by
    apply prod_null_of_cone_separation μ ν hs
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact forwardTrap_cone_separation G e hlam hσ hc hb hx hy (fun h => hne (congrArg e h))
  have hz := linear_chart_preimage_null μ ν e hs hn
  have he : e ⁻¹' s = forwardTrap G U := e.toEquiv.preimage_image _
  rwa [he] at hz

end Measure
end Kuramoto.P3
