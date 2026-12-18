import Kuramoto.P3.Dependence

/-! # Measure-theoretic tools for saddle basins
PROVED: Lipschitz time maps preserve nullity in both directions; a measurable
set with singleton fibers is null. The local dynamical cone theorem is separate.
-/
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Kuramoto.P3

lemma volume_image_null_of_lipschitz {V : Type} [Fintype V]
    {f : (V → ℝ) → V → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {s : Set (V → ℝ)} (hs : volume s = 0) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le
    (d := (Fintype.card V : ℝ)) (by positivity) s
  rw [hausdorffMeasure_pi_real, hs, mul_zero] at h
  exact le_zero_iff.mp h

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma flow_image_null (t : ℝ) {s : Set (V → ℝ)} (hs : volume s = 0) :
    volume ((fun θ => flow G θ t) '' s) = 0 :=
  volume_image_null_of_lipschitz (flow_time_lipschitz G t) hs

lemma flow_preimage_null (t : ℝ) {s : Set (V → ℝ)} (hs : volume s = 0) :
    volume ((fun θ => flow G θ t) ⁻¹' s) = 0 := by
  have he : (fun θ => flow G θ t) ⁻¹' s = (fun θ => flow G θ (-t)) '' s := by
    ext θ
    constructor
    · intro h
      refine ⟨flow G θ t, h, ?_⟩
      change flow G (flow G θ t) (-t) = θ
      rw [← flow_add, neg_add_cancel, flow_zero]
    · rintro ⟨ψ, hψ, rfl⟩
      change flow G (flow G ψ (-t)) t ∈ s
      rwa [← flow_add, add_neg_cancel, flow_zero]
  rw [he]
  exact flow_image_null G (-t) hs

/-- Countably many local null traps and their integer-time pullbacks are null. -/
lemma countable_traps_null (W : ℕ → Set (V → ℝ)) (hW : ∀ k, volume (W k) = 0) :
    volume (⋃ k : ℕ, ⋃ N : ℕ, (fun θ => flow G θ (N : ℝ)) ⁻¹' W k) = 0 := by
  apply measure_iUnion_null
  intro k
  apply measure_iUnion_null
  intro N
  exact flow_preimage_null G (N : ℝ) (hW k)

/-- Fubini's null-fiber step, independent of any stable-manifold theorem. -/
lemma prod_null_of_subsingleton_fibers {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] [NullSingletonClass ν]
    {s : Set (A × B)} (hs : MeasurableSet s)
    (hf : ∀ x, (Prod.mk x ⁻¹' s).Subsingleton) : μ.prod ν s = 0 := by
  rw [Measure.prod_apply hs]
  have hz : ∀ x, ν (Prod.mk x ⁻¹' s) = 0 := fun x => (hf x).measure_zero ν
  simp [hz]

/-- The graph conclusion of a cone argument suffices, without constructing a graph function. -/
lemma prod_null_of_cone_separation {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] [NullSingletonClass ν]
    {s : Set (A × B)} (hs : MeasurableSet s)
    (hcone : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ‖p.2-q.2‖ < ‖p.1-q.1‖) :
    μ.prod ν s = 0 := by
  apply prod_null_of_subsingleton_fibers μ ν hs
  intro x y hy z hz
  by_contra hne
  have hh := hcone (x,y) hy (x,z) hz (by simpa using hne)
  have hh' : ‖y-z‖ < 0 := by simpa using hh
  exact (not_lt_of_ge (norm_nonneg (y-z))) hh'
end Kuramoto.P3
