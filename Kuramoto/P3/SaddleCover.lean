import Kuramoto.P3.Assembly
import Mathlib.Topology.Compactness.Lindelof

/-! # Countable neighborhood cover of ordinary saddles
PROVED: local null traps imply nullity of the entire ordinary-saddle basin,
including nonisolated and uncountably many saddles. No convergence assumption
or differentiation in the initial condition is required for this implication.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def forwardTrap (U : Set (V → ℝ)) : Set (V → ℝ) :=
  {θ | ∀ t : ℝ, 0 ≤ t → flow G θ t ∈ U}

lemma forwardTrap_mono {U W : Set (V → ℝ)} (h : U ⊆ W) :
    forwardTrap G U ⊆ forwardTrap G W := fun _ hθ t ht => h (hθ t ht)

lemma isClosed_forwardTrap {U : Set (V → ℝ)} (hU : IsClosed U) :
    IsClosed (forwardTrap G U) := by
  have he : forwardTrap G U = ⋂ t : {t : ℝ // 0 ≤ t},
      (fun θ => flow G θ t.val) ⁻¹' U := by
    ext θ
    simp only [forwardTrap, mem_setOf_eq, mem_iInter, mem_preimage]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t, ht⟩⟩
  rw [he]
  exact isClosed_iInter fun t => hU.preimage (flow_time_continuous G t.val)

/-- Convergence into an open neighborhood gives an integer-time pullback of
its forward trap. The flow law is essential here. -/
lemma mem_pullback_forwardTrap_of_tendsto {θ p : V → ℝ} {U : Set (V → ℝ)}
    (hU : IsOpen U) (hp : p ∈ U) (hlim : Tendsto (flow G θ) atTop (𝓝 p)) :
    ∃ N : ℕ, flow G θ (N : ℝ) ∈ forwardTrap G U := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (hU.mem_nhds hp))
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine ⟨N, ?_⟩
  intro t ht
  rw [← flow_add]
  exact hT _ (by linarith)

/-- This performs the countable-subcover step rather than assuming a
countable list of equilibria. The only missing input is a local null trap
around each ordinary saddle. -/
theorem ordinary_basin_null_of_local_traps
    (hlocal : ∀ p : V → ℝ, IsOrdinarySaddle G p →
      ∃ U : Set (V → ℝ), IsOpen U ∧ p ∈ U ∧ volume (forwardTrap G U) = 0) :
    volume (OrdinaryBasin G) = 0 := by
  classical
  let S := {p : V → ℝ | IsOrdinarySaddle G p}
  choose U hopen hmem hnull using fun p : S => hlocal p.val p.property
  have hcover : S ⊆ ⋃ p : S, U p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hmem ⟨p, hp⟩⟩
  obtain ⟨c, hc, hcov⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hopen hcover
  letI : Countable c := hc.to_subtype
  have hn : volume (⋃ p : c, ⋃ N : ℕ,
      (fun θ => flow G θ (N : ℝ)) ⁻¹' forwardTrap G (U p.val)) = 0 := by
    apply measure_iUnion_null
    intro p
    apply measure_iUnion_null
    intro N
    exact flow_preimage_null G (N : ℝ) (hnull p.val)
  apply measure_mono_null (t := ⋃ p : c, ⋃ N : ℕ,
      (fun θ => flow G θ (N : ℝ)) ⁻¹' forwardTrap G (U p.val)) ?_ hn
  rintro θ ⟨p, hp, hlim⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hp)
  obtain ⟨hic, hpi⟩ := mem_iUnion.mp hi
  obtain ⟨N, hN⟩ := mem_pullback_forwardTrap_of_tendsto G (hopen i) hpi hlim
  exact mem_iUnion.mpr ⟨⟨i, hic⟩, mem_iUnion.mpr ⟨N, hN⟩⟩

end Kuramoto.P3
