import Kuramoto.P3.SquareLimit

/-! PROVED. Zero volume of the entire flat-square basin on real lifts.
A countable family of integer difference patterns suffices even though the
common phase is arbitrary. There is no convergence or gradient hypothesis. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma square_pattern {p : V → ℝ} (hs : IsSquare p) (a : V) :
    ∃ k : V → ℤ, ∀ i, p i-p a=(k i:ℝ)*(Real.pi/2) := by
  refine Classical.axiomOfChoice (r := fun i (k : ℤ) => p i-p a=(k:ℝ)*(Real.pi/2)) ?_
  intro i
  have hsin : Real.sin (2*(p i-p a))=0 := by
    rw [Real.sin_two_mul]
    nlinarith only [P2.square_of_D4_zero hs i a]
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact ⟨k,by linarith⟩

/-- Every finite simple graph of augmented connectivity strictly above
11/16 has null basin of nonsynchronous flat square equilibria. -/
theorem flat_square_basin_null {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ) :
    volume (FlatSquareBasin G) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · apply measure_mono_null (t := ∅) _ measure_empty
    rintro θ ⟨p,_,_,hn,_⟩
    exact (hn (fun i => isEmptyElim i)).elim
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let a := Classical.choice hV
  let S := fun k : V → ℤ => {θ : V → ℝ | ∃ p, IsFlat G p ∧ IsSquare p ∧ ¬IsSync p ∧
      (∀ i, p i-p a=(k i:ℝ)*(Real.pi/2)) ∧ Tendsto (flow G θ) atTop (𝓝 p)}
  have hs (k : V → ℤ) : volume (S k) = 0 := by
    rcases (S k).eq_empty_or_nonempty with h | ⟨θ,p,hf,hs,hn,hp,_⟩
    · rw [h,measure_empty]
    apply measure_mono_null _ (offsetBasin_null G hμ hG hf hs hn)
    rintro ψ ⟨q,_,_,_,hq,hlim⟩
    exact ⟨q,⟨q a-p a,fun i => by linarith only [hp i,hq i]⟩,hlim⟩
  apply measure_mono_null _ (measure_iUnion_null hs)
  rintro θ ⟨p,hf,hsq,hn,hlim⟩
  obtain ⟨k,hk⟩ := square_pattern hsq a
  exact mem_iUnion.mpr ⟨k,p,hf,hsq,hn,hk,hlim⟩

#check flat_square_basin_null
#print axioms flat_square_basin_null
end Kuramoto.P3
