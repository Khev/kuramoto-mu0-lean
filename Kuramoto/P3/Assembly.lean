import Kuramoto.P3.ExactWeight
import Kuramoto.P3.NullSets

/-! # Conditional endpoint assembly
This is NOT the completed Paper 3 theorem. Every remaining analytic and static
obligation is an explicit premise; only the final endpoint case split is proved.
In particular `Lojasiewicz1963` is a named theorem parameter, never an axiom.
-/
open Filter MeasureTheory
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ConvergesToEquilibrium : Prop :=
  ∀ θ : V → ℝ, ∃ p, IsEquilibrium G p ∧ Tendsto (flow G θ) atTop (𝓝 p)

/-- The missing static P2 input, stated for flat equilibria rather than local minima. -/
def FlatSquareExclusion717 : Prop :=
  AugmentedConnectivityGE G (717/1000) →
    ∀ p, IsFlat G p → ¬IsSync p → IsSquare p

def OrdinaryBasin : Set (V → ℝ) :=
  {θ | ∃ p, IsOrdinarySaddle G p ∧ Tendsto (flow G θ) atTop (𝓝 p)}

def FlatSquareBasin : Set (V → ℝ) :=
  {θ | ∃ p, IsFlat G p ∧ IsSquare p ∧ ¬IsSync p ∧
    Tendsto (flow G θ) atTop (𝓝 p)}

/-- PROVED CONDITIONAL: all four substantive bridges below still need proofs.
The explicitly named Łojasiewicz hypothesis is used only through the (as yet
unproved) convergence bridge `convergence_of_lojasiewicz`. -/
theorem almostGlobalSync_of_endpoint_obligations
    (lojasiewicz1963 : Lojasiewicz1963 G)
    (convergence_of_lojasiewicz : Lojasiewicz1963 G → ConvergesToEquilibrium G)
    (flat_square_exclusion : FlatSquareExclusion717 G)
    (ordinary_basin_null : volume (OrdinaryBasin G) = 0)
    (flat_square_basin_null : volume (FlatSquareBasin G) = 0)
    (hG : AugmentedConnectivityGE G (717/1000)) : AlmostGlobalSync G (flow G) := by
  have ho := compl_mem_ae_iff.mpr ordinary_basin_null
  have hs := compl_mem_ae_iff.mpr flat_square_basin_null
  filter_upwards [ho, hs] with θ hθo hθs
  obtain ⟨p, hp, hlim⟩ := convergence_of_lojasiewicz lojasiewicz1963 θ
  refine ⟨p, hp, ?_, hlim⟩
  by_contra hns
  rcases equilibrium_flat_or_ordinary G hp with hf | hord
  · exact hθs ⟨p, hf, flat_square_exclusion hG p hf hns, hns, hlim⟩
  · exact hθo ⟨p, hord, hlim⟩

/-- Transfer of the conditional result to the original minimum-degree convention. -/
theorem almostGlobalSync_of_connectivity_and_endpoint_obligations
    (lojasiewicz1963 : Lojasiewicz1963 G)
    (convergence_of_lojasiewicz : Lojasiewicz1963 G → ConvergesToEquilibrium G)
    (flat_square_exclusion : FlatSquareExclusion717 G)
    (ordinary_basin_null : volume (OrdinaryBasin G) = 0)
    (flat_square_basin_null : volume (FlatSquareBasin G) = 0)
    (hG : ConnectivityGE G (717/1000)) : AlmostGlobalSync G (flow G) :=
  almostGlobalSync_of_endpoint_obligations G lojasiewicz1963 convergence_of_lojasiewicz
    flat_square_exclusion ordinary_basin_null flat_square_basin_null
    (augmented_of_connectivity G (by norm_num) hG)
end Kuramoto.P3
