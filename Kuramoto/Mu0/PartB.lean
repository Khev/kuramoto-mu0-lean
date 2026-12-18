import Kuramoto.Mu0.Flat
import Kuramoto.P3.FlatSquareNull
import Kuramoto.P3.Assembly
import Kuramoto.P3.SaddleSpectral
import Kuramoto.P3.AsmConvergence

/-! ms_lean Part B. PROVED, conditional on the three region exclusions and on the
named Prop `Lojasiewicz1963` (a hypothesis, not an axiom): almost-global synchrony
at mu0. The first theorem restates ms_check F436 (`MsCheckDyn`) verbatim in-tree. -/
open Filter MeasureTheory
open scoped Topology
namespace Kuramoto.PartB
open Kuramoto Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- ms_check F436: generic-μ conditional assembly (copied from xcheck/dyn/mu0cond.lean). -/
theorem almostGlobalSync_of_flat_exclusion {μ : ℝ} (hμ : 11/16 < μ)
    (loj : Lojasiewicz1963 G)
    (excl : ∀ p, IsFlat G p → ¬IsSync p → P3.IsSquare p)
    (hG : AugmentedConnectivityGE G μ) : AlmostGlobalSync G (flow G) := by
  have ho := compl_mem_ae_iff.mpr (ordinary_basin_null G)
  have hs := compl_mem_ae_iff.mpr (flat_square_basin_null G hμ hG)
  filter_upwards [ho, hs] with θ hθo hθs
  obtain ⟨p, hp, hlim⟩ := asm_convergence_of_lojasiewicz G loj θ
  refine ⟨p, hp, ?_, hlim⟩
  by_contra hns
  rcases equilibrium_flat_or_ordinary G hp with hf | hord
  · exact hθs ⟨p, hf, excl p hf hns, hns, hlim⟩
  · exact hθo ⟨p, hord, hlim⟩

/-- Paper 4 Theorem 1(b), modulo the region exclusions and Łojasiewicz:
if every vertex has degree at least mu0 (n-1), almost every initial phase
vector converges to a synchronized equilibrium. -/
theorem almost_global_sync
    (near : Mu0.NearExclusion) (middle : Mu0.MiddleExclusion) (far : Mu0.FarExclusion)
    (loj : Lojasiewicz1963 G) (hG : ConnectivityGE G mu0) :
    AlmostGlobalSync G (flow G) :=
  almostGlobalSync_of_flat_exclusion G
    (by have := Mu0.far_floor_lt_mu0; linarith) loj
    (fun p hp hns => Mu0.flat_exclusion near middle far G hG p hp hns)
    (augmented_of_connectivity G Mu0.mu0_lt_one.le hG)

end Kuramoto.PartB
