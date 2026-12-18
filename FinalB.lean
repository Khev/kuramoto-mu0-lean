import Final
import Kuramoto.Mu0.PartB

/-! ms_lean Part B (CoS GO 2026-12-17): Paper 4 Theorem 1(b) at mu0, with the
proved region exclusions from `Final`. Remaining hypothesis: the named Prop
`Kuramoto.P3.Lojasiewicz1963` (Łojasiewicz 1963), not an axiom. -/
namespace Kuramoto.FinalB

theorem almost_global_sync {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (loj : P3.Lojasiewicz1963 G) (hG : ConnectivityGE G mu0) :
    P3.AlmostGlobalSync G (P3.flow G) :=
  PartB.almost_global_sync G Final.near Final.middle Final.far loj hG

#check @almost_global_sync
#print axioms almost_global_sync

end Kuramoto.FinalB
