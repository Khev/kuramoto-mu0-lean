import LeanFar.LowConcrete.All
import LeanFar.HighConcrete.All

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Kuramoto.Mu0.LeanFar.Complete
open _root_.LeanFar
theorem far_exclusion : FarExclusion :=
  High.far_of_bottom_high LowConcrete.low_exclusion HighConcrete.high_exclusion
#print axioms far_exclusion

end Kuramoto.Mu0.LeanFar.Complete
