import Kuramoto.Near.M1Complete
import Kuramoto.Near.U1Near3
namespace Kuramoto.Near
/-- The M1 production fields and the U1 owner's closed angular theorem. -/
theorem near_exclusion : Mu0.NearExclusion :=
  near_of_angular Ultra.AngularData.angular
end Kuramoto.Near
