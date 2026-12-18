import Kuramoto.Near.Angular
import Kuramoto.Near.MassCore
import Kuramoto.Near.Short
import Kuramoto.Near.E3
import Kuramoto.Near.Rays
import Kuramoto.Near.Local
import Kuramoto.Near.Applications
/-! Conditional reductions. These are the original finite-law statements. -/
namespace Kuramoto.Near
open Mu0

theorem near (u : Ultra.Tests) (c : Central.Tests) : NearExclusion :=
  near_assembly (Ultra.reduce Cone.complete u) (Central.reduce c) Cone.complete

theorem middle (d : Middle.Tasks) : MiddleExclusion :=
  Middle.assemble d

theorem critical (u : Ultra.Tests) (c : Central.Tests) (d : Middle.Tasks)
    (far : FarExclusion) : muC = mu0 :=
  critical_connectivity_eq (near u c) (middle d) far
end Kuramoto.Near

namespace Kuramoto.Near
theorem short_critical (t : Central.StrongTests) (u : Central.Core)
    (d : Middle.Tables) (far : Mu0.FarExclusion) : muC = mu0 :=
  Mu0.critical_connectivity_eq (Central.short t u) (Middle.by_tables d) far
end Kuramoto.Near

namespace Kuramoto.Near
theorem short_near (t : Central.StrongTests) (u : Ultra.TestsOnCore) :
    Mu0.NearExclusion := Central.short t (Ultra.core u)
end Kuramoto.Near

namespace Kuramoto.Near
theorem via_angular (t : Central.StrongTests) (u : Ultra.Angular) :
    Mu0.NearExclusion := short_near t (Ultra.angular_core u)

theorem via_tables (t : Central.StrongTests) (u : Ultra.Angular) (d : Middle.Tables)
    (far : Mu0.FarExclusion) : muC = mu0 :=
  Mu0.critical_connectivity_eq (via_angular t u) (Middle.by_tables d) far
end Kuramoto.Near
