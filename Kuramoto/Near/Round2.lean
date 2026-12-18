import Kuramoto.Near.M1Certified
import Kuramoto.Near.M1RawAll
import Kuramoto.Near.M1Deviation
import Kuramoto.Near.U1Config
import Kuramoto.Near.Final
/-! New proved arithmetic and real-field reductions from the second near round.
The two residual propositions below are not instantiated here. -/
namespace Kuramoto.Near

theorem near_of_fields (m : Central.Certificate.Fields Central.Certificate.packets)
    (a : Ultra.Angular) : Mu0.NearExclusion :=
  via_angular (Central.Certificate.strongTests m) a
end Kuramoto.Near
