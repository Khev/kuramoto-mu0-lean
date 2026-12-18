import Kuramoto.Near.Round2
import Kuramoto.Near.M1Envelope
namespace Kuramoto.Near
/-- Concrete envelopes imply the unchanged near exclusion once the separately
owned U1 angular proposition is supplied. -/
theorem near_of_pair_envelopes (h : Central.Certificate.PairEnvelopes) (a : Ultra.Angular) :
    Mu0.NearExclusion := near_of_fields (Central.Certificate.fields_of_pairEnvelopes h) a
end Kuramoto.Near
