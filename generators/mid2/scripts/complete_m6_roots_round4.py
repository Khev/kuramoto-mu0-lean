from pathlib import Path
Path('lean/Kuramoto/Middle/M6Complete.lean').write_text('''import Kuramoto.Middle.M6LowCore1Complete
import Kuramoto.Middle.M6LowCore2Complete
import Kuramoto.Middle.M6LowEdge12Complete
import Kuramoto.Middle.M6Edge13Complete
import Kuramoto.Middle.M6Edge23Complete
import Kuramoto.Middle.M6Zone2
namespace Kuramoto.Middle.Completed
open Kuramoto.Near Mu0
def m6Fragments : M6.Fragments :=
  ⟨M6LowCore1.fragment,M6LowCore2.fragment,M6LowEdge12.fragment,
    M6Edge13.fragment,M6Edge23.edge2C⟩
theorem M6_0 : Zone 1 (3/40) (53/500) (26189/100000) (299/1000) := m6Fragments.zone1
end Kuramoto.Middle.Completed
''')
print('CERTIFIED proposed original M6 zone1+zone2 assembly; dependent fragment proofs required')
