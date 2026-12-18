from pathlib import Path
out=Path('lean/Kuramoto/Near')
s=(out/'Clip.lean').read_text()
t='''import Kuramoto.Near.Active
import Kuramoto.Near.Middle
namespace Kuramoto.Near.Poly
'''
t+=s[s.index('def Split.verify'):s.index('structure Box')]
t+=s[s.index('theorem Split.cover'):s.index('structure Root')]
t+=s[s.index('def Root.verify'):s.index('def Root.leaves')]
t+=s[s.index('theorem Root.cover'):]
t=t.replace('verify','fast').replace('cover','quick').replace('extendCheck','scan').replace('extend_ok c','scan_ok hb c')
r=(out/'Middle.lean').read_text()
t+='''
namespace Kuramoto.Near.Middle
open Mu0 Kuramoto.Near.Poly Exterior
variable {j : Fin 4} {a b l h : ℕ} {ts : List Middle.Line}
'''+r[r.index('theorem via_root'):r.index('lemma skip')].replace('via_root','via_fast').replace('Root.verify','Root.fast').replace('Root.cover','Root.quick')+'end Kuramoto.Near.Middle\n'
(out/'Quick.lean').write_text(t)
