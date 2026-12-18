from pathlib import Path
import re
out=Path('lean/Kuramoto/Near')
s='''import Kuramoto.Near.MiddleJoin
import Kuramoto.Near.Polar
namespace Kuramoto.Near.Middle
open Mu0 Kuramoto.Near.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 50000
structure Tables : Prop where
'''
sol='theorem reductions (h : Tables) : Tasks := by\n  constructor\n'
for k in re.findall(r'^  (\w+) : Pack\w+.Residual',(out/'MiddleJoin.lean').read_text(),re.M):
    sol+='  · constructor\n'
    for name in re.findall(r' : (\w+).Left',(out/f'Pack{k}.lean').read_text()):
        j,l,u=re.search(r'def Left : Prop := Eliminated (\d) \(T.leaves ⟨(\d+),(\d+),vs⟩\)',(out/f'{name}.lean').read_text()).groups()
        s+=f'  {name} : Prices {j} ({name}.T.leaves ⟨{l},{u},{name}.vs⟩)\n'
        sol+=f'    · exact priced (by decide +kernel) h.{name}\n'
s+='\n'+sol+'\ntheorem by_tables (h : Tables) : MiddleExclusion := assemble (reductions h)\nend Kuramoto.Near.Middle\n'
(out/'Applications.lean').write_text(s)
