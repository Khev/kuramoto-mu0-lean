from u1_angular import *
s='''import Kuramoto.Near.U1AngularData
namespace Kuramoto.Near.Ultra.AngularData
noncomputable section
set_option maxHeartbeats 0
'''
for i,(name,v) in enumerate(wanted.items()):
 pr='(bounds hh)'+'.2'*i
 if i<len(wanted)-1:pr+='.1'
 s+=f'theorem bound_{name} {{V r t : ℝ}} (hh : Assumptions V r t) : Span {rs(v.l)} {rs(v.u)} ({name} V r t) := {pr}\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1BoundAccess.lean').write_text(s)
