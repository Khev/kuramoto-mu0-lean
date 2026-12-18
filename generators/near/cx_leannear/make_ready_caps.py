"""Propose exact integration of the owner's six closed CAPS fields."""
from pathlib import Path
import os
base=Path('lean/Kuramoto/Middle')
def fields(file,start,end):
 s=(base/file).read_text();s=s[s.index(start):s.index(end,s.index(start))]
 return [l for l in s.splitlines() if l.startswith('  ') and ' : ' in l]
a=fields('ReadyH106.lean','structure Remaining19','\ntheorem remaining22')
b=fields('ReadyW14.lean','structure Remaining17','\ntheorem remaining19')
other=lambda ls:[l for l in ls if not l.startswith('  CAPS_')]
s='import Kuramoto.Middle.ReadyW14\nimport Kuramoto.Middle.CAPS\n/-! Closed CAPS integration; all remaining original fields stay explicit. -/\nnamespace Kuramoto.Middle.ReadyCAPS\nopen Mu0 Kuramoto.Near\n'
s+='structure Remaining13 : Prop where\n'+'\n'.join(other(a))+'\n'
s+='\ntheorem remaining19 (d : Remaining13) : ReadyH106.Remaining19 :=\n  {\n'
for line in a:
 f=line.strip().split(' : ',1)[0];rhs='CAPS.'+f if f.startswith('CAPS_') else 'd.'+f
 s+='    '+f+' := '+rhs+'\n'
s+='  }\n'
for f,typ in [('primary','Primary.Remaining'),('middle_exclusion','MiddleExclusion')]:
 s+=f'\ntheorem {f} (d : Remaining13) : {typ} := ReadyH106.{f} (remaining19 d)\n'
s+='\nstructure Alternative11 : Prop where\n'+'\n'.join(other(b))+'\n'
s+='\ntheorem remaining17 (d : Alternative11) : ReadyW14.Remaining17 :=\n  {\n'
for line in b:
 f=line.strip().split(' : ',1)[0];rhs='CAPS.'+f if f.startswith('CAPS_') else 'd.'+f
 s+='    '+f+' := '+rhs+'\n'
s+='  }\n'
for f,target,typ in [('primary_via_U106','primary','Primary.Remaining'),('middle_via_U106','middle_exclusion','MiddleExclusion')]:
 s+=f'\ntheorem {f} (d : Alternative11)\n    (u0 : Zone 1 (3/40) (53/500) (26267/100000) (299/1000))\n    (u1 : Zone 2 (3/40) (53/500) (26267/100000) (57/200)) : {typ} :=\n  ReadyW14.{target} (remaining17 d) u0 u1\n'
s+='end Kuramoto.Middle.ReadyCAPS\n'
p=Path(os.environ.get('W14_GENERATED_ROOT',str(base)))/'ReadyCAPS.lean'
if not p.exists() or p.read_text()!=s:p.write_text(s)
