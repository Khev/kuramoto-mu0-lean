from pathlib import Path
import os
p=Path('lean/Kuramoto/Middle/ReadyH106.lean').read_text();a=p.index('structure Remaining19');b=p.index('\ntheorem remaining22')
s='import Kuramoto.Middle.ReadyH106\nimport Kuramoto.Middle.W14Complete\n/-! Conditional final assembly via the exact alternative U106 zones. -/\nnamespace Kuramoto.Middle.ReadyW14\nopen Mu0 Kuramoto.Near\n'
s+=p[a:b].replace('Remaining19','Remaining17')
s='\n'.join(l for l in s.splitlines() if not l.startswith(('  M6_0 :','  M6_1 :')))+'\n'
s+='\ntheorem remaining19 (d : Remaining17)\n    (u0 : Zone 1 (3/40) (53/500) (26267/100000) (299/1000))\n    (u1 : Zone 2 (3/40) (53/500) (26267/100000) (57/200)) : ReadyH106.Remaining19 :=\n  {\n'
for l in p[a:b].splitlines():
 if l.startswith('  ') and ':' in l:
  f=l.strip().split(' :')[0]
  rhs={'M6_0':'W14Complete.M6_0_of_U106 u0','M6_1':'W14Complete.M6_1_of_U106 u1'}.get(f,'d.'+f)
  s+='    '+f+' := '+rhs+'\n'
s+='  }\n'
for f,typ in [('primary','Primary.Remaining'),('middle_exclusion','MiddleExclusion')]:
 s+=f'\ntheorem {f} (d : Remaining17)\n    (u0 : Zone 1 (3/40) (53/500) (26267/100000) (299/1000))\n    (u1 : Zone 2 (3/40) (53/500) (26267/100000) (57/200)) : {typ} :=\n  ReadyH106.{f} (remaining19 d u0 u1)\n'
s+='end Kuramoto.Middle.ReadyW14\n';q=Path(os.environ.get('W14_GENERATED_ROOT','lean/Kuramoto/Middle'))/'ReadyW14.lean'
if not q.exists() or q.read_text()!=s:q.write_text(s)
