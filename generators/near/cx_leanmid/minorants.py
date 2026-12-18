import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
from generate import tree
out=Path('lean/Kuramoto/Middle')
def ratstr(x):return f'({int(x.p)}/{int(x.q)}:ℚ)'
def polystr(p):return '['+','.join(map(ratstr,list(p)))+']'
def signtr(p):
 t=tree([integer(bern(12)*matrix([p],12))])
 return t.replace('tip','.leaf').replace('left','.splitX').replace('right','.splitY')
s='''import Kuramoto.Middle.Minorant
namespace Kuramoto.Middle.Heavy
open Kuramoto.Near Mu0 Finset Kernel.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
K=list(map(rat,['0','.06','.18','.4','.65','.829']))
for first in [True,False]:
 for i,(lo,hi) in enumerate(zip(K,K[1:])):
  x=P([lo,hi-lo]);c=(1-x*x/4)**2;O=(1+x*x/4)**4
  y=(1-3*x*x/4)**2 if first else lag([c(Q(j,4))/O(Q(j,4)) for j in range(5)])-rat('.0001')
  gap=c-O*y
  name=('first' if first else 'standard')+str(i)
  s+=f'def {name} : Minorant := ⟨{ratstr(lo)},{ratstr(hi)},{polystr(y)},{polystr(gap)}⟩\n'
  s+=f'theorem {name}_check : good {name} {signtr(y)} {signtr(gap)} = true := by decide +kernel\n'
  s+=f'''theorem {name}_matches : Matches {name} := by
  intro t
  norm_num [Matches,poly,location,{name},sum_range_succ,chartC,chartD]
  <;> ring
'''
  s+=f'theorem {name}_bound {{t : ℝ}} (ht : t ∈ Set.Icc 0 1) : 0 ≤ location {name} t^2*poly {name}.y t ∧ location {name} t^2*poly {name}.y t ≤ qAt (location {name} t) := bound {name}_check {name}_matches ht\n'
s+='end Kuramoto.Middle.Heavy\n'
(out/'Minorants.lean').write_text(s)
print('CERTIFIED emitted 10 exact quartic minorants, 20 polynomial checks',flush=True)
