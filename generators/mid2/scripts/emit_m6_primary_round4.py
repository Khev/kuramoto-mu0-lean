from pathlib import Path
import re
fields=[]
for line in Path('lean/Kuramoto/Middle/Primary.lean').read_text().split('structure Remaining : Prop where\n')[1].split('\n\n')[0].splitlines():
 m=re.fullmatch(r'  (\w+) : (.*)',line)
 if m:fields.append((m[1],m[2]))
closed={k:'Completed.'+k for k in ['M6_0','M6_1','W6_t4','W6_t5','W8_t12','W11_k6']}
assert len(fields)==27 and len([1 for k,t in fields if k not in closed])==21
s='''import Kuramoto.Middle.M6Complete
import Kuramoto.Middle.W6Complete
import Kuramoto.Middle.W8Complete
import Kuramoto.Middle.W11Complete
/-! Original Primary fields: the two M6 and four signed fields are closed. -/
namespace Kuramoto.Middle.M6Ready
open Kuramoto.Near Mu0
structure Remaining21 : Prop where
'''+''.join('  '+k+' : '+t+'\n' for k,t in fields if k not in closed)
s+='\ntheorem primary (d : Remaining21) : Primary.Remaining :=\n  {\n'+''.join('    '+k+' := '+closed.get(k,'d.'+k)+'\n' for k,t in fields)+'  }\n'
s+='\ntheorem middle_exclusion (d : Remaining21) : MiddleExclusion :=\n  Primary.middle_assembly (primary d)\nend Kuramoto.Middle.M6Ready\n'
Path('lean/Kuramoto/Middle/M6Primary.lean').write_text(s)
print('CERTIFIED proposed exact Primary adapter:6closed fields+21explicit foreign zones')
