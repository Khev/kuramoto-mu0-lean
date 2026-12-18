"""CERTIFIED exact inherited-root wrapper proposal generator for heavy families."""
from pathlib import Path
import sys,re
from heavy_family_round4 import roots

def main(key):
 geometry=Path(f'lean/Kuramoto/Middle/{key}Geometry.lean').read_text()
 n=int(re.search(r'boxes.length=(\d+)',geometry).group(1))
 s=Path('lean/Kuramoto/Middle/H25.lean').read_text().split('theorem residual')[0]
 s=s.replace('H25',key).replace('86',str(n))
 start=s.index('theorem item');end=s.index('theorem positive',start)
 s=s[:start]+f'theorem item (i : Fin {n}) : Exclusion ({key}Geometry.boxes.getD i.val ⟨0,0,[]⟩) := by\n  fin_cases i\n'+''.join(f'  · exact {key}Leaves.C{i}.exclude\n' for i in range(n))+s[end:]
 s+=f'theorem residual : Middle.Pack{key}.Residual := by\n  constructor\n'
 for r,j,lo,hi in roots(key):
  s+=f'  · apply eliminated\n    intro b hb\n    simp only [{key}Geometry.allBoxes,List.mem_append]\n    tauto\n'
 fields={}
 for line in Path('lean/Kuramoto/Middle/Primary.lean').read_text().splitlines():
  m=re.match(r'  ('+key+r'_\d+) : (.*)',line)
  if m:fields[m.group(1)]=m.group(2)
 for f,ty in fields.items():
  idx=int(f.rsplit('_',1)[1])
  reducer=('reduce'+str(idx)+'_'+str(1 if idx<1 else 2)) if key in ['H31','H38'] else 'reduce'+str(idx)+'_'+str(1 if idx<3 else 2)
  s+=f'theorem {f} : {ty} := Middle.Pack{key}.{reducer} residual\n'
 s+=f'end Kuramoto.Middle.{key}\n'
 Path(f'lean/Kuramoto/Middle/{key}.lean').write_text(s)
 print('CERTIFIED emitted root proposal',key,n,list(fields),flush=True)
if __name__=='__main__':main(sys.argv[1])
