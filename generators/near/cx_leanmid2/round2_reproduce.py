"""Regenerate proposals in memory and require exact Lean source equality."""
from pathlib import Path
import runpy,json
old=Path.write_text
checked=[]
def check(p,data,*a,**kw):
 if p.suffix=='.lean':
  assert p.read_text()==data,('nonreproducible Lean source',str(p))
  checked.append(str(p));return len(data)
 return old(p,data,*a,**kw)
Path.write_text=check
runpy.run_path('emit_layouts.py',run_name='__main__')
runpy.run_path('emit_w11_assembly.py',run_name='__main__')
Path.write_text=old
assert len(checked)==60,len(checked)
Path('round2-reproduction.json').write_text(json.dumps(dict(status='CERTIFIED',exact_sources=len(checked),paths=checked),indent=2)+'\n')
print('CERTIFIED exact in-memory reproduction',len(checked),'Lean sources')
