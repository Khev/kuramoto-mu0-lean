"""Regenerate the entire W6 certificate source in memory; never rewrite Lean."""
import sys,runpy,json,os
from pathlib import Path
sys.dont_write_bytecode=True
old=Path.write_text;checked=[]
def compare(p,data,*args,**kwargs):
 if p.suffix=='.lean':
  assert p.read_text()==data,('nonreproducible W6 source',str(p))
  checked.append(str(p))
 return len(data)
Path.write_text=compare
for script,args in [('emit_w6_signed.py',['W6','t5','t4']),('emit_w6_scalar.py',['W6','t5']),('emit_w6_mesh.py',[]),('emit_w6_layouts.py',[]),('emit_w6_assembly.py',[])]:
 sys.argv=[script,*args];runpy.run_path(script,run_name='__main__')
Path.write_text=old
assert len(checked)==329,len(checked)
Path('w6-reproduction.json').write_text(json.dumps(dict(status='CERTIFIED',exact_sources=len(checked),paths=checked),indent=2)+'\n')
print('CERTIFIED exact W6 in-memory reproduction',len(checked),'Lean sources',flush=True)
