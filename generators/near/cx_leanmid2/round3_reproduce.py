from pathlib import Path
import sys,json,hashlib,runpy,time
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
seen={};original=Path.write_text
def compare(p,text,*args,**kwargs):
 if p.suffix=='.lean':
  assert p.exists(),('missing regenerated source',p)
  assert p.read_text()==text,('generated source mismatch',p)
  seen[str(p)]=hashlib.sha256(text.encode()).hexdigest()
 return len(text)
Path.write_text=compare
start=time.monotonic()
try:
 import emit_m6_rational as raw
 stats=[]
 for r in json.load(open('m6-rational-index.json')):stats.append(raw.emit('M6',r['name'],r['index']))
 compare(Path('lean/Kuramoto/Middle/M6RationalBank.lean'),''.join(f'import Kuramoto.Middle.M6RationalBases.B{r["index"]}\n' for r in stats))
 assert stats==json.load(open('m6-rational-stats.json'))
 import m6_env_emit as e,m6_env_arithmetic as a
 e.write=compare;a.write=compare
 for tag in e.tags:e.matches(tag);a.emit(tag,clean=False)
 compare(Path('lean/Kuramoto/Envelope/M6.lean'),''.join(f'import Kuramoto.Envelope.M6.{t}.Complete\n' for t in e.tags))
 runpy.run_path('make_m6_sources.py',run_name='__main__')
 runpy.run_path('emit_m6_edge23.py',run_name='__main__')
 runpy.run_path('emit_edge23_layouts.py',run_name='__main__')
 runpy.run_path('emit_edge23_geometry.py',run_name='__main__')
finally:Path.write_text=original
r=dict(status='CERTIFIED exact in-memory regeneration',sources=len(seen),sha256=seen,wall=time.monotonic()-start)
Path('round3-reproduction.json').write_text(json.dumps(r,indent=2)+'\n');print('CERTIFIED reproduced source count',len(seen),flush=True)
