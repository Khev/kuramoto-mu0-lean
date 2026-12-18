"""Untrusted proposals; reuses frozen round-three emitters without edits."""
from pathlib import Path
import sys
name=sys.argv[1]
task_fragment_name=name
assert name in ['edge13','edge12']
ns={'edge13':'M6Edge13','edge12':'M6Edge12'}[name]
j=1;k=int(name[-1])
base=Path('emit_m6_edge23.py').read_text()
from raw_scalar_reader_round4 import adapt_fast
base=adapt_fast(base)
if '--width' in sys.argv:
 from patch_scalar_width_round4 import adapt_width
 base=adapt_width(base)
if '--cache' in sys.argv:
 from patch_scalar_cache_round4 import adapt
 base=adapt(base)
setup="U=clip(sector(1,rat('.265'),rat('.299')),lin('-.235',**{'WABC'[%d]:1}))\nC=list(leaves(data('M6','trees/%s.json'),U,1,750,1060))\nassert len(C)==%d"%(k,name,6 if k==3 else 166)
base=base.replace("U=clip(sector(2,rat('.265'),rat('.285')),lin('-.235',C=1))\nC=list(leaves(data('M6','trees/edge23.json'),U,2,750,1060))\nassert len(C)==2",setup)
base=base.replace('M6Edge23',ns).replace('m6-edge23-proposals.json',f'm6-{name}-proposals-round4.json').replace('edge23 actual-field','%s actual-field'%name)
base=base.replace('check box 2 moments','check box 1 moments')
base=base.replace("def box : Poly.Box := ⟨750,1060,[","def box : Poly.Box := ⟨{int(L*10000)},{int(H*10000)},[")
layout=Path('emit_edge23_layouts.py').read_text().split("head='namespace")[1]
layout="head='namespace"+layout
layout=layout.replace('M6Edge23',ns).replace('Recipe 2','Recipe 1').replace('(j:=2)','(j:=1)').replace('(Or.inr rfl)','(Or.inl rfl)')
# Each fragment uses its own frozen-template snapshot and data receipt.
Path('round4_templates').mkdir(exist_ok=True)
Path(f'round4_templates/{name}_scalar.py').write_text(base)
Path(f'round4_templates/{name}_layouts.py').write_text(layout)
exec(compile(base,f'round4_templates/{name}_scalar.py','exec'))
meta=json.loads(Path(f'm6-{task_fragment_name}-proposals-round4.json').read_text())
rawstats={r['index']:r for r in json.load(open('m6-rational-stats.json'))}
exec(compile(layout,f'round4_templates/{name}_layouts.py','exec'))
