"""Generate fixed-mean M6 source/cell proposals using copied Low interfaces."""
from pathlib import Path
import sys,runpy,json,time
part=sys.argv[1];assert part in ['core1','core2','edge12']
s=Path(f'round4_templates/{part}_low_emit.py').read_text()
from patch_low_width_round4 import adapt_low_width
s=adapt_low_width(s)
from patch_low_batch_round4 import adapt_low_batch
s=adapt_low_batch(s)
# Freeze the choice per family. A later successful optional benchmark cannot
# silently change the regeneration of an already emitted original-checker family.
modefile=Path(f'm6-{part}-scalar-mode-round4.json')
if modefile.exists():mode=json.loads(modefile.read_text())
else:
 mode=dict(mode='original',part=part)
 gate=Path('whole-basis-adoption-round4.json')
 if part!='core2' and gate.exists():
  receipt=json.loads(gate.read_text())
  if receipt.get('status')==0 and receipt.get('adopt') is True:
   import hashlib
   assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==d for p,d in receipt['inputs'].items()),'optional scalar helper changed after acceptance'
   mode=dict(mode='fast_basis',part=part,gate='whole-basis-adoption-round4.json',inputs=receipt['inputs'])
 modefile.write_text(json.dumps(mode,indent=2)+'\n')
assert mode['part']==part and mode['mode'] in ['original','fast_basis']
if mode['mode']=='fast_basis':
 import hashlib
 assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==d for p,d in mode['inputs'].items()),'frozen scalar implementation inputs changed'
 from patch_fast_low_basis_round4 import adapt_fast_basis
 s=adapt_fast_basis(s)
print('CERTIFIED frozen scalar implementation',mode['part'],mode['mode'],flush=True)
Path(f'round4_templates/{part}_low_width_emit.py').write_text(s)
g={'__name__':'round4_low_generator'};exec(compile(s,f'round4_templates/{part}_low_width_emit.py','exec'),g)
if '--primitives' in sys.argv:g['primitives']()
if '--all' in sys.argv:indices=range(len(g['C']))
else:indices=[int(i) for i in sys.argv[2:] if i.isdigit()]
ledger=[]
for i in indices:
 ledger.append(g['emit'](i))
 Path(f'm6-{part}-cell-proposals-round4.json').write_text(json.dumps(ledger,indent=2)+'\n')
