"""Propose exact whole-field equalities to earlier checked signed packets."""
from pathlib import Path
import re,json,hashlib,os
from w14_reuse_probe import payload,trim
r=Path(os.environ.get('W14_REUSE_ROOT','lean/Kuramoto/Middle'));canonical=Path('lean/Kuramoto/Middle');known={}
for folder in ['SignedBases','W8Bases','W6Bases']:
 for p in sorted((canonical/folder).glob('B*Data.lean')):
  body=payload(p.read_text());known.setdefault(hashlib.sha256(body.encode()).hexdigest(),folder+'.'+p.stem[:-4])
records=[]
for p in sorted((r/'W14RawBases').glob('B*Data.lean')):
 old=p.read_text();s=trim(old)
 if s!=old:p.write_text(s)
 idx=int(p.stem[1:-4]);ref=known.get(hashlib.sha256(payload(s).encode()).hexdigest())
 if ref is None:continue
 assert 'def N : ℕ := 1000\n' in s
 target='Kuramoto.Middle.'+ref
 text=f'''import Kuramoto.Middle.W14RawBases.B{idx}Data
import {target}
namespace Kuramoto.Middle.W14RawBases.B{idx}
open Kuramoto.Near PolygonAssembly
/-- Equality of all prices, fields, coordinates and every chart patch. -/
theorem exact_fields : xs0={target}.xs0 := rfl
theorem baseVerified : BaseVerified xs0 := by
  rw [exact_fields]
  exact {target}.verified
theorem priced : PriceVerified xs0 N := priceVerified_of_base baseVerified
end Kuramoto.Middle.W14RawBases.B{idx}
'''
 root=r/'W14RawBases'/f'B{idx}.lean'
 if root.read_text()!=text:root.write_text(text)
 records.append(dict(index=idx,from_module=target,payload_sha256=hashlib.sha256(payload(s).encode()).hexdigest()))
Path('w14-field-reuse.json').write_text(json.dumps(records,indent=1)+'\n')
print('CERTIFIED proposed exact field reuse',len(records))
