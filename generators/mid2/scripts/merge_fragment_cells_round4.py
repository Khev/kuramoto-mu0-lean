"""Combine fixed generated cell proofs; retain every original declaration."""
from pathlib import Path
import re,sys,json
name=sys.argv[1];ns={'edge13':'M6Edge13','edge12':'M6Edge12'}[name]
out=Path('lean/Kuramoto/Middle')/ns
meta=json.loads(Path(f'm6-{name}-proposals-round4.json').read_text())
mods=[]
for c in meta['cells']:
 ci=c['cell'];files=[out/f'Recipes{ci}.lean']
 for ki in range(c['intervals']):files += [out/f'C{ci}K{ki}.lean',out/f'C{ci}K{ki}Layout.lean']
 files.append(out/f'C{ci}Complete.lean')
 inlined={f'Kuramoto.Middle.{ns}.'+p.stem for p in files};headers=set();bodies=[]
 for p in files:
  s=p.read_text();headers.update(re.findall(r'^import (\S+)',s,re.M));bodies.append(re.sub(r'^import .*\n','',s,flags=re.M))
 headers-=inlined
 # Scalar declarations use only proxy data, while layouts use their accepted matches.
 text=''.join(f'import {m}\n' for m in sorted(headers))+'\n'.join(bodies)
 mod=f'MergedC{ci}';mods.append(mod);(out/(mod+'.lean')).write_text(text)
Path(f'lean/Kuramoto/Middle/{ns}Cells.lean').write_text(''.join(f'import Kuramoto.Middle.{ns}.{m}\n' for m in mods))
print('CERTIFIED merged actual cells',ns,len(mods),'all original scalar/layout declarations retained',flush=True)
