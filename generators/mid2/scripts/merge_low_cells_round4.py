from pathlib import Path
import re,json,sys
part=sys.argv[1];ns='M6Low'+part.capitalize();out=Path('lean/Kuramoto/Middle')/ns
from shared_preparation_window_round5 import wait_before_core1
wait_before_core1(part)
indices=[int(i) for i in sys.argv[2:]]
if not indices:indices=sorted(int(p.name[1:-5]) for p in out.glob('C[0-9]*.lean') if re.fullmatch('C[0-9]+.lean',p.name))
for ci in indices:
 s=(out/f'C{ci}.lean').read_text();scalarfiles=sorted(out.glob(f'C{ci}K*Scalar.lean'),key=lambda p:int(re.search(r'K(\d+)',p.name)[1]))
 files=[out/f'C{ci}Moments.lean',out/f'C{ci}Recipes.lean']
 for p in scalarfiles:files += [p,out/p.name.replace('Scalar','Layout')]
 files += [out/f'C{ci}.lean']
 inlined={f'Kuramoto.Middle.{ns}.'+p.stem for p in files};headers=set();bodies=[]
 for p in files:
  txt=p.read_text();headers.update(re.findall(r'^import (\S+)',txt,re.M));bodies.append(re.sub(r'^import .*\n','',txt,flags=re.M))
 (out/f'MergedC{ci}.lean').write_text(''.join(f'import {m}\n' for m in sorted(headers-inlined))+'\n'.join(bodies))
print('CERTIFIED merged Low-interface proposals',part,len(indices))
