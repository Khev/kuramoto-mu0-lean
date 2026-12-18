"""Split independent exact proxy matches into build-parallel modules."""
from pathlib import Path
import re,sys,json
name=sys.argv[1];ns={'edge13':'M6Edge13','edge12':'M6Edge12'}[name]
out=Path('lean/Kuramoto/Middle')/ns;p=out/'Proxies.lean';s=p.read_text()
header=s.split(f'namespace Kuramoto.Middle.{ns}\n')[0]
head=f'namespace Kuramoto.Middle.{ns}\nopen Kuramoto.Near Mu0 SignedScalar TiltedScalar\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
body=s.split(f'namespace Kuramoto.Middle.{ns}\n')[1]
scale=re.search(r'def scale : ℤ := (\d+)',body)[1]
data=header+head+f'def scale : ℤ := {scale}\n';modules=[]
for m in re.finditer(r'namespace (H\d+)\n(.*?)end \1\n',body,re.S):
 key=m[1];block=m[2];defs,thm=block.split('theorem matched :',1)
 data+=f'namespace {key}\n'+defs+f'end {key}\n'
 part='import Kuramoto.Middle.'+ns+'.ProxiesData\n'+head+f'namespace {key}\ntheorem matched :'+thm+f'end {key}\nend Kuramoto.Middle.{ns}\n'
 mod='Proxies'+key;modules.append(mod);(out/(mod+'.lean')).write_text(part)
assert modules
(out/'ProxiesData.lean').write_text(data+f'end Kuramoto.Middle.{ns}\n')
p.write_text(''.join(f'import Kuramoto.Middle.{ns}.{m}\n' for m in modules))
print('CERTIFIED proposed proxy match split',ns,len(modules),flush=True)

for scalar in out.glob('C*K*.lean'):
 if re.fullmatch(r'C\d+K\d+',scalar.stem):
  txt=scalar.read_text().replace(f'import Kuramoto.Middle.{ns}.Proxies\n',f'import Kuramoto.Middle.{ns}.ProxiesData\n')
  scalar.write_text(txt)
