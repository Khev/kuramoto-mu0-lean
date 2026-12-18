"""Private missing-only source/artifact import, rejecting any source conflict."""
from pathlib import Path
import shutil,json,sys,hashlib
src=Path(sys.argv[1]); roots=sys.argv[2:]; dest=Path('lean'); deps={}
def visit(m):
 if m in deps:return
 p=src/(m.replace('.','/')+'.lean')
 if not p.exists():return
 deps[m]=p
 for line in p.read_text().splitlines():
  if line.startswith('import '):
   for d in line[7:].split():visit(d)
for m in roots:visit(m)
conf=[m for m,p in deps.items() if (dest/p.relative_to(src)).exists() and (dest/p.relative_to(src)).read_bytes()!=p.read_bytes()]
assert not conf,conf
ns=nc=0
for m,p in deps.items():
 q=dest/p.relative_to(src)
 if not q.exists():q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);ns+=1
 for b in ['lib/lean','ir']:
  for a in (src/'.lake/build'/b/Path(m.replace('.','/')).parent).glob(Path(m.replace('.','/')).name+'.*'):
   z=dest/a.relative_to(src)
   if not z.exists():z.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(a,z);nc+=1
print(json.dumps(dict(closure=len(deps),sources=ns,artifacts=nc)))
