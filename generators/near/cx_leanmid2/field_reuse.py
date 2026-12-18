"""Propose reuse only for identical full patch-list data; Lean proves the equality."""
from pathlib import Path
import re,hashlib,json

def payload(text):
 return text[text.index('def p0 : Patch'):text.rindex('\nend B')]

def reuse_root(namespace,idx,text):
 root=Path('lean/Kuramoto/Middle');data=root/namespace/f'B{idx}Data.lean'
 target=payload(data.read_text())
 dirs=['SignedBases']+(['W8Bases'] if namespace=='W6Bases' else [])
 match=None
 for folder in dirs:
  for p in sorted((root/folder).glob('B*Data.lean')):
   if payload(p.read_text())==target:
    match=p;break
  if match:break
 if match is None:return text,None
 oldns=match.parent.name;oldidx=int(re.search(r'B(\d+)Data',match.stem).group(1))
 old=f'Kuramoto.Middle.{oldns}.B{oldidx}'
 lines=[x for x in text.splitlines() if not x.startswith(f'import Kuramoto.Middle.{namespace}.B{idx}C')]
 text=f'import Kuramoto.Middle.{namespace}.B{idx}Data\nimport {old}\n'+'\n'.join(lines)+'\n'
 theorem=f'theorem exact_fields : xs0 = {old}.xs0 := rfl\ntheorem verified : BaseVerified xs0 := by\n  rw [exact_fields]\n  exact {old}.verified\n'
 text,count=re.subn(r'theorem verified : BaseVerified xs0 :=\n.*?(?=theorem posCover)',lambda _:theorem,text,flags=re.S)
 assert count==1,(namespace,idx,count)
 record=dict(index=idx,namespace=namespace,reused_from=old,data=str(data),payload_sha256=hashlib.sha256(target.encode()).hexdigest())
 return text,record

def record_reuse(key,r):
 p=Path(key.lower()+'-field-reuse.json')
 records=json.loads(p.read_text()) if p.exists() else []
 records=[x for x in records if x['index']!=r['index']]+[r];records.sort(key=lambda x:x['index'])
 p.write_text(json.dumps(records,indent=2)+'\n')
