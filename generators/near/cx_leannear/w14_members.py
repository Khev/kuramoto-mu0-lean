import json,re,os
from pathlib import Path
raw=json.load(open('w14-exact-index.json'));hom=json.load(open('../cx_leanmid/field-aliases.json'))['W14']
r=Path(os.environ.get('W14_GENERATED_ROOT','lean/Kuramoto/Middle'));folder=r/'W14Members';folder.mkdir(exist_ok=True)
imports=[];count=0
def write(p,s):
 if not p.exists() or p.read_text()!=s:p.write_text(s)
for directory,stem,ns,xs in [('W14RawBases',f'B{x["index"]}Data',f'W14RawBases.B{x["index"]}','xs0') for x in raw]+[('W14Dense',tag+'Data','W14Dense.'+tag,'xs') for tag in hom.values()]:
 txt=(r/directory/(stem+'.lean')).read_text();n=len(re.findall(r'^def p\d+ : Patch',txt,re.M));tag=ns.replace('.','_')
 s=f'import Kuramoto.Middle.{ns}Data\nnamespace Kuramoto.Middle.W14Members\n'
 for pi in range(n):
  proof='List.Mem.head _'
  for _ in range(pi):proof='List.Mem.tail _ ('+proof+')'
  s+=f'theorem {tag}p{pi} : {ns}.p{pi} ∈ {ns}.{xs} := {proof}\n';count+=1
 s+='end Kuramoto.Middle.W14Members\n';write(folder/(tag+'.lean'),s);imports.append('import Kuramoto.Middle.W14Members.'+tag+'\n')
write(r/'W14Members.lean',''.join(imports))
print('CERTIFIED member proposals',count)
