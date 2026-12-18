from pathlib import Path
import re,hashlib,json
r=Path('lean/Kuramoto/Middle')
def payload(s):return s[s.index('def p0 : Patch'):s.rindex('\nend B')]
def trim(s):
 def fn(m):
  ps=re.findall(r'⟨[^⟩]+⟩',m[1])
  if len(ps)!=24:return m[0]
  n=24
  while n>12 and ps[n-1]=='⟨0,0,0,0,0⟩':n-=1
  return 'fun i => (['+','.join(ps[:n])+'] : List Poly4).getD i default'
 return re.sub(r'fun i => \(\[([^\n]*)\] : List Poly4\).getD i default',fn,s)
if __name__=='__main__':
 known={}
 for folder in ['SignedBases','W8Bases','W6Bases']:
  for p in sorted((r/folder).glob('B*Data.lean')):
   body=payload(p.read_text());known.setdefault(hashlib.sha256(body.encode()).hexdigest(),folder+'.'+p.stem[:-4])
 rows=[]
 for p in sorted((r/'W14RawBases').glob('B*Data.lean')):
  t=trim(p.read_text());h=hashlib.sha256(payload(t).encode()).hexdigest();idx=int(p.stem[1:-4]);ref=known.get(h)
  rows.append(dict(index=idx,reuse=ref,changed=t!=p.read_text()))
  print('CERTIFIED candidate full-field reuse',idx,ref)
 Path('w14-reuse-probe.json').write_text(json.dumps(rows,indent=1)+'\n')
