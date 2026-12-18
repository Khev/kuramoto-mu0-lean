"""Emit the data, row matches, and arithmetic for H25."""
import sys,json,os,hashlib
from pathlib import Path
out=Path('lean/Kuramoto/Envelope/M6')
aliases=json.load(open('round3-field-aliases.json'))['M6']
tags=json.loads(Path('m6-envelope-tags.json').read_text())
def load(t):
 return json.loads(Path(f'm6_env_proposals/{t}.json').read_text())
def write(path,s):
 if path.exists() and path.read_text()==s:return
 path.parent.mkdir(parents=True,exist_ok=True)
 path.write_text(s)
def start(t):
 return f"""namespace Kuramoto.Middle.Fields.{t}.Signs
open Kuramoto.Near Kuramoto.Near.Central.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
def end(t):return f'end Kuramoto.Middle.Fields.{t}.Signs\n'
def dep(t,s):return f'import Kuramoto.Envelope.M6.{t}.{s}\n'
def ints(rows):
 return 'integerColumns% "'+'|'.join(','.join(map(str,f)) for f in rows)+'"'
def defs(i,row):
 dl,l,dr,r=row
 return f"""def dl{i} : ℤ := {dl}
def dr{i} : ℤ := {dr}
def left{i} : List (List ℤ) := {ints(l)}
def right{i} : List (List ℤ) := {ints(r)}
"""
def matches(t):
 d=load(t)
 s='import Kuramoto.Envelope.Read\nimport Kuramoto.Near.M1Bilinear\n'+start(t)
 rows=d['rows'];N=len(rows[0][1])
 s+=''.join(defs(i,row) for i,row in enumerate(rows))
 write(out/t/'Data.lean',s+end(t))
 s='import Kuramoto.Envelope.Middle\n'+f'import Kuramoto.Middle.Fields.{t}\n'+dep(t,'Data')+start(t)
 s+='open Kuramoto.Middle.Homogeneous\n'
 for i in range(len(rows)):
  s+=f'def q{i} := packet.pieces.get ⟨{i},by decide⟩\n'
  for side,den in [('left','dl'),('right','dr')]:
   s+=f"""theorem {side}_match{i} : ∀ i : Fin {N}, Bilinear.coeffCheck ((Dense.{side} packet q{i}).getD i.val []) ({side}{i}.getD i.val []) {den}{i} = true := by decide +kernel
def {side}Cert{i} : Kuramoto.Envelope.Matched {N} (Dense.{side} packet q{i}) :=
  ⟨{den}{i},({side}{i}.getD · []),{side}_match{i}⟩
"""
 write(out/t/'Matches.lean',s+end(t))
if __name__=='__main__':
 for t in sys.argv[1:] or tags: matches(t)
