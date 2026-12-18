"""Grouped exact factor definitions and matching checks, with unchanged row names."""
from m1_factor_data import *

def emit_groups(d,size=6):
 groups=[]
 for group,offset in enumerate(range(0,42,size)):
  intname=f'M1FactorInts{d}G{group}';matchname=f'M1FactorData{d}G{group}'
  a='import Kuramoto.Near.M1Bilinear\n'+head
  b=f'import Kuramoto.Near.M1PairSound\nimport Kuramoto.Near.{intname}\n'+head
  for p in range(offset,min(42,offset+size)):
   _,_,dl,il,dr,ir=make(d,p)
   def ints(rows):return '['+','.join('['+','.join(map(str,f))+']' for f in rows)+']'
   a+=f'namespace Factors{d}_{p}\ndef dl : ℤ := {dl}\ndef dr : ℤ := {dr}\n'
   a+=f'def left : List (List ℤ) := {ints(il)}\ndef right : List (List ℤ) := {ints(ir)}\nend Factors{d}_{p}\n'
   b+=f'namespace Factors{d}_{p}\n'
   for side,denn in [('left','dl'),('right','dr')]:
    b+=f'theorem {side}_match (k : Fin 33) : Bilinear.coeffCheck ((Factor.{side} {d} {p}).getD k.val []) ({side}.getD k.val []) {denn} = true := by\n  fin_cases k <;> decide +kernel\n'
   b+=f'def certificate : FactorCertificate {d} {p} := ⟨dl,dr,(left.getD · []),(right.getD · []),left_match,right_match⟩\nend Factors{d}_{p}\n'
  (out/(intname+'.lean')).write_text(a+end)
  (out/(matchname+'.lean')).write_text(b+end)
  groups.append((intname,matchname))
 return groups
