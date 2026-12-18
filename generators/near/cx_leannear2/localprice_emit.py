"""Exact local price decomposition and identification of the paid quadratic terms."""
from pathlib import Path
import re
S=Path('lean/Kuramoto/Near/U1AngularData.lean').read_text()
D=dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',S,re.M))
def deps(keys,stops=()):
 seen=set()
 def visit(k):
  if k in seen or k in stops:return
  seen.add(k)
  for d in re.findall(r'\bn\d+\b',D[k]):visit(d)
 for k in keys:visit(k)
 return sorted(seen,reverse=True)
def coeff(mode,i,e,j):
 k=f'{mode}{i}_{e}_{j}'
 return f'{k} V r t' if k in D else '(0:ℝ)'
s='''import Kuramoto.Near.U1LawMajorant
import Kuramoto.Near.U1QuarticJoin
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 3000000
'''
for e in [2,3]:
 for i in range(4):
  expr=f'X {i}*({coeff("same",i,e,0)})+X {(i+1)%4}*({coeff("adj",i,e,0)})+X {(i-1)%4}*({coeff("adj",(i-1)%4,0,e)})-mu0*'+(f'B V r t {i}' if e==2 else f'b3 V r t {i}')
  s+=f'def Q{i}_{e} (V r t : ℝ) (X : Fin 4 → ℝ) := {expr}\n'
for i in range(4):
 s+=f'lemma Q{i}_2_eq (V r t : ℝ) (X : Fin 4 → ℝ) : Q{i}_2 V r t X = X {i}*(1+shear V r t {i})+(X {i}-mu0)*B V r t {i}+X {(i+1)%4}*Fd{i} V r t+X {(i-1)%4}*Bd{i} V r t := by\n'
 keys=[f'same{i}_2_0',f'adj{i}_2_0',f'adj{(i-1)%4}_0_2']
 # Stop at cfg primitives; no cancellation needs their internal arithmetic here.
 stops={'n23','n24','n51','n62','n73','n79'}
 s+='  norm_num only ['+','.join([f'Q{i}_2','B','shear',f'Fd{i}',f'Bd{i}']+[f'{fam}{j}' for fam in ['B','L'] for j in ([0,1,2,3] if fam=='B' else ['00','11','22','33'])]+deps(keys,stops))+']\n  norm_num\n  ring\n'
for i in range(4):
 s+=f'theorem raw_price{i}_identity (V r t y : ℝ) (X : Fin 4 → ℝ) :\n    (∑ j, rawPrice V r t {i} y j*X j)-mu0*beta V r t {i} y =\n    (Q{i}_2 V r t X*y^2+Q{i}_3 V r t X*y^3+H{i}_4 V r t X*y^4+H{i}_5 V r t X*y^5+H{i}_6 V r t X*y^6)/chartD y := by\n'
 s+='  have hd := chartD_pos y\n'
 defs=['rawPrice','beta','B','b3','u',f'Q{i}_2',f'Q{i}_3',f'H{i}_4_eq',f'H{i}_5_eq',f'H{i}_6_eq']
 for j in range(4):
  for mode in ['same','adj']:
   for side in ['Left','Right']:defs.append(f'{mode}{j}_pure{side}Eval')
 s+='  norm_num ['+','.join(defs)+',Fin.sum_univ_four]\n  unfold chartD\n  field_simp\n  <;> ring\n'
s+='''def axisMass (A B C σ : ℝ) : Fin 4 → ℝ := ![z+σ*W A B C,x+σ*A,x+σ*B,x+σ*C]
lemma axis_mass {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)
    {A B C σ : ℝ} (ha : Axis O A B C σ) : O.X=axisMass A B C σ := by
  funext i;fin_cases i
  · exact ha.mw
  · exact ha.ma
  · exact ha.mb
  · exact ha.mc
'''
# Exact semantic coefficient matching to the existing front-end quadratic prices.
for i,target in enumerate(['ww A B C σ','phiA A B C σ','phiB A B C σ','phiA C B A σ']):
 s+=f'lemma Q{i}_2_axis (A B C σ : ℝ) : Q{i}_2 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) (axisMass A B C σ) = {target} := by\n'
 s+=f'  rw [Q{i}_2_eq]\n'
 # all cfg B,shear,Fd,Bd dependencies, preserving algebraic constants.
 keys=[f'B{i}',f'L{i}{i}',f'Fd{i}',f'Bd{i}']
 ns=deps(keys,{'n23','n24'})
 defs=['axisMass','ww' if i==0 else 'phiB' if i==2 else 'phiA','AngularData.B','shear','maU','maZ','maR','maT','maV','maD','W','n23','n24']+ns
 s+='  norm_num only ['+','.join(defs)+']\n  norm_num\n'
 if i==0:s+='  rw [threshold]\n'
 # maV CBA = maV ABC; maT ABC = maR CBA.
 s+='  simp only [a,J]\n  ring_nf\n  <;> ring\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1LocalPrice.lean').write_text(s)
