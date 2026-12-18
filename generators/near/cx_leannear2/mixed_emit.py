"""Emit exact homogeneous decompositions and coefficient-majorized mixed tails."""
from pathlib import Path
import re
S=Path('lean/Kuramoto/Near/U1AngularData.lean').read_text()
D=dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',S,re.M))
P='(61/500000:ℝ)'
s='''import Kuramoto.Near.U1KernelGeometry
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000
lemma power_abs {y P : ℝ} (hy : |y| ≤ P) (n : ℕ) : |y^n| ≤ P^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hy n
lemma monomial_abs {c y z P : ℝ} (hy : |y| ≤ P) (hz : |z| ≤ P) (e j : ℕ) :
    |c*y^e*z^j| ≤ |c|*P^(e+j) := by
  have hp : 0 ≤ P := (abs_nonneg y).trans hy
  rw [abs_mul,abs_mul,pow_add,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (power_abs hy e) (abs_nonneg _))
    (power_abs hz j) (abs_nonneg _) (by positivity)
'''
def plus(xs):return '('+'+'.join(xs+['0'])+')'
for mode in ['same','adj']:
 for i in range(4):
  cs=[(k,*map(int,k.split('_')[1:])) for k in D if re.fullmatch(rf'{mode}{i}_\d_\d',k)]
  families={
   'left':[(k,e-2,0) for k,e,j in cs if e>=2 and j==1],
   'right':[(k,0,j-2) for k,e,j in cs if e==1 and j>=2],
   'fourth':[(k,e-2,j-2) for k,e,j in cs if e>=2 and j>=2],
   'pureLeft':[(k,e,0) for k,e,j in cs if j==0],
   'pureRight':[(k,0,j) for k,e,j in cs if e==0]}
  for fam,ts in families.items():
   nm=f'{mode}{i}_{fam}Eval'
   expr=plus([f'{k} V r t*y^{e}*z^{j}' for k,e,j in ts])
   s+=f'def {nm} (V r t y z : ℝ) := {expr}\n'
   if fam not in ('left','right','fourth'):continue
   s+=f'lemma {nm}_abs (V r t y z : ℝ) (hy : |y| ≤ {P}) (hz : |z| ≤ {P}) : |{nm} V r t y z| ≤ {mode}{i}_{fam} V r t := by\n'
   # Existing bound expressions were emitted right-associated; recreate that shape for induction.
   nested='0'
   proof='(by norm_num : |(0:ℝ)| ≤ 0)'
   for k,e,j in reversed(ts):
    nested=f'({k} V r t*y^{e}*z^{j}+{nested})'
    proof=f'((abs_add_le _ _).trans (add_le_add (monomial_abs (c:={k} V r t) hy hz {e} {j}) {proof}))'
   s+=f'  have he : {nm} V r t y z = {nested} := by unfold {nm};ring\n'
   s+=f'  rw [he]\n  exact {proof}\n'
  coeff=next((k for k,e,j in cs if e==j==1),None)
  c=f'{coeff} V r t' if coeff else '(0:ℝ)'
  nm=f'{mode}{i}'
  s+=f'lemma {nm}_decomposition (V r t y z : ℝ) : {mode}Poly{i} V r t y z =\n  {nm}_pureLeftEval V r t y z+{nm}_pureRightEval V r t y z+{c}*y*z+\n  y^2*{nm}_leftEval V r t y z*z+z^2*{nm}_rightEval V r t y z*y+\n  y^2*z^2*{nm}_fourthEval V r t y z := by\n  unfold {mode}Poly{i} '+ ' '.join(f'{nm}_{fam}Eval' for fam in families)+'\n  ring\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1MixedData.lean').write_text(s.replace('|*','| *'))
