from pathlib import Path
from fractions import Fraction as F
import re
D=10**18
S=Path('lean/Kuramoto/Near/U1BoundAccess.lean').read_text()
bounds={m[2]:(F(m[0].strip('()')),F(m[1].strip('()'))) for m in re.findall(r': Span (\([^ ]+\)|\S+) (\([^ ]+\)|\S+) \((\w+) V r t\)',S)}
P=F(61,500000)
def rs(q):return f'({q})' if q<0 or q.denominator!=1 else str(q)
s='''import Kuramoto.Near.U1MixedData
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

lemma regular_quadratic {a b c y z : ℝ} (ha : 499/100 ≤ a) (hb : |b| ≤ 321/100)
    (hc : 53/100 ≤ c) : 0 ≤ a*y^2+b*y*z+c*z^2 := by
  have hbb : b^2 ≤ (321/100:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h0 := mul_le_mul_of_nonneg_right ha (sq_nonneg y)
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right hbb (sq_nonneg z)
  nlinarith only [h0,h1,h2,sq_nonneg ((499/100)*y+b*z/2),sq_nonneg z]
'''
# Write as (5+perturbation)y² + q yz + (.7+perturbation)z².
for i,rev in [(0,False),(3,True)]:
 # i3 transpose: left (W) coefficient 5, right (C) coefficient .7.
 terms=[]
 for nm,br in bounds.items():
  m=re.fullmatch(f'adj{i}_(\\d)_(\\d)',nm)
  if not m:continue
  e,j=map(int,m.groups());e,j=(j,e) if rev else (e,j)
  if e+j>=3:terms.append((nm,e,j))
 groups=[[],[]]
 for nm,e,j in terms:
  side=0 if e>=2 else 1
  assert (e>=2 if side==0 else j>=2)
  groups[side].append((nm,e-(2 if side==0 else 0),j-(2 if side==1 else 0)))
 for side,ts in zip(['Y','Z'],groups):
  expr='+'.join(f'{nm} V r t*y^{e}*z^{j}' for nm,e,j in ts)
  s+=f'def ar{i}{side} (V r t y z : ℝ) := {expr}\n'
  cap=F(1,100) if side=='Y' else F(4,25)
  s+=f'lemma ar{i}{side}_abs {{V r t y z : ℝ}} (hh : Assumptions V r t) (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) : |ar{i}{side} V r t y z| ≤ {rs(cap)} := by\n'
  for k,(nm,e,j) in enumerate(ts):
   mag=max(abs(b) for b in bounds[nm]);s+=f'  have b{k} : |{nm} V r t| ≤ {rs(mag)} := abs_from_span (bound_{nm} hh) (by norm_num)\n'
   s+=f'  have m{k} : |{nm} V r t*y^{e}*z^{j}| ≤ {rs(mag*P**(e+j))} := (monomial_abs (c:={nm} V r t) hy hz {e} {j}).trans (by nlinarith only [b{k}])\n'
  total=sum(max(abs(b) for b in bounds[nm])*P**(e+j) for nm,e,j in ts)
  print('NUMERICAL regular tail',i,side,float(total));assert total<cap
  expr='(0:ℝ)';proof='(by norm_num : |(0:ℝ)| ≤ 0)'
  for k,(nm,e,j) in enumerate(ts):
   new=f'{expr}+{nm} V r t*y^{e}*z^{j}'
   proof=f'((abs_add_le _ _).trans (add_le_add {proof} m{k}))';expr=f'({new})'
  s+=f'  have he : ar{i}{side} V r t y z={expr} := by unfold ar{i}{side};ring\n  rw [he]\n  exact ({proof}).trans (by norm_num)\n'
 e20,j20=(0,2) if rev else (2,0);e02,j02=(2,0) if rev else (0,2)
 s+=f'''lemma adjacent{i}_regular_identity (V r t y z : ℝ) :
    adjPoly{i} V r t {'z y' if rev else 'y z'} =
      (adj{i}_{e20}_{j20} V r t+ar{i}Y V r t y z)*y^2+
      adj{i}_1_1 V r t*y*z+(adj{i}_{e02}_{j02} V r t+ar{i}Z V r t y z)*z^2 := by
  unfold adjPoly{i} ar{i}Y ar{i}Z
  ring
lemma adjacent{i}_nonnegative {{V r t y z : ℝ}} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) : 0 ≤ adjPoly{i} V r t y z := by
  rw [adjacent{i}_regular_identity V r t {'z y' if rev else 'y z'}]
  have hY := abs_le.mp (ar{i}Y_abs hh {'hz hy' if rev else 'hy hz'})
  have hZ := abs_le.mp (ar{i}Z_abs hh {'hz hy' if rev else 'hy hz'})
  have ha := bound_adj{i}_{e20}_{j20} hh
  have hc := bound_adj{i}_{e02}_{j02} hh
  have hb : |adj{i}_1_1 V r t| ≤ 321/100 := abs_from_span (bound_adj{i}_1_1 hh) (by norm_num)
  apply regular_quadratic (hb := hb)
  · linarith only [ha.1,hY.1]
  · linarith only [hc.1,hZ.1]
'''
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1AdjacentRegular.lean').write_text(s)
