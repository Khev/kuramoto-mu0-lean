"""Emit checked positive one-end factors, including the zero chart coordinate."""
from fractions import Fraction as F
from pathlib import Path
import re
D=10**18
S=Path('lean/Kuramoto/Near/U1BoundAccess.lean').read_text()
bounds={m[2]:(F(m[0].strip('()')),F(m[1].strip('()'))) for m in re.findall(r': Span (\([^ ]+\)|\S+) (\([^ ]+\)|\S+) \((\w+) V r t\)',S)}
P=F(61,500000)
def rs(q):return f'({q})' if q<0 or q.denominator!=1 else str(q)
def dn(q):return F(q*D//1,D)
def up(q):return -dn(-q)
s='''import Kuramoto.Near.U1MixedData
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 1000000
'''
for mode in ['same','adj']:
 for i in range(4):
  for side in ['Left','Right']:
   rx=rf'{mode}{i}_(\d)_0' if side=='Left' else rf'{mode}{i}_0_(\d)'
   ts=[(k,int(re.fullmatch(rx,k)[1])) for k in bounds if re.fullmatch(rx,k)]
   assert all(e>=2 for k,e in ts)
   nm=f'{mode}{i}_pure{side}'
   expr='+'.join(f'{k} V r t*y^{e-2}' for k,e in ts)
   s+=f'def {nm}Factor (V r t y : ℝ) := {expr}\n'
   lo=hi=F(0)
   proof='(Span.pure (0:ℝ))'
   term='(0:ℝ)'
   s+=f'lemma {nm}Factor_pos {{V r t y : ℝ}} (hh : Assumptions V r t) (hy : |y| ≤ {rs(P)}) : 0 < {nm}Factor V r t y := by\n'
   for j,(k,e) in enumerate(ts):
    n=e-2;l,h=bounds[k]
    s+=f'  have c{j} := bound_{k} hh\n'
    if n==0:
     pl,ph=l,h;pp=f'c{j}';tt=f'{k} V r t'
    else:
     mag=max(abs(l),abs(h))*P**n;pl,ph=dn(-mag),up(mag)
     s+=f'  have y{j} : Span {rs(-P**n)} {rs(P**n)} (y^{n}) := by convert abs_le.mp (power_abs hy {n}) using 1 <;> norm_num [Span]\n'
     s+=f'  have p{j} : Span {rs(pl)} {rs(ph)} ({k} V r t*y^{n}) := Span.mul c{j} y{j} (by norm_num)\n'
     pp=f'p{j}';tt=f'{k} V r t*y^{n}'
    nl,nh=dn(lo+pl),up(hi+ph)
    s+=f'  have a{j} : Span {rs(nl)} {rs(nh)} ({term}+{tt}) := Span.add {proof} {pp} (by norm_num)\n'
    lo,hi=nl,nh;term=f'({term}+{tt})';proof=f'a{j}'
   assert lo>0,(nm,lo)
   print('NUMERICAL endpoint factor lower',nm,float(lo))
   s+=f'  have he : {nm}Factor V r t y={term} := by unfold {nm}Factor;ring\n  rw [he]\n  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<{rs(lo)}) {proof}.1\n'
   raw=f'{nm}Eval V r t y 0' if side=='Left' else f'{nm}Eval V r t 0 y'
   s+=f'lemma {nm}_nonnegative {{V r t y : ℝ}} (hh : Assumptions V r t) (hy : |y| ≤ {rs(P)}) : 0 ≤ {raw} := by\n'
   s+=f'  have he : {raw}=y^2*{nm}Factor V r t y := by unfold {nm}Eval {nm}Factor;ring\n  rw [he]\n  exact mul_nonneg (sq_nonneg y) ({nm}Factor_pos hh hy).le\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1PurePositive.lean').write_text(s)
