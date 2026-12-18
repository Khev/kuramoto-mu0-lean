from fractions import Fraction as F
from pathlib import Path
import re
S=Path('lean/Kuramoto/Near/U1BoundAccess.lean').read_text()
bounds={m[2]:(F(m[0].strip('()')),F(m[1].strip('()'))) for m in re.findall(r': Span (\([^ ]+\)|\S+) (\([^ ]+\)|\S+) \((\w+) V r t\)',S)}
D=10**18
ql=F('0.650569166944798');qh=F('0.650569166944800');xl=2/(7+qh);xh=2/(7+ql)
def down(q):return F(q*D//1,D)
def up(q):return -down(-q)
xl,xh=down(xl),up(xh)
zl,zh=down(1-3*xh),up(1-3*xl)
xb=[(zl-F(3,10**5),zh+F(3,10**5))]+[(xl-F(1,10**5),xh+F(1,10**5))]*3

def rs(q):return f'({q})' if q<0 or q.denominator!=1 else str(q)
nodes=[]
class N:
 def __init__(self,l,h=None,term=None,proof=None):
  if h is None:l=F(l);h=l
  self.l=F(l);self.h=F(h);self.term=term or f'({rs(self.l)}:ℝ)';self.proof=proof or f'(Span.pure {self.term})'
 def op(self,other,op):
  if not isinstance(other,N):other=N(other)
  vals=[{'add':lambda:a+b,'sub':lambda:a-b,'mul':lambda:a*b}[op]() for a in [self.l,self.h] for b in [other.l,other.h]]
  out=N(down(min(vals)),up(max(vals)),f'f{len(nodes)} V r t X',f'pf{len(nodes)}')
  nodes.append((out,self,other,op));return out
 def __add__(self,v):return self.op(v,'add')
 def __sub__(self,v):return self.op(v,'sub')
 def __mul__(self,v):return self.op(v,'mul')
 def __truediv__(self,v):return self*F(1,v)
 def sup(self):return max(abs(self.l),abs(self.h))
def coeff(name):
 if name in bounds:return N(*bounds[name],f'{name} V r t',f'h_{name}')
 return N(0)
X=[N(l,h,f'X {j}',f'hX{j}') for j,(l,h) in enumerate(xb)]
mu=N(F('.69290770636958'),F('.69290770636959'),'mu0','hmu')
HH=[]
for i in range(4):
 vals=[]
 for e in [4,5,6]:
  B={'4':coeff(f'u{i}')+coeff(f'B{i}')/4,'5':coeff(f'b3{i}')/4,'6':coeff(f'u{i}')/4}[str(e)]
  v=X[i]*coeff(f'same{i}_{e}_0')+X[(i+1)%4]*coeff(f'adj{i}_{e}_0')+X[(i-1)%4]*coeff(f'adj{(i-1)%4}_0_{e}')-mu*B
  vals.append(v)
 HH.append(vals)
P=F(61,500000)
for i,row in enumerate(HH):
 ub=row[0].h+row[1].sup()*P+row[2].sup()*P**2
 print('NUMERICAL quartic upper',i,float(ub));assert ub<(1 if i==0 else -26)
s='''import Kuramoto.Near.U1AngularBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 0
'''
s+=f'def MassBox (X : Fin 4 → ℝ) := '+ ' ∧ '.join(f'Span {rs(l)} {rs(h)} (X {i})' for i,(l,h) in enumerate(xb))+'\n'
s+='''lemma mu_span : Span (69290770636958/10^14) (69290770636959/10^14) mu0 := by
  have hp := qStar_spec.1.1
  obtain ⟨hq,hq'⟩ := q_bounds
  unfold Span mu0
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hq]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hq']
'''
for out,a,b,op in nodes:s+=f'def {out.term.split()[0]} (V r t : ℝ) (X : Fin 4 → ℝ) := {a.term} '+{'add':'+','sub':'-','mul':'*'}[op]+f' {b.term}\n'
for i,row in enumerate(HH):
 for j,v in zip([4,5,6],row):s+=f'def H{i}_{j} (V r t : ℝ) (X : Fin 4 → ℝ) := {v.term}\n'
used=sorted({n.term.split()[0] for _,a,b,_ in nodes for n in [a,b] if n.proof.startswith('h_')})
s+='theorem quartic_bounds {V r t : ℝ} {X : Fin 4 → ℝ} (hh : Assumptions V r t) (hX : MassBox X) :\n'
s+=' ∧\n'.join(f' H{i}_4 V r t X+|H{i}_5 V r t X|*(61/500000)+|H{i}_6 V r t X|*(61/500000)^2 < {1 if i==0 else -26}' for i in range(4))+' := by\n'
s+='  obtain ⟨hX0,hX1,hX2,hX3⟩ := hX\n  have hmu := mu_span\n'
for name in used:s+=f'  have h_{name} := bound_{name} hh\n'
for out,a,b,op in nodes:s+=f'  have {out.proof} : Span {rs(out.l)} {rs(out.h)} ({out.term}) := Span.{op} {a.proof} {b.proof} (by norm_num)\n'
s+='  refine ⟨?_,?_,?_,?_⟩\n'
for i,row in enumerate(HH):
 a,b,c=row
 s+=f'''  · have hb : |H{i}_5 V r t X| ≤ {rs(b.sup())} := abs_from_span {b.proof} (by norm_num)
    have hc : |H{i}_6 V r t X| ≤ {rs(c.sup())} := abs_from_span {c.proof} (by norm_num)
    have h : H{i}_4 V r t X+|H{i}_5 V r t X|*(61/500000)+|H{i}_6 V r t X|*(61/500000)^2 ≤
        {rs(a.h)}+{rs(b.sup())}*(61/500000)+{rs(c.sup())}*(61/500000)^2 :=
      add_le_add (add_le_add {a.proof}.2 (mul_le_mul_of_nonneg_right hb (by norm_num)))
        (mul_le_mul_of_nonneg_right hc (by norm_num))
    exact h.trans_lt (by norm_num)
'''
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1Quartic.lean').write_text(s.replace('|*','| *'))
