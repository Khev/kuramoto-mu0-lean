from pathlib import Path
from fractions import Fraction as F
import re
D=10**14
def down(x):return F(x*D//1,D)
def up(x):return -down(-x)
def rs(x):return '('+str(x)+')' if x<0 or x.denominator!=1 else str(x)
class N:
 nodes=[]
 def __init__(self,l,h=None,term=None,proof=None):
  self.l=F(l);self.h=F(h) if h is not None else self.l
  self.term=term if term is not None else '('+str(self.l)+':ℝ)'
  self.proof=proof if proof is not None else '(Span.pure '+self.term+')'
 def op(self,b,op):
  if not isinstance(b,N):b=N(b)
  if op=='div':assert b.l>0
  fun={'add':lambda a,b:a+b,'sub':lambda a,b:a-b,'mul':lambda a,b:a*b,'div':lambda a,b:a/b}[op]
  values=[fun(a,bb) for a in [self.l,self.h] for bb in [b.l,b.h]]
  k=len(N.nodes);o=N(down(min(values)),up(max(values)),f'cv{k} A B C σ',f'pcv{k}')
  N.nodes.append((o,self,b,op));return o
 def __add__(self,b):return self.op(b,'add')
 def __sub__(self,b):return self.op(b,'sub')
 def __mul__(self,b):return self.op(b,'mul')
 def __truediv__(self,b):return self.op(b,'div')
 def __radd__(self,b):return N(b)+self
 def __rsub__(self,b):return N(b)-self
 def __rmul__(self,b):return N(b)*self
 def __neg__(self):return N(0)-self
 def __pow__(self,n):
  if n==0:return N(1)
  v=self
  for _ in range(n-1):v=v*self
  return v
 def sup(self):return max(abs(self.l),abs(self.h))
# Use constants from the inherited rational proof, with the same algebraic root.
src=Path('lean/Kuramoto/Near/Slopes.lean').read_text()
lines=src[src.index('  have dq :'):src.index('  have s23 :')]
# The first 22 enclosed calculations are independent of the mass direction.
const={}
for k in ('s4','s5','s14','s15','s18','s20','s22','s13','s16','db'):
 m=re.search(r'  have '+k+r' : Span (\([^ ]+\)|\S+) (\([^ ]+\)|\S+) ',lines)
 const[k]=(F(m[1].strip('()')),F(m[2].strip('()')))
# Span targets use compact aliases; their definitions are transparent except lb.
ca=N(*const['s13'],'a','ca');cb=N(*const['db'],'b','cb');ch=N(*const['s14'],'h','ch');cc=N(*const['s15'],'c','cc');cd=N(*const['s16'],'d','cd');cg=N(*const['s18'],'G','cg');cx=N(*const['s20'],'x','cx');cz=N(*const['s22'],'z','cz')
cw=N(F('1.39827813402044'),F('1.39827813402048'),'w','cw')
A=N(-1,1,'A','dA');B=N(-1,1,'B','dB');C=N(-1,1,'C','dC');sig=N(0,F(1,100000),'σ','ds')
v=F(2243,3125)*(A+C)-F(1571,500)*B
ddr=40*(A-C);V=sig*v;r=cw-sig*ddr;t=cw+sig*ddr
U=ca+V;Z=cb-V
# kb enclosure is inherited from actual cfg proof; identity data_kb is exact.
ck=N(F('3.89099085569336004411'),F('3.89099085569434102091'),'kb','ck')
ra=F(1,4)+ch**2/U+cc**2/Z;rb=F(1,4)+cd**2/Z;rc=F(3,4)+2*cc*cd/Z
ka=(N(F(7,10))-cg*r)/2+2*cc
delta=r**3*ck-(1+r)*(ra+rb*r**2+rc*r)
da=v*(-ch**2/(U*ca)+cc**2/(Z*cb));db=v*cd**2/(Z*cb);dc=v*2*cc*cd/(Z*cb)
ddel=(-ddr)*((ck-rb)*(r**2+r*cw+cw**2)-(rb+rc)*(r+cw)-(ra+rc))-(1+cw)*(da+db*cw**2+dc*cw)
W=-A-B-C
res=A*ka+cx*cg*ddr/2+(W+A+B)*delta+(B-W)*ra+(cx-cz)*(ddel+da)
# Compact B coefficient per sigma: (1/r-1/t)=sigma*2D/(rt).
bres=cg*(cx+sig*B)*ddr/(r*t)+(A-C)*(ck-rb)
# W cubic per sigma, exact and small.
wres=(A-C)*(F(1,4)+N(F(31,40))**2/Z)
print('NUMERICAL cubic bounds',float(res.sup()),float(bres.sup()),float(wres.sup()),flush=True)
assert res.sup()<180 and bres.sup()<30 and wres.sup()<4
s='''import Kuramoto.Near.U1CubicIdentity
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
'''
s+='lemma cubic_G_span : Span (128230516018/10^11) (128230516032/10^11) G := by\n'+lines+'  exact widen s18 (by norm_num)\n'
for o,a,b,op in N.nodes:
 s+=f'def {o.term.split()[0]} (A B C σ : ℝ) := ({a.term}) '+{'add':'+','sub':'-','mul':'*','div':'/'}[op]+f' ({b.term})\n'
s+=f'def cubicBResidual (A B C σ : ℝ) := {bres.term}\n'
s+=f'def cubicWResidual (A B C σ : ℝ) := {wres.term}\n'
# Align named expressions by exact arithmetic, not generator trust.
cvdefs=','.join(o.term.split()[0] for o,_,_,_ in N.nodes)
for name,value,target,unfold in [('residual',res,'cubicResidual A B C σ','cubicResidual,cubicKA,cubicDelta,cubicRa,cubicRb,cubicRc,diffDelta,diffRa,diffRb,diffRc,maR,maV,maD,W,J'),('bResidual',bres,'G*(x+σ*B)*maD A B C σ/(maR A B C σ*maT A B C σ)+(A-C)*(kb-cubicRb (σ*maV A B C σ))','cubicBResidual,cubicRb,maR,maT,maD,maV'),('wResidual',wres,'(A-C)*(1/4+(31/40)^2/(b-σ*maV A B C σ))','cubicWResidual,maV')]:
 lhs=target if name=='residual' else f'cubic{"B" if name=="bResidual" else "W"}Residual A B C σ'
 rhs=value.term if name=='residual' else target
 s+=f'lemma {name}_dag (A B C σ : ℝ) : {lhs} = {rhs} := by\n  simp only [{unfold},{cvdefs}]\n  ring\n'
s+='''theorem cubic_residual_bounds {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    |cubicResidual A B C σ| ≤ 180 ∧ |cubicBResidual A B C σ| ≤ 30 ∧
      |cubicWResidual A B C σ| ≤ 4 := by
  have dA : Span (-1) 1 A := abs_le.mp hA
  have dB : Span (-1) 1 B := abs_le.mp hB
  have dC : Span (-1) 1 C := abs_le.mp hC
  have ds : Span 0 (1/100000) σ := ⟨hl,by linarith only [hu]⟩
'''+lines
for name,key in [('ca','s13'),('cb','db'),('ch','s14'),('cc','s15'),('cd','s16'),('cg','s18'),('cx','s20'),('cz','s22')]:
 node=locals()[name];s+=f'  have {name} : Span {rs(node.l)} {rs(node.h)} {node.term} := {key}\n'
s+='  have cw : Span (139827813402044/10^14) (139827813402048/10^14) w := ⟨w_bounds.1.le,w_bounds.2.le⟩\n'
s+='  have hh := assumptions hA hB hC hl hu\n  have ck := bound_k32 hh\n  simp only [k32,data_kb] at ck\n'
for o,a,b,op in N.nodes:
 s+=f'  have {o.proof} : Span {rs(o.l)} {rs(o.h)} ({o.term}) := Span.{op} {a.proof} {b.proof} (by norm_num)\n'
s+='  rw [residual_dag]\n  exact ⟨'+','.join(f'abs_from_span {n.proof} (by norm_num)' for n in [res,bres,wres])+'⟩\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1CubicBounds.lean').write_text(s)
