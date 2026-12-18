"""Untrusted proposal generator: full identities and rational interval bounds checked in Lean."""
exec(open('quartic.py').read().split('HH=[]')[0])
from math import comb
# redefine arithmetic to carry only V,r,t, so no accidental X binding.
oldop=N.op
def op(self,b,k):
 o=oldop(self,b,k);o.term=o.term.replace(' X','').replace('f','av')+' y z';o.proof=o.proof.replace('pf','pav');return o
N.op=op
P=F(61,500000);wp=F(12,5)*P
r=N(F('1.39747813402044'),F('1.39907813402048'),'r','dr')
t=N(r.l,r.h,'t','dt')
fields=[];cmaps=[]
for i,rev,shift in [(1,False,r),(2,True,t)]:
 cm={}
 for n in range(3,9):
  for b in range(n+1):
   if (n,b)==(3,0):continue
   parts=[]
   v=N(0)
   for a in range(b,n+1):
    e=n-a;nm=f'adj{i}_{a}_{e}' if rev else f'adj{i}_{e}_{a}'
    if nm not in bounds:continue
    fac=comb(a,b)*(-1)**(a-b)
    f=N(1)
    for _ in range(a-b):f=f*shift
    v=v+coeff(nm)*fac*f
    parts.append((nm,a,fac))
   if parts:cm[n,b]=(v,parts)
 cmaps.append(cm)
# add actual evaluation variables to the intervals; uses Vrt plus y,z for all nodes.
# all nodes already carry y,z
# all previously referenced nodes are objects, their term now includes y,z.
y=N(-P,P,'y','dy');z=N(-wp,wp,'z','dz')
def pw(n,k):
 if not k:return N(1)
 v=n
 for _ in range(k-1):v=v*n
 return v
for i,cm,shift in zip([1,2],cmaps,[r,t]):
 aa=N(F('1.28230516018'),F('1.28230516032'),'G','dG')
 # reciprocal lower only: actual leading coefficient handled separately.
 tail=N(0);bb=N(0);dd=N(0)
 for (n,b),(v,_) in cm.items():
  if b>=2:tail=tail+v*pw(y,n-b)*pw(z,b-2)
  elif b==1:bb=bb+v*pw(y,n-3)
  else:dd=dd+v*pw(y,n-4)
 # quadratic leading G/shift has independently proved positive denominator.
 alo=aa.l/shift.h+tail.l
 print('NUMERICAL shifted',i,'A lower',float(alo),'B abs',float(bb.sup()),'D lower',float(dd.l),flush=True)
 assert alo>F(9,10) and bb.sup()<10 and dd.l>140
 fields.append((i,tail,bb,dd))
s='''import Kuramoto.Near.U1CubicBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
'''
for o,a,b,k in nodes:s+=f'def {o.term.split()[0]} (V r t y z : ℝ) := ({a.term}) '+{'add':'+','sub':'-','mul':'*'}[k]+f' ({b.term})\n'
for i,cm in zip([1,2],cmaps):
 for (n,b),(v,parts) in cm.items():s+=f'def ac{i}_{n}_{b} (V r t : ℝ) := {v.term.replace(" y z", " 0 0")}\n'
 for ii,tail,bb,dd in fields:
  if i!=ii:continue
  for name,v in [('Tail',tail),('B',bb),('D',dd)]:s+=f'def adjacent{i}{name} (V r t y z : ℝ) := {v.term}\n'
# Only arithmetic nodes reachable at each output need reduction for ring identities.
def reachable(n):
 seen=set()
 def rec(v):
  k=v.term.split()[0]
  if not k.startswith('av') or k in seen:return
  seen.add(k);row=nodes[int(k[2:])]
  rec(row[1]);rec(row[2])
 rec(n);return sorted(seen)
for i,cm in zip([1,2],cmaps):
 for (n,b),(v,parts) in cm.items():
  shift='r' if i==1 else 't'
  expr='+'.join(f'({nm} V r t)*({fac})*{shift}^{a-b}' for nm,a,fac in parts)
  s+=f'lemma ac{i}_{n}_{b}_eq (V r t : ℝ) : ac{i}_{n}_{b} V r t = {expr} := by\n  simp only [ac{i}_{n}_{b},'+','.join(reachable(v))+']\n  ring\n'
 for ii,tail,bb,dd in fields:
  if ii!=i:continue
  for name,v,pred in [('Tail',tail,lambda n,b:b>=2),('B',bb,lambda n,b:b==1),('D',dd,lambda n,b:b==0)]:
   expr='+'.join(f'ac{i}_{n}_{b} V r t*y^{n-b if name=="Tail" else n-3 if name=="B" else n-4}*z^{b-2 if name=="Tail" else 0}' for n,b in cm if pred(n,b))
   # do not recursively unfold coefficient sub-DAGs if avoidable; ring after full arithmetic expansions okay.
   s+=f'lemma adjacent{i}{name}_eq (V r t y z : ℝ) : adjacent{i}{name} V r t y z = {expr} := by\n  simp only [adjacent{i}{name},'+','.join(f'ac{i}_{n}_{b}' for n,b in cm if pred(n,b))+','+','.join(reachable(v))+']\n  ring\n'
s+='''theorem adjacent_shifted_bounds {V r t y z : ℝ} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ (12/5)*(61/500000)) :
'''
s+=' ∧\n'.join(f'  9/10 ≤ G/{"r" if i==1 else "t"}+adjacent{i}Tail V r t y z ∧ |adjacent{i}B V r t y z| ≤ 10 ∧ 140 ≤ adjacent{i}D V r t y z' for i in [1,2])+' := by\n'
s+='  have dV := hh.1\n  have dr := hh.2.1\n  have dt := hh.2.2\n  have dy : Span (-61/500000) (61/500000) y := by simpa only [neg_div] using abs_le.mp hy\n  have dz : Span (-((12/5)*(61/500000))) ((12/5)*(61/500000)) z := abs_le.mp hz\n'
# Get exact G by copying constant-proofs lemma from forthcoming cubic source? use constants proof standalone helper from cubic_bounds.
s+='  have dG : Span (128230516018/10^11) (128230516032/10^11) G := cubic_G_span\n'
used=sorted({n.term.split()[0] for _,a,b,_ in nodes for n in [a,b] if n.proof.startswith('h_')})
for k in used:s+=f'  have h_{k} := bound_{k} hh\n'
for o,a,b,k in nodes:s+=f'  have {o.proof} : Span {rs(o.l)} {rs(o.h)} ({o.term}) := Span.{k} {a.proof} {b.proof} (by norm_num)\n'
s+='  refine ⟨?_,?_,?_,?_,?_,?_⟩\n'
for i,tail,bb,dd in fields:
 shift='r' if i==1 else 't';proof='dr' if i==1 else 'dt'
 s+=f'  · have hr : 0 < {shift} := lt_of_lt_of_le (by norm_num) {proof}.1\n    have hgr : (128230516018/10^11:ℝ)/({rs(r.h)}) ≤ G/{shift} := by\n      apply div_le_div₀ (by norm_num) dG.1 hr\n      exact {proof}.2\n    linarith only [hgr,{tail.proof}.1]\n'
 s+=f'  · exact abs_from_span {bb.proof} (by norm_num)\n'
 s+=f'  · exact (by norm_num : (140:ℝ) ≤ {rs(dd.l)}).trans {dd.proof}.1\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1AdjacentData.lean').write_text(s)
