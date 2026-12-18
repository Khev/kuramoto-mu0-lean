"""Untrusted emitter of ordinary rational Span proofs for U1's reduced inner box.
Uses cx_u1rat's frozen cfg/kernel formulas; no runtime acceptance is trusted.
"""
import sys,ast
sys.dont_write_bytecode=True
sys.path.insert(0,'../cx_u1rat/frozen')
import central as uc
from fractions import Fraction as F
from pathlib import Path
from math import floor
D=10**20
nodes=[];cache={}
def rs(q):
 q=F(q)
 return str(q) if q>=0 and q.denominator==1 else f'({q})'
def rnd(q):return F(floor(q*D),D)
class N:
 def __new__(cls,x=0,*args,**kwargs):
  if isinstance(x,N) and not args:return x
  return super().__new__(cls)
 def __init__(self,x=0,l=None,u=None,p=None):
  if isinstance(x,N):return
  if l is None:
   z=F(x);self.l=self.u=z;self.term=f'({rs(z)}:ℝ)';self.proof=f'(Span.pure ({rs(z)}:ℝ))';self.key=('const',z)
  else:
   self.term=x;self.l=F(l);self.u=F(u);self.proof=p;self.key=('var',x)
 def op(self,op,y):
  y=N(y)
  if op=='+' and y.l==y.u==0:return self
  if op=='+' and self.l==self.u==0:return y
  if op=='-' and y.l==y.u==0:return self
  if op=='-' and self.key==y.key:return N(0)
  if op=='*' and (self.l==self.u==0 or y.l==y.u==0):return N(0)
  if op=='*' and y.l==y.u==1:return self
  if op=='*' and self.l==self.u==1:return y
  if op=='/' and y.l==y.u==1:return self
  if self.l==self.u and y.l==y.u:
   return N({'+':lambda:self.l+y.l,'-':lambda:self.l-y.l,'*':lambda:self.l*y.l,'/':lambda:self.l/y.l}[op]())
  key=(op,self.key,y.key)
  if key in cache:return cache[key]
  if op=='/':assert y.l>0,(self.term,y.term,y.l,y.u)
  vals=[{'+':lambda:a+b,'-':lambda:a-b,'*':lambda:a*b,'/':lambda:a/b}[op]() for a in (self.l,self.u) for b in (y.l,y.u)]
  i=len(nodes);name=f'n{i}';out=N(f'{name} V r t',rnd(min(vals)),-rnd(-max(vals)),f's{i}')
  out.key=key;cache[key]=out
  nodes.append((name,self,y,op,out))
  return out
 def __add__(self,y):return self.op('+',y)
 def __radd__(self,y):return N(y).op('+',self)
 def __sub__(self,y):return self.op('-',y)
 def __rsub__(self,y):return N(y).op('-',self)
 def __mul__(self,y):return self.op('*',y)
 def __rmul__(self,y):return N(y).op('*',self)
 def __truediv__(self,y):return self.op('/',y)
 def __rtruediv__(self,y):return N(y).op('/',self)
 def __neg__(self):return N(0)-self
 def __pow__(self,n):
  assert n>=0
  if n==0:return N(1)
  if n%2:return self*(self**(n-1))
  v=self**(n//2);return v*v
 def sup(self):return max(abs(self.l),abs(self.u))

base=[]
def var(k,l,u,proof):
 n=N(k,l,u,proof);base.append(n);return n
q=var('qStar',F('0.650569166944798'),F('0.650569166944800'),'dq')
w=var('w',F('1.39827813402044'),F('1.39827813402048'),'dw')
vs=var('V',F('-0.00005'),F('0.00005'),'dV')
r=var('r',F('1.39747813402044'),F('1.39907813402048'),'dr')
t=var('t',r.l,r.u,'dt')
E={}
def expr(k,s):
 def go(n):
  if isinstance(n,ast.Name):return E[n.id]
  if isinstance(n,ast.Constant):return N(n.value)
  if isinstance(n,ast.UnaryOp):return -go(n.operand)
  op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/'}.get(type(n.op))
  if op:return go(n.left).op(op,go(n.right))
  assert isinstance(n.op,ast.Pow);return go(n.left)**n.right.value
 nn=go(ast.parse(s,mode='eval').body)
 # Capture the proof's root expression; retain the already-defined Ultra constant in clients.
 base.append((k,nn))
 n=N(k,nn.l,nn.u,'d'+k);E[k]=n;setattr(uc,k,n)
E.update(qStar=q,w=w)
for k,s in [('ell','1+qStar-(1-qStar)*w/2'),('la','(1-qStar)*w/2'),('lb','(1-qStar)/w-(1+qStar)'),
 ('b','(1+(1-qStar)*ell/w)/(1+qStar)**2'),('a','1-b'),('h','a*ell'),('c','b*la'),('d','b*lb'),('G','h-c-d'),
 ('x','2/(7+qStar)'),('z','1-3*x')]:expr(k,s)
uc.w=w;uc.R=N;uc.f=N
uc.p=N(F('.775'));uc.H=N(5);uc.J=N(F('.7'));uc.K=N(-620);uc.UB=N(-330);uc.U0=N(140)
# cfg recomputes kb: keep its existing octic-cancellation definition rather than replacing it numerically.
uc.L=[(N(0),uc.p),(E['h'],E['c']),(N(0),E['d']),(-E['h'],E['c'])]
uc.X=[E['z'],E['x'],E['x'],E['x']]
C=uc.cfg(vs,r,t)
sm,ad=uc.kernels(C)
B,kap,LL,k3,b3,u,Fd,Bd=C
# Quotient expressions can have a signed denominator x-z, already positive above.
print('CERTIFIED generated expression nodes',len(nodes),flush=True)

wanted={}
for name,arr in [('B',B),('kap',kap),('k3',k3),('b3',b3),('u',u),('Fd',Fd),('Bd',Bd)]:
 for i,v in enumerate(arr):wanted[f'{name}{i}']=N(v)
for i in range(4):
 for j in range(4):wanted[f'L{i}{j}']=N(LL[i][j])
for mode,ks in [('same',sm),('adj',ad)]:
 for i,k in enumerate(ks):
  for e in range(8):
   for j in range(8):
    v=N(k[e][j])
    if v.l==v.u==0:continue
    wanted[f'{mode}{i}_{e}_{j}']=v
P=F('.000122')
assert all(B[i].l-b3[i].sup()*P-u[i].sup()*P**2>2 and B[i].u+b3[i].sup()*P+u[i].sup()*P**2<7 for i in range(4))
assert all(2*kap[i].sup()*P+3*k3[i].sup()*P**2<1 and LL[i][i].u<F('1.44') and kap[i].sup()+k3[i].sup()*P<1 for i in range(4))
for i in (0,3):
 bnd=sum(N(ad[i][e][j]).sup()*P**(e+j-2) for e in range(8) for j in range(8) if e+j>=3)
 assert 5>bnd and (5-bnd)*(F('.7')-bnd)>(F('.775')+E['h'].u+E['c'].u)**2
for i,k in enumerate(sm+ad):
 assert max(sum(N(k[e][1]).sup()*P**(e-2) for e in range(2,8)),sum(N(k[1][e]).sup()*P**(e-2) for e in range(2,8)))<(1 if i<4 else 3)
 assert sum(N(k[e][j]).sup()*P**(e+j-4) for e in range(2,8) for j in range(2,8))<4
# Emission uses one theorem per expression node, so Lean shares the checked dependency graph.
header='''import Kuramoto.Near.Range
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 0
'''
s=header
for name,a,b,op,n in nodes:
 s+=f'def {name} (V r t : ℝ) := ({a.term}) {op} ({b.term})\n'
# Definitions for the original parameter constants are already supplied by Ultra; named DAG values below are exact real expressions.
s+='\ndef Assumptions (V r t : ℝ) := Span (-1/20000) (1/20000) V ∧ Span (34936953350511/25000000000000) (8744238337628/6250000000000) r ∧ Span (34936953350511/25000000000000) (8744238337628/6250000000000) t\n'
# Replace manually supplied decimal r/t bounds above by their exact generated counterparts.
aR=next(n for n in base if isinstance(n,N) and n.term=='r')
s=s[:s.index('\ndef Assumptions')]+f'\ndef Assumptions (V r t : ℝ) := Span (-1/20000) (1/20000) V ∧ Span {rs(aR.l)} {rs(aR.u)} r ∧ Span {rs(aR.l)} {rs(aR.u)} t\n'
# A single proof block contains all local interval deductions; export the required coefficient bounds as a finite conjunction.
for name,v in wanted.items():s+=f'def {name} (V r t : ℝ) := {v.term}\n'
s+='\ntheorem bounds {V r t : ℝ} (hh : Assumptions V r t) :\n    '+' ∧\n    '.join(f'Span {rs(v.l)} {rs(v.u)} ({name} V r t)' for name,v in wanted.items())+' := by\n'
s+='  obtain ⟨dV,dr,dt⟩ := hh\n  have dq : Span (650569166944798/10^15) (650569166944800/10^15) qStar := ⟨q_bounds.1.le,q_bounds.2.le⟩\n  have dw : Span (139827813402044/10^14) (139827813402048/10^14) w := ⟨w_bounds.1.le,w_bounds.2.le⟩\n'
# Base symbols must be established immediately after their defining node, before any later client node.
baseAt={}
for ent in base:
 if isinstance(ent,tuple):baseAt.setdefault(ent[1].proof,[]).append(ent)
for i,(name,a,b,op,n) in enumerate(nodes):
 ty={'+':'add','-':'sub','*':'mul','/':'div'}[op]
 s+=f'  have s{i} : Span {rs(n.l)} {rs(n.u)} ({name} V r t) := Span.{ty} {a.proof} {b.proof} (by norm_num)\n'
 for k,nn in baseAt.get(n.proof,[]):
  # record named constants with proof conversion, guarding non-definitional alternative lb and kb formulas.
  if k in ('lb','b','kb'):
   simp={'lb':'unfold lb; rw [← sub_eq_neg_add]','b':'unfold b; rw [pow_two]','kb':'unfold kb cube ra rb rc kap; ring_nf at *'}[k]
   if k=='kb':
    # Skip alias: cfg recomputes this expression and no later step uses the alias.
    continue
   s+=f'  have d{k} : Span {rs(nn.l)} {rs(nn.u)} {k} := by {simp}; exact {nn.proof}\n'
  else:s+=f'  have d{k} : Span {rs(nn.l)} {rs(nn.u)} {k} := {nn.proof}\n'
# Rewrite the names of constants' enclosure proofs in generated uses (the nodes had inherited the defining proof).
# Aliases are definitionally equal except lb and b; use those dedicated conversions.
s+='  exact ⟨'+','.join(v.proof if v.key[0]!='const' else v.proof for v in wanted.values())+'⟩\nend\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1AngularData.lean').write_text(s)
print('CERTIFIED exported coefficient bounds',len(wanted),'source bytes',len(s),flush=True)
