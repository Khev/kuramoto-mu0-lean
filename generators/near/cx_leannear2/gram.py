# Use the same independently checked interval enclosures as the quartic exporter.
exec(open('quartic.py').read().split('HH=[]')[0])
nodes=[]
class GNode(N):pass
# monkey patch exact division with an explicit positive denominator

def div(a,b):
 assert b.l>0
 vals=[u/v for u in [a.l,a.h] for v in [b.l,b.h]]
 out=N(down(min(vals)),up(max(vals)),f'f{len(nodes)} V r t',f'pf{len(nodes)}')
 nodes.append((out,a,b,'div'));return out
# avoid X arguments emitted by inherited operator
oldop=N.op
def op(self,v,k):
 out=oldop(self,v,k);out.term=out.term.replace(' X','');return out
N.op=op
Q={}
for i in range(4):Q[i,i]=N(2,term='(2:ℝ)')-N(F(8,5))-coeff(f'same{i}_1_1')/2 # 2-1.6 -same/2? should -.6-same/2 ; fix below
for i in range(4):Q[i,i]=N(-F(3,5))-coeff(f'same{i}_1_1')/2
for i in range(4):Q[min(i,(i+1)%4),max(i,(i+1)%4)]=N(1)-coeff(f'adj{i}_1_1')/2
Q[0,2]=Q[1,3]=N(1)
S1={(i,j):Q[i,j]-div(Q[0,i]*Q[0,j],Q[0,0]) for i in range(1,4) for j in range(i,4)}
S2={(i,j):S1[i,j]-div(S1[1,i]*S1[1,j],S1[1,1]) for i in range(2,4) for j in range(i,4)}
S3=S2[3,3]-div(S2[2,3]*S2[2,3],S2[2,2])
for a in [Q[0,0],S1[1,1],S2[2,2],S3]:print('NUMERICAL pivot',float(a.l),float(a.h));assert a.l>0
s='''import Kuramoto.Near.U1AngularBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 0
'''
for out,a,b,k in nodes:s+=f'def g{out.term[1:].split()[0]} (V r t : ℝ) := '+a.term.replace('f','g')+{'add':'+','sub':'-','mul':'*','div':'/'}[k]+b.term.replace('f','g')+'\n'
# Replacing f character globally only term fN; raw coeff names no f, proof pure no f.
fields={**{f'q{i}{j}':v for (i,j),v in Q.items()},**{f's{i}{j}':v for (i,j),v in S1.items()},**{f't{i}{j}':v for (i,j),v in S2.items()},'lastPivot':S3}
for name,v in fields.items():s+=f'def {name} (V r t : ℝ) := {v.term.replace("f","g")}\n'
s+='theorem gram_pivots {V r t : ℝ} (hh : Assumptions V r t) :\n  0 < q00 V r t ∧ 0 < s11 V r t ∧ 0 < t22 V r t ∧ 0 < lastPivot V r t := by\n'
used=sorted({n.term.split()[0] for _,a,b,_ in nodes for n in [a,b] if n.proof.startswith('h_')})
for k in used:s+=f'  have h_{k} := bound_{k} hh\n'
for out,a,b,k in nodes:s+=f'  have {out.proof} : Span {rs(out.l)} {rs(out.h)} ({out.term.replace("f","g")}) := Span.{k} {a.proof} {b.proof} (by norm_num)\n'
s+='  exact ⟨'+','.join(f'(lt_of_lt_of_le (by norm_num : (0:ℝ) < {rs(v.l)}) {v.proof}.1)' for v in [Q[0,0],S1[1,1],S2[2,2],S3])+'⟩\n'
# Semantic aliases after reduction of arithmetic DAG, without expanding underlying coefficient data.
for name,v in fields.items():
 if name.startswith('q'):
  i,j=map(int,name[1:]);expr=f'(-3/5)-same{i}_1_1 V r t/2' if i==j else (f'1-adj{(i if j==i+1 else 3)}_1_1 V r t/2' if (j-i)==1 or (i,j)==(0,3) else '1')
 elif name.startswith('s'):
  i,j=map(int,name[1:]);expr=f'q{i}{j} V r t-q0{i} V r t*q0{j} V r t/q00 V r t'
 elif name.startswith('t'):
  i,j=map(int,name[1:]);expr=f's{i}{j} V r t-s1{i} V r t*s1{j} V r t/s11 V r t'
 else:expr='t33 V r t-t23 V r t*t23 V r t/t22 V r t'
 s+=f'lemma {name}_eq (V r t : ℝ) : {name} V r t = {expr} := by\n'
 if name.startswith('q') and name not in ('q02','q13'):
  j=int(v.term.split()[0][1:]); deps=[j]
  if j>=1 and nodes[j-1][3]=='mul':deps.append(j-1)
  s+=f'  simp only [{name},'+','.join('g'+str(k) for k in deps)+'];ring\n'
 else:s+='  rfl\n' # q has divide vs multiply 1/2 not defeq => simp + ring see below
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1GramData.lean').write_text(s)
