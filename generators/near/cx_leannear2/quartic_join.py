exec(open('quartic.py').read().split("s='''import")[0])
# append independent semantic aliases and mass-box transfer
s='''import Kuramoto.Near.U1Quartic
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 1000000
'''
for name,l,h in [('x',xl,xh),('z',zl,zh)]:
 s+=f'lemma center_{name}_span : Span {rs(l)} {rs(h)} {name} := by\n'
 if name=='x':
  s+='  have hq : Span (650569166944798/10^15) (650569166944800/10^15) qStar := ⟨q_bounds.1.le,q_bounds.2.le⟩\n'
  s+='  have hd : Span (3825284583472399/500000000000000) (9563211458681/1250000000000) (7+qStar) := Span.add (Span.pure 7) hq (by norm_num)\n  exact Span.div (Span.pure 2) hd (by norm_num)\n'
 else:s+=f'  have hp : Span {rs(3*xl)} {rs(3*xh)} (3*x) := Span.mul (Span.pure 3) center_x_span (by norm_num)\n  exact Span.sub (Span.pure 1) hp (by norm_num)\n'
s+='''
lemma tight_massbox {V : Type} [Fintype V] {θ : V → ℝ} (O : OrderedSheets θ)
    (ht : Kuramoto.Near.Central.Tight O) : MassBox O.X := by
  have hx := center_x_span
  have hz := center_z_span
  have h0 := abs_le.mp (ht 0)
  have h1 := abs_le.mp (ht 1)
  have h2 := abs_le.mp (ht 2)
  have h3 := abs_le.mp (ht 3)
  simp [base] at h0 h1 h2 h3
  dsimp only [MassBox,Span]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals linarith [hz.1,hz.2,hx.1,hx.2,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
'''
for i,row in enumerate(HH):
 for e,v in zip([4,5,6],row):
  def direct(key):return f'{key} V r t' if key in bounds else '(0:ℝ)'
  beta={4:f'({direct(f"u{i}")}+{direct(f"B{i}")}/4)',5:f'({direct(f"b3{i}")}/4)',6:f'({direct(f"u{i}")}/4)'}[e]
  expr=f'X {i}*({direct(f"same{i}_{e}_0")})+X {(i+1)%4}*({direct(f"adj{i}_{e}_0")})+X {(i-1)%4}*({direct(f"adj{(i-1)%4}_0_{e}")})-mu0*{beta}'
  seen=set()
  def rec(v):
   mat=re.match(r'f(\d+) V r t X$',v.term)
   if not mat:return
   j=int(mat[1])
   if j in seen:return
   seen.add(j);rec(nodes[j][1]);rec(nodes[j][2])
  rec(v)
  defs=','.join([f'H{i}_{e}']+[f'f{j}' for j in sorted(seen,reverse=True)])
  s+=f'lemma H{i}_{e}_eq (V r t : ℝ) (X : Fin 4 → ℝ) : H{i}_{e} V r t X = {expr} := by\n  simp only [{defs}]\n  ring\n'
s+='''
lemma fourth_eval {a b c P y R : ℝ} (hP : 0 ≤ P) (hy : |y| ≤ P)
    (h : a+|b| *P+|c| *P^2 ≤ R) : a*y^4+b*y^5+c*y^6 ≤ R*y^4 := by
  have hy2 : |y^2| ≤ P^2 := by
    simpa only [sq_abs,abs_of_nonneg (sq_nonneg y)] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hb : b*y ≤ |b| *P := (le_abs_self _).trans (by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left hy (abs_nonneg b))
  have hc : c*y^2 ≤ |c| *P^2 := (le_abs_self _).trans (by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left hy2 (abs_nonneg c))
  have he : a+b*y+c*y^2 ≤ R := by linarith only [h,hb,hc]
  have hh := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ y^4)
  nlinarith only [hh]

def H4 (V r t : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) := ![H0_4 V r t X,H1_4 V r t X,H2_4 V r t X,H3_4 V r t X] i
def H5 (V r t : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) := ![H0_5 V r t X,H1_5 V r t X,H2_5 V r t X,H3_5 V r t X] i
def H6 (V r t : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) := ![H0_6 V r t X,H1_6 V r t X,H2_6 V r t X,H3_6 V r t X] i

theorem fourth_endpoint {V r t : ℝ} {X : Fin 4 → ℝ} (hh : Assumptions V r t) (hX : MassBox X)
    (i : Fin 4) {y : ℝ} (hy : |y| ≤ 61/500000) :
    H4 V r t X i*y^4+H5 V r t X i*y^5+H6 V r t X i*y^6 ≤
      (if i=0 then 1 else -26)*y^4 := by
  obtain ⟨h0,h1,h2,h3⟩ := quartic_bounds hh hX
  fin_cases i
  all_goals simp only [H4,H5,H6,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk,
    ite_true,ite_false,Fin.isValue,Fin.reduceEq]
  · exact fourth_eval (by norm_num) hy h0.le
  · exact fourth_eval (by norm_num) hy h1.le
  · exact fourth_eval (by norm_num) hy h2.le
  · exact fourth_eval (by norm_num) hy h3.le
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1QuarticJoin.lean').write_text(s)
