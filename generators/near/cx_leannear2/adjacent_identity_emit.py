from pathlib import Path
import re
D=dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',Path('lean/Kuramoto/Near/U1AngularData.lean').read_text(),re.M))
def deps(keys,stops=('n109',)):
 seen=set()
 def rec(k):
  if k in seen or k in stops:return
  seen.add(k)
  for d in re.findall(r'\bn\d+\b',D[k]):rec(d)
 for k in keys:rec(k)
 return sorted(seen,reverse=True)
s='''import Kuramoto.Near.U1AdjacentData
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
'''
for i,rev,rr in [(1,False,'r'),(2,True,'t')]:
 def nm(e,a):return f'adj{i}_{a}_{e}' if rev else f'adj{i}_{e}_{a}'
 for tag,e,a,rhs in [('20',2,0,f'G*{rr}'),('11',1,1,'2*G'),('02',0,2,f'G/{rr}')]:
  k=nm(e,a);s+=f'lemma adjacent{i}_quadratic{tag} (V r t : ℝ) : {k} V r t = {rhs} := by\n'
  s+='  simp only ['+','.join(deps([k])+['G'])+']\n  ring\n'
 expr='+'.join(f'({nm(3-a,a)} V r t)*(-{rr})^{a}' for a in range(4) if nm(3-a,a) in D)
 s+=f'lemma adjacent{i}_cubic_cancel (V r t : ℝ) (hr : {rr} ≠ 0) : {expr} = 0 := by\n'
 keys=[nm(3-a,a) for a in range(4) if nm(3-a,a) in D]
 s+='  simp only ['+','.join(['data_kb']+deps(keys))+']\n  field_simp\n  <;> ring\n'
 defs=Path('lean/Kuramoto/Near/U1AdjacentData.lean').read_text()
 eqs=re.findall(r'^lemma (ac'+str(i)+r'_\d+_\d+_eq)',defs,re.M)
 yp,zp=('y','z') if i==1 else ('z','y')
 s+=f'''theorem adjacent{i}_shifted_identity (V r t y z : ℝ) (hr : {rr} ≠ 0) :
    adjPoly{i} V r t {yp} {zp} =
      (G/{rr}+adjacent{i}Tail V r t y (z+{rr}*y))*(z+{rr}*y)^2+
      adjacent{i}B V r t y (z+{rr}*y)*y^2*(z+{rr}*y)+
      adjacent{i}D V r t y (z+{rr}*y)*y^4 := by
  rw [adjacent{i}Tail_eq,adjacent{i}B_eq,adjacent{i}D_eq]
  simp only [{','.join(eqs)}]
  unfold adjPoly{i}
  rw [adjacent{i}_quadratic20,adjacent{i}_quadratic11,adjacent{i}_quadratic02]
  have he := adjacent{i}_cubic_cancel V r t hr
  have hquad : G*{rr} = (G/{rr})*{rr}^2 := by field_simp
  rw [hquad]
  have hcross : G=(G/{rr})*{rr} := by field_simp
  linear_combination he*y^3+(2*y*z)*hcross
'''
s+='''
lemma shifted_positive {aa bb dd x w : ℝ} (ha : 9/10 ≤ aa) (hb : |bb| ≤ 10)
    (hd : 140 ≤ dd) : 0 ≤ aa*w^2+bb*x^2*w+dd*x^4 := by
  have hb2 : bb^2 ≤ 100 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    norm_num only [sq_abs] at h
    exact h
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg w)
  have h2 := mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ x^4 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hb2 (show (0:ℝ) ≤ x^4 by positivity)
  nlinarith only [h1,h2,h3,sq_nonneg (w+bb*x^2),sq_nonneg w,
    show (0:ℝ) ≤ x^4 by positivity]

theorem adjacent1_nonnegative {V r t y z : ℝ} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) : 0 ≤ adjPoly1 V r t y z := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hh.2.1.1
  have hrr : |r| ≤ 7/5 := abs_le.mpr ⟨by linarith only [hr],hh.2.1.2.trans (by norm_num)⟩
  have hw : |z+r*y| ≤ (12/5)*(61/500000) := by
    have hmul := mul_le_mul hrr hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 7/5)
    have he := abs_add_le z (r*y)
    rw [abs_mul] at he
    linarith only [he,hz,hmul]
  obtain ⟨ha,hb,hd,_⟩ := adjacent_shifted_bounds hh hy hw
  rw [adjacent1_shifted_identity V r t y z hr.ne']
  exact shifted_positive ha hb hd

theorem adjacent2_nonnegative {V r t y z : ℝ} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) : 0 ≤ adjPoly2 V r t y z := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hh.2.2.1
  have htt : |t| ≤ 7/5 := abs_le.mpr ⟨by linarith only [ht],hh.2.2.2.trans (by norm_num)⟩
  have hw : |y+t*z| ≤ (12/5)*(61/500000) := by
    have hmul := mul_le_mul htt hz (abs_nonneg z) (by norm_num : (0:ℝ) ≤ 7/5)
    have he := abs_add_le y (t*z)
    rw [abs_mul] at he
    linarith only [he,hy,hmul]
  obtain ⟨_,_,_,ha,hb,hd⟩ := adjacent_shifted_bounds hh hz hw
  rw [adjacent2_shifted_identity V r t z y ht.ne']
  exact shifted_positive ha hb hd
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1AdjacentSingular.lean').write_text(s)
