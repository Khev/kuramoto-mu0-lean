"""Emit actual pair upper envelopes from checked polynomial reconstructions."""
from pathlib import Path
s='''import Kuramoto.Near.U1PurePositive
import Kuramoto.Near.U1Gram
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000
lemma normalized_envelope {PL PR q L R F y z : ℝ}
    (hPL : 0 ≤ PL) (hPR : 0 ≤ PR) (hF : F ≤ 4) :
    (PL+PR+q*y*z+y^2*L*z+z^2*R*y+y^2*z^2*F)/(chartD y*chartD z) ≤
      PL/chartD y+PR/chartD z+q*(y/chartD y)*(z/chartD z)+
      (y^2*L/chartD y)*(z/chartD z)+(z^2*R/chartD z)*(y/chartD y)+
      4*(y^2/chartD y)*(z^2/chartD z) := by
  have hy := chartD_pos y
  have hz := chartD_pos z
  have hpl : PL ≤ PL*chartD z := by
    have h : 1 ≤ chartD z := by unfold chartD; nlinarith only [sq_nonneg z]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hPL
  have hpr : PR ≤ PR*chartD y := by
    have h : 1 ≤ chartD y := by unfold chartD; nlinarith only [sq_nonneg y]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hPR
  have hf := mul_le_mul_of_nonneg_left hF (mul_nonneg (sq_nonneg y) (sq_nonneg z))
  apply (div_le_iff₀ (mul_pos hy hz)).mpr
  field_simp
  nlinarith only [hpl,hpr,hf]
'''
# Index each of the existing 24 conjunctions by a small projection chain.
for mode,base in [('same',0),('adj',12)]:
 for i in range(4):
  nm=f'{mode}{i}'
  s+=f'lemma {nm}_fourth_le {{V r t y z : ℝ}} (hh : Assumptions V r t) (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) : {nm}_fourthEval V r t y z ≤ 4 := by\n'
  ix=base+3*i+2;proj='.'+'.'.join(['2']*ix+(['1'] if ix<23 else []))
  s+=f'  exact (le_abs_self _).trans (({nm}_fourthEval_abs V r t y z hy hz).trans (mixed_bounds hh){proj}.le)\n'
  s+=f'lemma {nm}_pureLeft_independent (V r t y z : ℝ) : {nm}_pureLeftEval V r t y z={nm}_pureLeftEval V r t y 0 := by unfold {nm}_pureLeftEval;ring\n'
  s+=f'lemma {nm}_pureRight_independent (V r t y z : ℝ) : {nm}_pureRightEval V r t y z={nm}_pureRightEval V r t 0 z := by unfold {nm}_pureRightEval;ring\n'
  s+=f'theorem {nm}_upper {{V r t u v : ℝ}} (hh : Assumptions V r t) (hU : 0<a+V) (hZ : 0<b-V)\n'
  s+='    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :\n'
  q=f'{mode}{i}_1_1 V r t'
  L=f'{nm}_leftEval V r t (chart u) (chart v)';R=f'{nm}_rightEval V r t (chart u) (chart v)'
  PL=f'{nm}_pureLeftEval V r t (chart u) (chart v)';PR=f'{nm}_pureRightEval V r t (chart u) (chart v)'
  kernel=f'{"sameKernel" if mode=="same" else "adjacentKernel"} V r t {i} u v'
  s+=f'    {kernel} ≤\n      ({PL})/chartD (chart u)+({PR})/chartD (chart v)+\n      ({q})*Real.sin u*Real.sin v+\n      ((chart u)^2*({L})/chartD (chart u))*Real.sin v+\n      ((chart v)^2*({R})/chartD (chart v))*Real.sin u+4*inner2 u*inner2 v := by\n'
  s+='  have hy := small_coord hu0 hu\n  have hz := small_coord hv0 hv\n'
  s+=f'  have he : {kernel}={mode}Poly{i} V r t (chart u) (chart v)/(chartD (chart u)*chartD (chart v)) := by\n'
  s+='    apply (eq_div_iff (mul_pos (chartD_pos _) (chartD_pos _)).ne\').mpr\n'
  s+=f'    simpa only [mul_assoc,{mode}Poly,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk] using '+('same_kernel_polynomial' if mode=='same' else 'adjacent_kernel_polynomial')+f' hU hZ {i} hu0 hv0\n'
  s+=f'  have hPL : 0 ≤ {PL} := by rw [{nm}_pureLeft_independent];exact {nm}_pureLeft_nonnegative hh hy\n'
  s+=f'  have hPR : 0 ≤ {PR} := by rw [{nm}_pureRight_independent];exact {nm}_pureRight_nonnegative hh hz\n'
  s+=f'  rw [he,{nm}_decomposition]\n'
  s+=f'  simpa only [chart_sin,inner2,mul_assoc] using normalized_envelope (q:={q}) (L:={L}) (R:={R}) hPL hPR ({nm}_fourth_le hh hy hz)\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1PairUpper.lean').write_text(s)
