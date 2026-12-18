"""Emit a four-sheet error field satisfying Inner.small on the actual ordered law."""
from pathlib import Path
s='''import Kuramoto.Near.U1PairUpper
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 1000000
'''
fields=[]
for i in range(4):
 fields.append('!['+','.join(f'same{i}_leftEval V r t y 0' if j==i else f'adj{i}_leftEval V r t y 0' if j==(i+1)%4 else f'adj{(i-1)%4}_rightEval V r t 0 y' if j==(i-1)%4 else '0' for j in range(4))+']')
s+='def rawError (V r t : ℝ) (i : Fin 4) (y : ℝ) : Fin 4 → ℝ :=\n  !['+','.join(fields)+'] i\n'
s+='''theorem raw_error_bound {V r t y : ℝ} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (i : Fin 4) : ∑ j, (rawError V r t i y j)^2 ≤ 19 := by
  have hz : |(0:ℝ)| ≤ 61/500000 := by norm_num
'''
for i in range(4):
 for mode,fam,k0,coords,hs in [('same','left',3*i,'y 0','hy hz'),('adj','left',12+3*i,'y 0','hy hz'),('adj','right',13+3*i,'0 y','hz hy')]:
  proj='.'+'.'.join(['2']*k0+['1'])
  lim=1 if mode=='same' else 3
  key=f'{mode}{i}_{fam}'
  s+=f'  have a_{key} : |{key}Eval V r t {coords}| ≤ {lim} := ({key}Eval_abs V r t {coords} {hs}).trans (mixed_bounds hh){proj}.le\n'
  s+=f'  have s_{key} : ({key}Eval V r t {coords})^2 ≤ {lim}^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a_{key} 2\n'
s+='  fin_cases i <;> norm_num only [rawError,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk,zero_pow,zero_add,add_zero]\n'
for i in range(4):s+=f'  · nlinarith only [s_same{i}_left,s_adj{i}_left,s_adj{(i-1)%4}_right]\n'
s+='''
def errorField {W : Type} [Fintype W] {θ : W → ℝ} (O : OrderedSheets θ)
    (V r t : ℝ) (u : W) (j : Fin 4) :=
  maskI 60 (O.offset u) (rawError V r t (O.label u) (chart (O.offset u)) j*inner2 (O.offset u))

theorem error_field_bound {W : Type} [Fintype W] {θ : W → ℝ} (O : OrderedSheets θ)
    {V r t : ℝ} (hh : Assumptions V r t) (u : W) :
    (∑ j, (errorField O V r t u j)^2) ≤ 19*(power O u)^2 := by
  by_cases hu : |O.offset u| ≤ 60/500000
  · have hy := small_coord (O.offset_abs u) hu
    have h := mul_le_mul_of_nonneg_right (raw_error_bound hh hy (O.label u)) (sq_nonneg (inner2 (O.offset u)))
    simpa only [errorField,power,maskI,ite_eq_left hu,mul_pow,← sum_mul] using h
  · simp only [errorField,power,maskI,ite_eq_right hu,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,sum_const_zero,mul_zero,le_refl]
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1ErrorField.lean').write_text(s)
