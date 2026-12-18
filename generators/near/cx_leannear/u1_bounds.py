from u1_angular import *
head='''import Kuramoto.Near.U1BoundAccess
import Kuramoto.Near.MassCore
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedVariables false
'''
s=head+"""
lemma widen {l u x L H : ℝ} (h : Span l u x) (hm : L ≤ l ∧ u ≤ H) : Span L H x :=
  ⟨hm.1.trans h.1,h.2.trans hm.2⟩
lemma abs_from_span {l u x R : ℝ} (h : Span l u x) (hm : -R ≤ l ∧ u ≤ R) : |x| ≤ R :=
  abs_le.mpr ⟨hm.1.trans h.1,h.2.trans hm.2⟩
"""
for name in ['B','kap','k3','b3','u']:
 s+=f'def {name} (V r t : ℝ) (i : Fin 4) := !['+','.join(f'{name}{i} V r t' for i in range(4))+'] i\n'
s+='def shear (V r t : ℝ) (i : Fin 4) := !['+','.join(f'L{i}{i} V r t' for i in range(4))+'] i\n'
s+='def beta (V r t : ℝ) (i : Fin 4) (y : ℝ) := y^2*(B V r t i+b3 V r t i*y+u V r t i*y^2)\n'
s+='def torqueSlope (V r t : ℝ) (i : Fin 4) (y : ℝ) := 1+2*kap V r t i*y+3*k3 V r t i*y^2\n'
s+='def ParameterBounds (V r t : ℝ) := ∀ i, Span (23/10) (131/20) (B V r t i) ∧ |kap V r t i| ≤ 153/500 ∧ |k3 V r t i| ≤ 620 ∧ |b3 V r t i| ≤ 620 ∧ |u V r t i| ≤ 1405 ∧ shear V r t i ≤ 36/25\n'
s+='theorem parameter_bounds {V r t : ℝ} (hh : Assumptions V r t) : ParameterBounds V r t := by\n'
s+=''.join(f'  have h_{k} := bound_{k} hh\n' for k in [*(f'{name}{i}' for name in ['B','kap','k3','b3','u'] for i in range(4)),*(f'L{i}{i}' for i in range(4))])+'  intro i\n  fin_cases i\n'
for i in range(4):
 s+='  · refine ⟨?_,?_,?_,?_,?_,?_⟩\n'
 s+=f'    · change Span (23/10) (131/20) (B{i} V r t); exact widen h_B{i} (by norm_num)\n'
 for k in ['kap','k3','b3','u']:
  s+=f'    · change |{k}{i} V r t| ≤ _; exact abs_from_span h_{k}{i} (by norm_num)\n'
 s+=f'    · change L{i}{i} V r t ≤ 36/25; exact h_L{i}{i}.2.trans (by norm_num)\n'
# The original all_pair mixed terms; every coefficient bound is independently exported above.
metrics=[]
for mode,ks in [('same',sm),('adj',ad)]:
 for i,k in enumerate(ks):
  for direction in ['left','right','fourth']:
   terms=[]
   if direction=='fourth':indices=[(e,j,e+j-4) for e in range(2,8) for j in range(2,8)]
   else:indices=[(e,1,e-2) if direction=='left' else (1,e,e-2) for e in range(2,8)]
   for e,j,exp in indices:
    key=f'{mode}{i}_{e}_{j}'
    if key not in wanted:continue
    terms.append((key,exp,wanted[key].sup()))
   nm=f'{mode}{i}_{direction}';target=4 if direction=='fourth' else (1 if mode=='same' else 3)
   ex='0'
   for key,exp,_ in reversed(terms):ex=f'(|{key} V r t| * (61/500000:ℝ)^{exp} + {ex})'
   s+=f'def {nm} (V r t : ℝ) := {ex}\n'
   metrics.append((nm,terms,target))
s+='theorem mixed_bounds {V r t : ℝ} (hh : Assumptions V r t) :\n  '+' ∧\n  '.join(f'{nm} V r t < {target}' for nm,_,target in metrics)+' := by\n'
used=sorted({key for _,terms,_ in metrics for key,_,_ in terms})
s+=''.join(f'  have h_{k} := bound_{k} hh\n' for k in used)
for key in used:
 v=wanted[key]
 s+=f'  have a_{key} : |{key} V r t| ≤ {rs(v.sup())} := abs_from_span h_{key} (by norm_num)\n'
s+='  refine ⟨'+','.join('?_ ' for _ in metrics)+'⟩\n'
for nm,terms,target in metrics:
 bound='0';proof='(le_refl (0:ℝ))'
 for key,exp,upper in reversed(terms):
  bound=f'({rs(upper)} * (61/500000:ℝ)^{exp} + {bound})'
  proof=f'(add_le_add (mul_le_mul_of_nonneg_right a_{key} (by norm_num : (0:ℝ) ≤ (61/500000)^{exp})) {proof})'
 s+=f'  · have h : {nm} V r t ≤ {bound} := {proof}\n    exact h.trans_lt (by norm_num)\n'
s+='''
lemma product_abs {a y A P : ℝ} (ha : |a| ≤ A) (hy : |y| ≤ P) : |a*y| ≤ A*P := by
  rw [abs_mul]
  exact mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem pointwise {V r t : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    {y : ℝ} (hy : |y| ≤ 61/500000) :
    2*y^2 ≤ beta V r t i y ∧ beta V r t i y ≤ 7*y^2 ∧
    0 ≤ torqueSlope V r t i y ∧
    |kap V r t i|+(61/500000)*|k3 V r t i| < 1 ∧ shear V r t i ≤ 36/25 := by
  obtain ⟨hB,hk,h3,hb,hu,hs⟩ := parameter_bounds hh i
  have hy2 : |y^2| ≤ (61/500000)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hb' := abs_le.mp (product_abs hb hy)
  have hu' := abs_le.mp (product_abs hu hy2)
  have hk' := abs_le.mp (product_abs hk hy)
  have h3' := abs_le.mp (product_abs h3 hy2)
  have hlo : 2 ≤ B V r t i+b3 V r t i*y+u V r t i*y^2 := by
    linarith only [hB.1,hb'.1,hu'.1]
  have hhi : B V r t i+b3 V r t i*y+u V r t i*y^2 ≤ 7 := by
    linarith only [hB.2,hb'.2,hu'.2]
  refine ⟨?_,?_,?_,?_,hs⟩
  · simpa only [beta,mul_comm] using mul_le_mul_of_nonneg_left hlo (sq_nonneg y)
  · simpa only [beta,mul_comm] using mul_le_mul_of_nonneg_left hhi (sq_nonneg y)
  · unfold torqueSlope
    linarith only [hk'.1,h3'.1]
  · linarith only [hk,h3]

theorem assumptions {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    Assumptions (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) := by
  have h1 : |maV A B C σ| ≤ 5 := by
    unfold maV
    rw [abs_le]
    have := abs_le.mp hA;have := abs_le.mp hB;have := abs_le.mp hC
    constructor <;> linarith
  have h2 : |σ*maV A B C σ| ≤ 1/20000 := by
    calc
      _ ≤ |σ| * 5 := by rw [abs_mul];gcongr
      _ ≤ (1/10^5)*5 := by rw [abs_of_nonneg hl];gcongr
      _ = _ := by norm_num
  have h3 : |maD A B C σ| ≤ 80 := by
    unfold maD
    rw [abs_le]
    have := abs_le.mp hA;have := abs_le.mp hC
    constructor <;> linarith
  have h4 : |σ*maD A B C σ| ≤ 8/10000 := by
    calc
      _ ≤ |σ| * 80 := by rw [abs_mul];gcongr
      _ ≤ (1/10^5)*80 := by rw [abs_of_nonneg hl];gcongr
      _ = _ := by norm_num
  have hw := w_bounds
  have h4' := abs_le.mp h4
  refine ⟨(by simpa only [Span,neg_div] using abs_le.mp h2),?_,?_⟩ <;> simp only [maR,maT,Span] <;>
    constructor <;> linarith only [hw.1,hw.2,h4'.1,h4'.2]
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1AngularBounds.lean').write_text(s)
print('CERTIFIED bounds source',len(s),'metrics',len(metrics),flush=True)
