from u1_angular import *
import re
s='''import Kuramoto.Near.U1AngularBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 0
'''
for i,rhs in enumerate(['(31/40)^2/(b-V)','h^2/(a+V)+c^2/(b-V)','d^2/(b-V)','h^2/(a+V)+c^2/(b-V)']):
 key=f'L{i}{i}';v=wanted[key];seen=set()
 def rec(v):
  m=re.fullmatch(r'n(\d+) V r t',v.term)
  if not m:return
  j=int(m[1])
  if j in seen:return
  seen.add(j);rec(nodes[j][1]);rec(nodes[j][2])
 rec(v)
 defs=','.join([key]+[f'n{j}' for j in sorted(seen,reverse=True)])
 s+=f'lemma {key}_eq (V r t : ℝ) : {key} V r t = {rhs} := by\n  simp only [{defs}]\n  ring\n'
s+='''
def E (i : Fin 4) : Fin 2 → ℝ := ![![-1,0],![0,1],![1,0],![0,-1]] i
def L (i : Fin 4) : Fin 2 → ℝ := ![![0,31/40],![h,c],![0,d],![-h,c]] i
def reference (U Z : ℝ) (i : Fin 4) : Fin 2 → ℝ :=
  ![Real.sqrt U*E i 0,Real.sqrt Z*E i 1]
def linearShear (U Z : ℝ) (i : Fin 4) : Fin 2 → ℝ :=
  ![L i 0/Real.sqrt U,L i 1/Real.sqrt Z]

def torque (V r t : ℝ) (i : Fin 4) (y : ℝ) :=
  -y-kap V r t i*y^2-k3 V r t i*y^3
lemma torque_derivative (V r t : ℝ) (i : Fin 4) (y : ℝ) :
    HasDerivAt (torque V r t i) (-torqueSlope V r t i y) y := by
  convert (((hasDerivAt_id y).neg.sub (((hasDerivAt_id y).pow 2).const_mul (kap V r t i))).sub
    (((hasDerivAt_id y).pow 3).const_mul (k3 V r t i))) using 1 <;>
    first | rfl | (funext z; simp [torque]; ring) | (norm_num [torqueSlope]; ring)

lemma shear_eq {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V) (i : Fin 4) :
    (∑ j, (linearShear (a+V) (b-V) i j)^2) = shear V r t i := by
  have hu := Real.sq_sqrt hU.le
  have hz := Real.sq_sqrt hZ.le
  fin_cases i <;>
    simp [linearShear,L,shear,Fin.sum_univ_two,div_pow,hu,hz,
      L00_eq,L11_eq,L22_eq,L33_eq]

lemma reference_adjacent {U Z : ℝ} (hU : 0 ≤ U) (hZ : 0 ≤ Z) (h : U+Z=1) (i : Fin 4) :
    (∑ j, (reference U Z i j-reference U Z (i+1) j)^2) = 1 := by
  have hu := Real.sq_sqrt hU
  have hz := Real.sq_sqrt hZ
  fin_cases i <;> norm_num [reference,E,Fin.sum_univ_two] <;> nlinarith only [hu,hz,h]

lemma parameters_positive {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    0 < a+σ*maV A B C σ ∧ 0 < b-σ*maV A B C σ := by
  obtain ⟨_,_,hU,hZ,_⟩ := regular hA hB hC hl hu
  refine ⟨hU,?_⟩
  convert hZ using 1
  unfold maZ maU a
  ring

theorem inner_field_bounds {A B C σ : ℝ}
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1) (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5)
    (i : Fin 4) {y : ℝ} (hy : |y| ≤ 61/500000) :
    let V := σ*maV A B C σ
    let r := maR A B C σ
    let t := maT A B C σ
    2*y^2 ≤ beta V r t i y ∧ beta V r t i y ≤ 7*y^2 ∧
    0 ≤ torqueSlope V r t i y ∧
    (∑ j, (linearShear (a+V) (b-V) i j)^2) ≤ (6/5)^2 ∧
    (∑ j, (reference (a+V) (b-V) i j-reference (a+V) (b-V) (i+1) j)^2) = 1 := by
  dsimp only
  have hh := assumptions hA hB hC hl hu
  obtain ⟨hb,hb',ht,_,hs⟩ := pointwise hh i hy
  obtain ⟨hU,hZ⟩ := parameters_positive hA hB hC hl hu
  refine ⟨hb,hb',ht,?_,?_⟩
  · rw [shear_eq (r:=maR A B C σ) (t:=maT A B C σ) hU hZ i]
    convert hs using 1 <;> norm_num
  · apply reference_adjacent hU.le hZ.le
    unfold a;ring
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1Config.lean').write_text(s)
