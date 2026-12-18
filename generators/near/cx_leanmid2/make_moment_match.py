from pathlib import Path
s='''import Kuramoto.Middle.W11SignedScalar
import Kuramoto.Middle.W11Mesh
/-! The actual integer scalar moments normalize to the exact k6 mass vertices
and both closed width endpoints. No Python equality is assumed. -/
namespace Kuramoto.Middle.W11MomentMatch
open SignedScalar PrismGeometry

def radius (r : Bool) : ℚ := if r then 1189/100000 else 2341/200000
def width (e : Bool) : ℚ := if e then 7/125 else 47/1000

def check (ms : Bool → Bool → Fin 3 → Moment) (T : Triangle) : Bool :=
  [false,true].all fun r => [false,true].all fun e =>
    ([0,1,2] : List (Fin 3)).all fun i =>
      decide (0<(ms r e i).one) &&
      ([0,1,2,3] : List (Fin 4)).all (fun j => decide
        (((ms r e i).x j:ℚ)/(ms r e i).one=1/4+radius r*T i j)) &&
      decide (((ms r e i).z:ℚ)/(ms r e i).one=(width e)^2)

noncomputable section

theorem sound {ms : Bool → Bool → Fin 3 → Moment} {T : Triangle}
    (h : check ms T=true) (r e : Bool) (i : Fin 3) :
    0<(ms r e i).one ∧
    (∀ j, ((ms r e i).x j:ℝ)/(ms r e i).one=1/4+(radius r:ℝ)*(T i j:ℝ)) ∧
    ((ms r e i).z:ℝ)/(ms r e i).one=(width e:ℝ)^2 := by
  have hb (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have hi : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h r (hb r)) e (hb e)) i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1.1,?_,?_⟩
  · intro j
    have hj : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
    have he := of_decide_eq_true (List.all_eq_true.mp hh.1.2 j hj)
    have hc := congrArg (fun q : ℚ => (q:ℝ)) he
    simp only [Rat.cast_divInt,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast] at hc
    norm_num at hc ⊢
    exact hc
  · have hc := congrArg (fun q : ℚ => (q:ℝ)) hh.2
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow] using hc
end
'''
for i in range(29):
 s+=f'theorem matched{i} : check PrismSigned.W11C{i}.moments W11Mesh.triangle{i}=true := by decide +kernel\n'
s+='end Kuramoto.Middle.W11MomentMatch\n'
Path('lean/Kuramoto/Middle/W11MomentMatch.lean').write_text(s)
