import Kuramoto.Near.U1Weights
import Kuramoto.Near.U1InnerBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000

lemma reference_opposite {U Z : ℝ} (hu : 12/25 ≤ U) (hz : 12/25 ≤ Z) (i : Fin 4) :
    19/10 ≤ ∑ k, (reference U Z i k-reference U Z (i+2) k)^2 := by
  have hU : 0 ≤ U := by linarith only [hu]
  have hZ : 0 ≤ Z := by linarith only [hz]
  have h0 := Real.sq_sqrt hU
  have h1 := Real.sq_sqrt hZ
  fin_cases i <;> norm_num [reference,E,Fin.sum_univ_two] <;> nlinarith only [h0,h1,hu,hz]

lemma distance_lower (ri rj li lj : Fin 2 → ℝ) (y z : ℝ) :
    (∑ k, (ri k-rj k)^2)/2-2*((∑ k, li k^2)*y^2+(∑ k, lj k^2)*z^2) ≤
      ∑ k, (ri k+li k*y-(rj k+lj k*z))^2 := by
  have h (k : Fin 2) :
      (ri k-rj k)^2/2-2*(li k^2*y^2+lj k^2*z^2) ≤
        (ri k+li k*y-(rj k+lj k*z))^2 := by
    nlinarith only [sq_nonneg ((ri k-rj k)+2*(li k*y-lj k*z)),
      sq_nonneg (li k*y+lj k*z)]
  have he := sum_le_sum (s:=univ) (fun k _ => h k)
  simpa only [sum_sub_distrib,sum_add_distrib,sum_div,← sum_mul,← mul_sum] using he

lemma member_opposite_distance {V r t y z : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) :
    9/10 ≤ ∑ k, (member V i y k-member V (i+2) z k)^2 := by
  obtain ⟨hU,hZ⟩ := parameter_weights hh
  have hu : 0 < a+V := by linarith only [hU.1]
  have hv : 0 < b-V := by linarith only [hZ.1]
  have hi := (parameter_bounds hh i).2.2.2.2.2
  have hj := (parameter_bounds hh (i+2)).2.2.2.2.2
  have hl := distance_lower (reference (a+V) (b-V) i) (reference (a+V) (b-V) (i+2))
    (linearShear (a+V) (b-V) i) (linearShear (a+V) (b-V) (i+2)) y z
  rw [shear_eq (r:=r) (t:=t) hu hv,shear_eq (r:=r) (t:=t) hu hv] at hl
  have he := reference_opposite hU.1 hZ.1 i
  have hy2 : y^2 ≤ (61/500000:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hz2 : z^2 ≤ (61/500000:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hip := mul_le_mul_of_nonneg_right hi (sq_nonneg y)
  have hjp := mul_le_mul_of_nonneg_right hj (sq_nonneg z)
  dsimp only [member]
  nlinarith only [hl,he,hip,hjp,hy2,hz2]

lemma inner_torque_abs {V r t y : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hy : |y| ≤ 61/500000) : |torque V r t i y| ≤ 1/1000 := by
  obtain ⟨_,hk,h3,_,_,_⟩ := parameter_bounds hh i
  have h2 := power_abs hy 2
  have hp3 := power_abs hy 3
  have he : |torque V r t i y| ≤ |y|+|kap V r t i| *|y^2|+|k3 V r t i| *|y^3| := by
    unfold torque
    apply (abs_sub _ _).trans
    have he := abs_sub (-y) (kap V r t i*y^2)
    rw [abs_neg,abs_mul] at he
    rw [abs_mul]
    linarith only [he]
  have hk' := mul_le_mul hk h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 153/500)
  have h3' := mul_le_mul h3 hp3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 620)
  linarith only [he,hy,hk',h3']

def oppositeKernel (V r t : ℝ) (i : Fin 4) (u v : ℝ) :=
  beta V r t i (chart u)+beta V r t (i+2) (chart v)+
  (torque V r t i (chart u)-torque V r t (i+2) (chart v))*Real.sin (Real.pi+(v-u))+
  (∑ k, (member V i (chart u) k-member V (i+2) (chart v) k)^2)*Real.cos (Real.pi+(v-u))

theorem opposite_nonpositive {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    oppositeKernel V r t i u v ≤ 0 := by
  have hy := small_coord hu0 hu
  have hz := small_coord hv0 hv
  have hbi := (pointwise hh i hy).2.1
  have hbj := (pointwise hh (i+2) hz).2.1
  have hti := inner_torque_abs hh i hy
  have htj := inner_torque_abs hh (i+2) hz
  have ht : |torque V r t i (chart u)-torque V r t (i+2) (chart v)| ≤ 2/1000 :=
    (abs_sub _ _).trans (by linarith only [hti,htj])
  have htor : (torque V r t i (chart u)-torque V r t (i+2) (chart v))*Real.sin (Real.pi+(v-u)) ≤ 2/1000 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul ht (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2/1000)
  have hdiff : |v-u| ≤ 120/500000 := (abs_sub _ _).trans (by linarith only [hv,hu])
  have hdiff2 : (v-u)^2 ≤ (120/500000:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hc : Real.cos (Real.pi+(v-u)) ≤ -(99/100) := by
    rw [Real.cos_add,Real.cos_pi,Real.sin_pi]
    nlinarith only [(Kuramoto.P2.NearMain.cos_defect (v-u)).2,hdiff2]
  have hd := member_opposite_distance hh i hy hz
  have hn : 0 ≤ ∑ k, (member V i (chart u) k-member V (i+2) (chart v) k)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hcost := mul_le_mul_of_nonneg_left hc hn
  have hy2 : (chart u)^2 ≤ (61/500000:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hz2 : (chart v)^2 ≤ (61/500000:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  unfold oppositeKernel
  nlinarith only [hbi,hbj,htor,hcost,hd,hy2,hz2]
end
end Kuramoto.Near.Ultra.AngularData
