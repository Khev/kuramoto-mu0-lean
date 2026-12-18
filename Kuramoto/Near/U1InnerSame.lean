import Kuramoto.Near.U1Config
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 1000000

-- torque is already defined identically in our preserved U1Config.
def member (V : ℝ) (i : Fin 4) (y : ℝ) (k : Fin 2) :=
  reference (a+V) (b-V) i k+linearShear (a+V) (b-V) i k*y

def sameKernel (V r t : ℝ) (i : Fin 4) (u v : ℝ) :=
  beta V r t i (chart u)+beta V r t i (chart v)+
  (torque V r t i (chart u)-torque V r t i (chart v))*Real.sin (v-u)+
  (∑ k, (member V i (chart u) k-member V i (chart v) k)^2)*Real.cos (v-u)

lemma small_coord {u : ℝ} (hu0 : |u| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) :
    |chart u| ≤ 61/500000 := by
  convert small_chart hu0 hu using 1 <;> norm_num

lemma torque_difference (V r t : ℝ) (i : Fin 4) (y z : ℝ) :
    torque V r t i y-torque V r t i z =
      (z-y)*(1+kap V r t i*(y+z)+k3 V r t i*(y^2+y*z+z^2)) := by
  unfold torque
  ring

lemma torque_factor {V r t y z : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hy : |y| ≤ 61/500000) (hz : |z| ≤ 61/500000) :
    0 ≤ 1+kap V r t i*(y+z)+k3 V r t i*(y^2+y*z+z^2) := by
  obtain ⟨_,hk,h3,_,_,_⟩ := parameter_bounds hh i
  have hsum : |y+z| ≤ 2*(61/500000) := (abs_add_le _ _).trans (by linarith only [hy,hz])
  have hy2 : |y^2| ≤ (61/500000:ℝ)^2 := by
    simpa only [sq_abs,abs_of_nonneg (sq_nonneg y)] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hz2 : |z^2| ≤ (61/500000:ℝ)^2 := by
    simpa only [sq_abs,abs_of_nonneg (sq_nonneg z)] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hyz : |y*z| ≤ (61/500000:ℝ)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hy hz (abs_nonneg z) (by norm_num)
  have hsum2 : |y^2+y*z+z^2| ≤ 3*(61/500000:ℝ)^2 := by
    calc
      _ ≤ |y^2+y*z|+|z^2| := abs_add_le _ _
      _ ≤ |y^2|+|y*z|+|z^2| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith only [hy2,hyz,hz2]
  have h1 := abs_le.mp (product_abs hk hsum)
  have h2 := abs_le.mp (product_abs h3 hsum2)
  linarith only [h1.1,h2.1]

lemma chart_mono {u v : ℝ} (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) (h : u ≤ v) :
    chart u ≤ chart v := by
  unfold chart
  have hp := Real.pi_pos
  obtain ⟨hu0,hu1⟩ := abs_le.mp hu
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  exact mul_le_mul_of_nonneg_left (Real.strictMonoOn_tan.monotoneOn
    (show u/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show v/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (by linarith)) (by norm_num)

lemma torque_order {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) (h : u ≤ v) :
    torque V r t i (chart v) ≤ torque V r t i (chart u) := by
  have hy := small_coord hu0 hu
  have hz := small_coord hv0 hv
  have hfac := torque_factor hh i hy hz
  have hchart := chart_mono hu0 hv0 h
  have he := torque_difference V r t i (chart u) (chart v)
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hchart) hfac]

/-- Same-sheet kernel sign for the actual trigonometric kernel and cfg fields. -/
theorem same_nonnegative {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    0 ≤ sameKernel V r t i u v := by
  have hβu : 0 ≤ beta V r t i (chart u) :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _)).trans (pointwise hh i (small_coord hu0 hu)).1
  have hβv : 0 ≤ beta V r t i (chart v) :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _)).trans (pointwise hh i (small_coord hv0 hv)).1
  have hdiff : |v-u| ≤ Real.pi/2 := by
    have h1 := (abs_sub v u).trans (add_le_add hv0 hu0)
    linarith only [h1]
  have hcos : 0 ≤ Real.cos (v-u) := Real.cos_nonneg_of_mem_Icc (abs_le.mp hdiff)
  have hτ : 0 ≤ (torque V r t i (chart u)-torque V r t i (chart v))*Real.sin (v-u) := by
    rcases le_total u v with h|h
    · have he := torque_order hh i hu0 hv0 hu hv h
      exact mul_nonneg (sub_nonneg.mpr he) (Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr h) (by have := abs_le.mp hdiff; linarith [Real.pi_pos]))
    · have he := torque_order hh i hv0 hu0 hv hu h
      have hs : Real.sin (v-u) ≤ 0 := by
        have hh' : Real.sin (u-v) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi
          (sub_nonneg.mpr h) (by have := abs_le.mp hdiff; linarith [Real.pi_pos])
        rw [show v-u=-(u-v) by ring,Real.sin_neg]
        linarith only [hh']
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) hs
  have hn : 0 ≤ ∑ k, (member V i (chart u) k-member V i (chart v) k)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold sameKernel
  linarith only [hβu,hβv,hτ,mul_nonneg hn hcos]
end
end Kuramoto.Near.Ultra.AngularData
