import Kuramoto.Near.U1KernelData
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 3000000

lemma shear_gram {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V) (i j : Fin 4) :
    (∑ k, linearShear (a+V) (b-V) i k*linearShear (a+V) (b-V) j k) =
      shearGram V r t i j := by
  simp only [linearShear,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    div_mul_div_comm,← pow_two,Real.sq_sqrt hU.le,Real.sq_sqrt hZ.le]
  fin_cases i <;> fin_cases j <;>
    norm_num [shearGram,L,L00,L01,L02,L03,L10,L11,L12,L13,L20,L21,L22,L23,L30,L31,L32,L33,
      n50,n51,n52,n53,n54,n55,n56,n57,n58,n59,n60,n61,n62,n63,n64,n65,n66,n67,n68,n69,
      n70,n71,n72,n73,n74,n75,n76,n77,n78,n79,n22,n23,n24] <;> ring

lemma cross_shear {U Z : ℝ} (hU : 0 < U) (hZ : 0 < Z) (i j k : Fin 4) :
    2*(∑ l, (reference U Z i l-reference U Z j l)*linearShear U Z k l) = crossShear i j k := by
  have hu : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
  have hz : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.mpr hZ).ne'
  simp only [reference,linearShear,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,crossShear]
  field_simp
  <;> ring

lemma affine_distance (ri rj li lj : Fin 2 → ℝ) (y z : ℝ) :
    (∑ k, (ri k+li k*y-(rj k+lj k*z))^2) =
      (∑ k, (ri k-rj k)^2)+2*(∑ k, (ri k-rj k)*li k)*y-
      2*(∑ k, (ri k-rj k)*lj k)*z+
      (∑ k, li k^2)*y^2+(∑ k, lj k^2)*z^2-2*(∑ k, li k*lj k)*y*z := by
  simp only [Fin.sum_univ_two]
  ring

lemma member_same_distance {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V)
    (i : Fin 4) (y z : ℝ) :
    (∑ k, (member V i y k-member V i z k)^2) = shear V r t i*(y-z)^2 := by
  have hd (k) : member V i y k-member V i z k = linearShear (a+V) (b-V) i k*(y-z) := by
    unfold member; ring
  simp only [hd,mul_pow,← sum_mul]
  rw [shear_eq (r:=r) (t:=t) hU hZ]

lemma member_adjacent_distance {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V)
    (i : Fin 4) (y z : ℝ) :
    (∑ k, (member V i y k-member V (i+1) z k)^2) =
      1+crossShear i (i+1) i*y-crossShear i (i+1) (i+1)*z+
      shear V r t i*y^2+shear V r t (i+1)*z^2-
      2*shearGram V r t i (i+1)*y*z := by
  unfold member
  rw [affine_distance,reference_adjacent hU.le hZ.le (by unfold a;ring),
    cross_shear hU hZ,cross_shear hU hZ,
    shear_eq (r:=r) (t:=t) hU hZ,shear_eq (r:=r) (t:=t) hU hZ,shear_gram hU hZ]

lemma sine_difference {u v : ℝ} (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) :
    Real.sin (v-u)*chartD (chart u)*chartD (chart v) = sineNumerator (chart u) (chart v) := by
  rw [Real.sin_sub,chart_cos hu,chart_cos hv,chart_sin u,chart_sin v]
  have hd := chartD_pos (chart u)
  have he := chartD_pos (chart v)
  unfold sineNumerator
  field_simp
  <;> ring

lemma cosine_difference {u v : ℝ} (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) :
    Real.cos (v-u)*chartD (chart u)*chartD (chart v) = cosineNumerator (chart u) (chart v) := by
  rw [Real.cos_sub,chart_cos hu,chart_cos hv,chart_sin u,chart_sin v]
  have hd := chartD_pos (chart u)
  have he := chartD_pos (chart v)
  unfold cosineNumerator
  field_simp
  <;> ring

theorem same_kernel_polynomial {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V)
    (i : Fin 4) {u v : ℝ} (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) :
    sameKernel V r t i u v*chartD (chart u)*chartD (chart v) =
      samePoly V r t i (chart u) (chart v) := by
  rw [samePoly_eq]
  unfold sameKernel sameNumerator
  rw [member_same_distance hU hZ]
  linear_combination
    (torque V r t i (chart u)-torque V r t i (chart v))*sine_difference hu hv+
    shear V r t i*(chart u-chart v)^2*cosine_difference hu hv

def adjacentKernel (V r t : ℝ) (i : Fin 4) (u v : ℝ) :=
  beta V r t i (chart u)+beta V r t (i+1) (chart v)+
  (torque V r t i (chart u)-torque V r t (i+1) (chart v))*Real.sin (Real.pi/2+(v-u))+
  (∑ k, (member V i (chart u) k-member V (i+1) (chart v) k)^2)*Real.cos (Real.pi/2+(v-u))

theorem adjacent_kernel_polynomial {V r t : ℝ} (hU : 0 < a+V) (hZ : 0 < b-V)
    (i : Fin 4) {u v : ℝ} (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) :
    adjacentKernel V r t i u v*chartD (chart u)*chartD (chart v) =
      adjPoly V r t i (chart u) (chart v) := by
  rw [adjPoly_eq]
  unfold adjacentKernel adjacentNumerator
  rw [member_adjacent_distance hU hZ]
  simp only [Real.sin_add,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two,
    one_mul,zero_mul,zero_add,add_zero,zero_sub]
  linear_combination
    (torque V r t i (chart u)-torque V r t (i+1) (chart v))*cosine_difference hu hv-
    (1+crossShear i (i+1) i*chart u-crossShear i (i+1) (i+1)*chart v+
      shear V r t i*(chart u)^2+shear V r t (i+1)*(chart v)^2-
      2*shearGram V r t i (i+1)*chart u*chart v)*sine_difference hu hv
end
end Kuramoto.Near.Ultra.AngularData
