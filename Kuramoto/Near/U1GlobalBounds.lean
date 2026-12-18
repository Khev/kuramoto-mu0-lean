import Kuramoto.Near.U1CompletedField
import Kuramoto.Near.U1VectorBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

lemma anchor_weight_bounds {V r t : ℝ} (hh : Assumptions V r t) (i : Fin 4) :
    12/25 ≤ anchorWeight (a+V) (b-V) i ∧ anchorWeight (a+V) (b-V) i ≤ 13/25 := by
  obtain ⟨ha,hb⟩ := parameter_weights hh
  fin_cases i
  · simpa [anchorWeight,Span] using hb
  · simpa [anchorWeight,Span] using ha
  · simpa [anchorWeight,Span] using hb
  · simpa [anchorWeight,Span] using ha

lemma outer_uniform {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) :
    (outerRecipe V i u).β ≤ 100*u^2 ∧ |(outerRecipe V i u).τ| ≤ 9 ∧
    |(outerRecipe V i u).τ+u| ≤ 100*u^2 ∧
    norm2 (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k) ≤ 9*u^2 ∧
    norm2 (outerRecipe V i u).v ≤ 1 := by
  have ha := anchor_weight_bounds hh i
  obtain ⟨_,hβ,hτ,he,hv⟩ := Star.choose_uniform ha (abs_nonneg u) hu
  have hnorm := Star.choose_norm ha (abs_nonneg u) hu
  have hidx : starIndex i (decide (u<0)) i=0 := by simp [starIndex]
  have hdist := rotate_reference_distance (a+V) (b-V) (by unfold a;ring) i i (decide (u<0))
    (Star.choose (anchorWeight (a+V) (b-V) i) |u|).v
  have hn := rotate_distance i (decide (u<0))
    (Star.choose (anchorWeight (a+V) (b-V) i) |u|).v (fun _ => 0)
  have hz : rotateVector i (decide (u<0)) (fun _ => 0)=fun _ => 0 := by
    ext k;fin_cases i <;> fin_cases k <;> simp [rotateVector]
  rw [hz] at hn
  simp only [sub_zero] at hn
  refine ⟨by simpa only [outerRecipe,sq_abs] using hβ,?_,?_,?_,?_⟩
  · change |orient (decide (u<0))*(Star.choose (anchorWeight (a+V) (b-V) i) |u|).τ| ≤ _
    cases hh' : decide (u<0) <;> simpa [orient,hh'] using hτ
  · have hid : (outerRecipe V i u).τ+u = orient (decide (u<0))*
        ((Star.choose (anchorWeight (a+V) (b-V) i) |u|).τ+|u|) := by
      simp only [outerRecipe,mul_add,signed_abs]
    rw [hid,abs_mul]
    have ho : |orient (decide (u<0))|=1 := by cases hh' : decide (u<0) <;> norm_num [orient,hh']
    rw [ho,one_mul]
    simpa only [sq_abs] using he
  · change (∑ k, (rotateVector i (decide (u<0))
        (Star.choose (anchorWeight (a+V) (b-V) i) |u|).v k-reference (a+V) (b-V) i k)^2) ≤ _
    rw [hdist,hidx]
    simpa only [sq_abs] using hv
  · change (∑ k, (rotateVector i (decide (u<0))
        (Star.choose (anchorWeight (a+V) (b-V) i) |u|).v k)^2) ≤ _
    rw [hn]
    exact hnorm

lemma outer_small {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hs : |u| ≤ 1/10) :
    (outerRecipe V i u).β ≤ 2*u^2 ∧ |(outerRecipe V i u).τ| ≤ 4*|u| := by
  obtain ⟨_,hβ,hτ⟩ := Star.choose_small (anchor_weight_bounds hh i) (abs_nonneg u) hu hs
  refine ⟨by simpa only [outerRecipe,sq_abs] using hβ,?_⟩
  change |orient (decide (u<0))*(Star.choose (anchorWeight (a+V) (b-V) i) |u|).τ| ≤ _
  cases hh' : decide (u<0) <;> simpa [orient,hh'] using hτ

lemma completed_uniform {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) :
    (completedRecipe V r t i u).β ≤ 100*u^2 ∧
    |(completedRecipe V r t i u).τ+u| ≤ 100*u^2 ∧
    norm2 (fun k => (completedRecipe V r t i u).v k-reference (a+V) (b-V) i k) ≤ 9*u^2 := by
  unfold completedRecipe
  split
  · rename_i hi
    obtain ⟨_,hβ,hτ,hv⟩ := inner_partner_bounds hh i
      (by linarith only [(parameter_weights hh).1.1])
      (by linarith only [(parameter_weights hh).2.1]) hu hi
    exact ⟨by nlinarith only [hβ,sq_nonneg u],by nlinarith only [hτ,sq_nonneg u],hv⟩
  · obtain ⟨hβ,_,hτ,hv,_⟩ := outer_uniform hh i hu
    exact ⟨hβ,hτ,hv⟩

lemma completed_small {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hs : |u| ≤ 1/10) :
    (completedRecipe V r t i u).β ≤ 8*u^2 ∧ |(completedRecipe V r t i u).τ| ≤ 4*|u| := by
  unfold completedRecipe
  split
  · rename_i hi
    obtain ⟨_,hβ,hτ,_⟩ := inner_partner_bounds hh i
      (by linarith only [(parameter_weights hh).1.1])
      (by linarith only [(parameter_weights hh).2.1]) hu hi
    refine ⟨hβ,?_⟩
    have he : |torque V r t i (chart u)| ≤ |torque V r t i (chart u)+u|+|u| := by
      simpa using abs_sub (torque V r t i (chart u)+u) u
    have hu2 := mul_le_mul_of_nonneg_right hs (abs_nonneg u)
    rw [←pow_two,sq_abs] at hu2
    nlinarith only [he,hτ,hu2,abs_nonneg u]
  · obtain ⟨hβ,hτ⟩ := outer_small hh i hu hs
    exact ⟨by nlinarith only [hβ,sq_nonneg u],hτ⟩

lemma reference_norm {V r t : ℝ} (hh : Assumptions V r t) (j : Fin 4) :
    norm2 (reference (a+V) (b-V) j) ≤ 13/25 := by
  obtain ⟨hU,hZ⟩ := parameter_weights hh
  have hu : 0 ≤ a+V := by linarith only [hU.1]
  have hz : 0 ≤ b-V := by linarith only [hZ.1]
  fin_cases j <;> norm_num [norm2,reference,E,Fin.sum_univ_two,Real.sq_sqrt hu,Real.sq_sqrt hz]
  all_goals first | linarith only [hU.2] | linarith only [hZ.2]

lemma outer_reference_distance_bound {V r t u : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) :
    norm2 (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) j k) ≤ 9 := by
  have hn := norm2_sub (outerRecipe V i u).v (reference (a+V) (b-V) j)
  have hv := (outer_uniform hh i hu).2.2.2.2
  have hr := reference_norm hh j
  linarith only [hn,hv,hr]
end
end Kuramoto.Near.Ultra.AngularData
