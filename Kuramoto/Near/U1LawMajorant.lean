import Kuramoto.Near.U1CanonicalMajorant
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem raw_price_nonnegative {V r t y : ℝ} (hh : Assumptions V r t)
    (hy : |y| ≤ 61/500000) (i j : Fin 4) : 0 ≤ rawPrice V r t i y j := by
  have hd := chartD_pos y
  have h0 := same0_pureLeft_nonnegative hh hy
  have h1 := same1_pureLeft_nonnegative hh hy
  have h2 := same2_pureLeft_nonnegative hh hy
  have h3 := same3_pureLeft_nonnegative hh hy
  have a0 := adj0_pureLeft_nonnegative hh hy
  have a1 := adj1_pureLeft_nonnegative hh hy
  have a2 := adj2_pureLeft_nonnegative hh hy
  have a3 := adj3_pureLeft_nonnegative hh hy
  have b0 := adj0_pureRight_nonnegative hh hy
  have b1 := adj1_pureRight_nonnegative hh hy
  have b2 := adj2_pureRight_nonnegative hh hy
  have b3 := adj3_pureRight_nonnegative hh hy
  fin_cases i <;> fin_cases j <;> norm_num only [rawPrice,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk]
  all_goals positivity

variable {W : Type} [Fintype W] {θ : W → ℝ}

def priceField (O : OrderedSheets θ) (V r t : ℝ) (u : W) (j : Fin 4) :=
  maskI 60 (O.offset u) (rawPrice V r t (O.label u) (chart (O.offset u)) j)
def gramField (O : OrderedSheets θ) (V r t : ℝ) (u : W) (j : Fin 4) :=
  maskI 60 (O.offset u) (gramFactor V r t (O.label u) j*Real.sin (O.offset u))
def majorant (O : OrderedSheets θ) (V r t : ℝ) : Majorant W :=
  ⟨priceField O V r t,errorField O V r t,gramField O V r t⟩

theorem majorant_small (O : OrderedSheets θ) {V r t : ℝ} (hh : Assumptions V r t) (u : W) :
    (∑ j, ((majorant O V r t).err u j)^2) ≤ 19*(power O u)^2 :=
  error_field_bound O hh u

theorem price_nonnegative (O : OrderedSheets θ) {V r t : ℝ} (hh : Assumptions V r t)
    (u : W) (j : Fin 4) : 0 ≤ (majorant O V r t).price u j := by
  by_cases hu : |O.offset u| ≤ 60/500000
  · simp only [majorant,priceField,maskI,ite_eq_left hu]
    exact raw_price_nonnegative hh (small_coord (O.offset_abs u) hu) _ _
  · simp only [majorant,priceField,maskI,ite_eq_right hu,le_refl]

lemma gram_scaled (f g : Fin 4 → ℝ) (u v : ℝ) :
    (∑ k, (f k*u)*(g k*v)) = (∑ k, f k*g k)*(u*v) := by
  rw [sum_mul]
  apply sum_congr rfl;intro k _;ring

theorem bound_on_inner (O : OrderedSheets θ) (V r t : ℝ) (u v : W)
    (hu : |O.offset u| ≤ 60/500000) (hv : |O.offset v| ≤ 60/500000) :
    (majorant O V r t).bound O u v =
      canonicalBound V r t (O.label u) (O.offset u) (O.label v) (O.offset v) := by
  classical
  unfold Majorant.bound Majorant.localPart
  simp only [majorant,priceField,errorField,gramField,Y,y,power,maskI,
    ite_eq_left hu,ite_eq_left hv,Central.inn,canonicalBound]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,mem_univ,ite_true]
  rw [gram_scaled]
  by_cases hj : O.label u=O.label v
  · subst_vars
    simp only [hj,ite_true]
    ring
  · simp only [hj,ite_false,Ne.symm hj]
    ring

theorem bound_with_outer (O : OrderedSheets θ) {V r t : ℝ} (hh : Assumptions V r t)
    (u v : W) (h : ¬(|O.offset u| ≤ 60/500000 ∧ |O.offset v| ≤ 60/500000)) :
    0 ≤ (majorant O V r t).bound O u v := by
  have hp := price_nonnegative O hh u (O.label v)
  have hq := price_nonnegative O hh v (O.label u)
  unfold Majorant.bound Majorant.localPart
  by_cases hu : |O.offset u| ≤ 60/500000
  · have hv : ¬|O.offset v| ≤ 60/500000 := fun hv => h ⟨hu,hv⟩
    simpa [majorant,priceField,errorField,gramField,Y,y,power,maskI,hu,hv,Central.inn] using hp
  · by_cases hv : |O.offset v| ≤ 60/500000
    · simpa [majorant,priceField,errorField,gramField,Y,y,power,maskI,hu,hv,Central.inn] using hq
    · simp [majorant,priceField,errorField,gramField,Y,y,power,maskI,hu,hv,Central.inn]

theorem bound_same_nonnegative (O : OrderedSheets θ) {V r t : ℝ} (hh : Assumptions V r t)
    (u v : W) (hj : O.label u=O.label v) : 0 ≤ (majorant O V r t).bound O u v := by
  by_cases h : |O.offset u| ≤ 60/500000 ∧ |O.offset v| ≤ 60/500000
  · rw [bound_on_inner O V r t u v h.1 h.2,← hj]
    exact canonical_same_nonnegative hh _ (O.offset_abs u) (O.offset_abs v) h.1 h.2
  · exact bound_with_outer O hh u v h

theorem bound_opposite_nonnegative (O : OrderedSheets θ) {V r t : ℝ} (hh : Assumptions V r t)
    (u v : W) (hj : O.label v=O.label u+2) : 0 ≤ (majorant O V r t).bound O u v := by
  by_cases h : |O.offset u| ≤ 60/500000 ∧ |O.offset v| ≤ 60/500000
  · rw [bound_on_inner O V r t u v h.1 h.2,hj]
    exact canonical_opposite_nonnegative hh _
  · exact bound_with_outer O hh u v h
end
end Kuramoto.Near.Ultra.AngularData
