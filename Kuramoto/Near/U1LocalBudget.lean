import Kuramoto.Near.U1LocalPrice
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000

def Q2 (V r t : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) :=
  ![Q0_2 V r t X,Q1_2 V r t X,Q2_2 V r t X,Q3_2 V r t X] i
def Q3 (V r t : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) :=
  ![Q0_3 V r t X,Q1_3 V r t X,Q2_3 V r t X,Q3_3 V r t X] i

theorem raw_price_identity (V r t y : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) :
    (∑ j, rawPrice V r t i y j*X j)-mu0*beta V r t i y =
    (Q2 V r t X i*y^2+Q3 V r t X i*y^3+H4 V r t X i*y^4+
      H5 V r t X i*y^5+H6 V r t X i*y^6)/chartD y := by
  fin_cases i
  · exact raw_price0_identity V r t y X
  · exact raw_price1_identity V r t y X
  · exact raw_price2_identity V r t y X
  · exact raw_price3_identity V r t y X

/-- This is an explicit remaining scalar hypothesis, not an instance from Paid. -/
def LocalBudget (V r t : ℝ) (X : Fin 4 → ℝ) (R : ℝ) :=
  ∀ i y, |y| ≤ 61/500000 → Q2 V r t X i+Q3 V r t X i*y ≤
    154/10*R-(if i=0 then 27 else 0)*y^2

theorem local_price_of_budget {V r t R : ℝ} {X : Fin 4 → ℝ}
    (hh : Assumptions V r t) (hX : MassBox X) (hb : LocalBudget V r t X R)
    (i : Fin 4) {u : ℝ} (hu0 : |u| ≤ Real.pi/4) (hu : |u| ≤ 60/500000) :
    (∑ j, rawPrice V r t i (chart u) j*X j)-mu0*beta V r t i (chart u) ≤
      154/10*R*inner2 u-26*inner4 u := by
  have hy := small_coord hu0 hu
  have he := fourth_endpoint hh hX i hy
  have hq := mul_le_mul_of_nonneg_right (hb i (chart u) hy) (sq_nonneg (chart u))
  rw [raw_price_identity]
  have hd := chartD_pos (chart u)
  apply (div_le_iff₀ hd).mpr
  have hc : (154/10*R*inner2 u-26*inner4 u)*chartD (chart u) =
      154/10*R*(chart u)^2-26*(chart u)^4 := by
    unfold inner2 inner4
    field_simp
  rw [hc]
  by_cases hi : i=0
  · simp only [hi,ite_true] at he hq ⊢
    nlinarith only [he,hq]
  · simp only [hi,ite_false,zero_mul,sub_zero] at he hq
    nlinarith only [he,hq]

theorem paid_quadratic {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)
    {A B C σ : ℝ} (hp : Paid O A B C σ) :
    Q0_2 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) O.X < -(1/1000) ∧
    Q1_2 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) O.X+σ*tax A B C ≤
      126/10*O.sheets.radianSq-45/1000*σ ∧
    Q2_2 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) O.X ≤
      126/10*O.sheets.radianSq-45/1000*σ ∧
    Q3_2 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) O.X+σ*tax C B A ≤
      126/10*O.sheets.radianSq-45/1000*σ := by
  rw [axis_mass O hp.toAxis,Q0_2_axis,Q1_2_axis,Q2_2_axis,Q3_2_axis]
  exact ⟨hp.pw,hp.pa,hp.pb,hp.pc⟩

def insideBeta {W : Type} [Fintype W] {θ : W → ℝ} (O : OrderedSheets θ)
    (V r t : ℝ) (u : W) := maskI 60 (O.offset u) (beta V r t (O.label u) (chart (O.offset u)))

theorem majorant_one_of_budget {W : Type} [Fintype W] {θ : W → ℝ} (O : OrderedSheets θ)
    {V r t : ℝ} (hh : Assumptions V r t) (hX : MassBox O.X)
    (hb : LocalBudget V r t O.X O.sheets.radianSq) (u : W) :
    (∑ j, (majorant O V r t).price u j*O.X j)-mu0*insideBeta O V r t u ≤
      154/10*O.sheets.radianSq*power O u-26*fourth O u := by
  by_cases hu : |O.offset u| ≤ 60/500000
  · simpa only [majorant,priceField,insideBeta,power,fourth,maskI,ite_eq_left hu] using
      local_price_of_budget hh hX hb (O.label u) (O.offset_abs u) hu
  · simp only [majorant,priceField,insideBeta,power,fourth,maskI,ite_eq_right hu,
      zero_mul,mul_zero,sub_zero,sum_const_zero,le_refl]
end
end Kuramoto.Near.Ultra.AngularData
