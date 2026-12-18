import Kuramoto.Near.U1CubicBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

lemma Q0_3_axis (A B C σ : ℝ) :
    Q0_3 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) (axisMass A B C σ) =
      σ*cubicWResidual A B C σ := by
  rw [Q0_3_compact,wResidual_dag]
  norm_num [axisMass]
  ring

lemma Q2_3_axis {A B C σ : ℝ} (hr : maR A B C σ ≠ 0) (ht : maT A B C σ ≠ 0) :
    Q2_3 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) (axisMass A B C σ) =
      σ*cubicBResidual A B C σ := by
  rw [Q2_3_compact,bResidual_dag]
  norm_num [axisMass]
  field_simp
  unfold maR maT
  ring

lemma cubic_product_bound {σ q y e : ℝ} (hs : 0 ≤ σ) (hy : |y| ≤ 61/500000)
    (hq : |q| ≤ 1240*|e|+180) :
    (σ*q)*y ≤ σ*(tax (0:ℝ) 0 0+152/1000*|e|)+45/1000*σ := by
  have hprod := mul_le_mul hq hy (abs_nonneg y) (by positivity)
  have h := mul_le_mul_of_nonneg_left ((le_abs_self (q*y)).trans (by simpa [abs_mul] using hprod)) hs
  unfold tax W
  norm_num
  nlinarith only [h,abs_nonneg e,hs]

lemma cubic_product_paid {σ q y e : ℝ} (hs : 0 ≤ σ) (hy : |y| ≤ 61/500000)
    (hq : |q| ≤ 1240*|e|+180) : (σ*q)*y ≤ σ*(152/1000*|e|)+45/1000*σ := by
  simpa [tax,W] using cubic_product_bound hs hy hq

variable {W : Type} [Fintype W] [Nonempty W] {s : Far.St W} (O : OrderedSheets s.θ)
  {A B C σ : ℝ}

/-- Paid now supplies the scalar hypothesis that was left open in Round 2. -/
theorem paid_local_budget (hp : Paid O A B C σ) :
    LocalBudget (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) O.X O.sheets.radianSq := by
  obtain ⟨hq0,hq1,hq2,hq3⟩ := paid_quadratic O hp
  obtain ⟨ha,hb,hc⟩ := cubic_residual_bounds hp.hA hp.hB hp.hC hp.hl hp.hu
  have hh := (cubic_residual_bounds hp.hC hp.hB hp.hA hp.hl hp.hu).1
  have hnn : 0 ≤ O.sheets.radianSq := O.sheets.z_nonneg.trans O.sheets.radianSq_bounds.1
  have hm := axis_mass O hp.toAxis
  obtain ⟨_,_,_,_,hr,ht⟩ := regular hp.hA hp.hB hp.hC hp.hl hp.hu
  intro i y hy
  have hs := hp.hl
  have hs' := hp.hu
  fin_cases i
  · change Q0_2 _ _ _ _+Q0_3 _ _ _ _*y ≤ _
    rw [hm,Q0_3_axis]
    rw [hm] at hq0
    have hmul := mul_le_mul hc hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 4)
    have h' := mul_le_mul_of_nonneg_left ((le_abs_self (cubicWResidual A B C σ*y)).trans (by simpa [abs_mul] using hmul)) hs
    have hy2 : y^2 ≤ (61/500000:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    norm_num
    nlinarith only [hq0,h',hs',hy2,hnn]
  · change Q1_2 _ _ _ _+Q1_3 _ _ _ _*y ≤ _
    rw [hm,Q1_3_axis hp.hA hp.hB hp.hC hp.hl hp.hu]
    have hbound : |(-1240)*(Ultra.W A B C+A/2)+cubicResidual A B C σ| ≤ 1240*|Ultra.W A B C+A/2|+180 := by
      calc
        _ ≤ |(-1240)*(Ultra.W A B C+A/2)|+|cubicResidual A B C σ| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul];norm_num;gcongr
    have h := cubic_product_paid hs hy hbound
    rw [hm] at hq1
    simp only [tax] at hq1
    norm_num
    linarith only [hq1,h,hnn]
  · change Q2_2 _ _ _ _+Q2_3 _ _ _ _*y ≤ _
    rw [hm,Q2_3_axis hr.ne' ht.ne']
    have hmul := mul_le_mul hb hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 30)
    have h' := mul_le_mul_of_nonneg_left ((le_abs_self (cubicBResidual A B C σ*y)).trans (by simpa [abs_mul] using hmul)) hs
    rw [hm] at hq2
    norm_num
    nlinarith only [hq2,h',hnn,hs]
  · change Q3_2 _ _ _ _+Q3_3 _ _ _ _*y ≤ _
    rw [hm,Q3_3_reflect,Q1_3_axis hp.hC hp.hB hp.hA hp.hl hp.hu]
    have hbound : |(-1240)*(Ultra.W C B A+C/2)+cubicResidual C B A σ| ≤ 1240*|Ultra.W C B A+C/2|+180 := by
      calc
        _ ≤ |(-1240)*(Ultra.W C B A+C/2)|+|cubicResidual C B A σ| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul];norm_num;gcongr
    have h := cubic_product_paid hs (y := -y) (by simpa using hy) hbound
    rw [hm] at hq3
    simp only [tax] at hq3
    norm_num
    linarith only [hq3,h,hnn]

theorem paid_majorant_one (hp : Paid O A B C σ) (ht : Kuramoto.Near.Central.Tight O)
    (u : W) :
    (∑ j, (majorant O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ)).price u j*O.X j)-
      mu0*insideBeta O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) u ≤
      154/10*O.sheets.radianSq*power O u-26*fourth O u :=
  majorant_one_of_budget O (assumptions hp.hA hp.hB hp.hC hp.hl hp.hu)
    (tight_massbox O ht) (paid_local_budget O hp) u
end
end Kuramoto.Near.Ultra.AngularData
