import Kuramoto.Near.MassCore
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}

/-- At the actual small-width seam the RMS is at most 2·10^-8.
    The outer threshold remains 60/500000. -/
def credit (t : ℝ) := if |t| ≤ 1/10 then (5/100:ℝ) else 3/1000
def coeff (t : ℝ) := if |t| ≤ 1/10 then (200:ℝ) else 600
def Stars (O : OrderedSheets s.θ) (f : Test V) :=
  ∀ i, 60/500000 < |O.offset i| → ∃ r : Fin 4 → ℝ,
    (∀ j, 0 ≤ r j) ∧
    (∑ j, r j*O.X j) ≤ mu0*f.β i-credit (O.offset i)*(O.offset i)^2 ∧
    ∀ k, |O.offset k| ≤ |O.offset i| → f.K s i k ≤ r (O.label k) +
      coeff (O.offset i)*|O.offset i| *|O.offset k|+6000*(O.offset k)^2

lemma coeff_nn (t : ℝ) : 0 ≤ coeff t := by unfold coeff;split <;> norm_num

lemma rms (O : OrderedSheets θ) (hh : O.sheets.width ≤ 1/10^8) :
    O.sheets.radianSq ≤ (2/10^8)^2 ∧ avg (fun i => |O.offset i|) ≤ 2/10^8 := by
  have h := O.sheets.radianSq_bounds.2
  rw [← O.sheets.width_sq,← mul_pow] at h
  have he : O.sheets.radianSq ≤ (2/10^8)^2 := by
    apply h.trans
    apply pow_le_pow_left₀ (by have := O.sheets.width_nonneg;positivity)
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le O.sheets.width_nonneg]
  have ht := cauchy3 (f:=fun i => |O.offset i|) (u:=fun _ => 1) (v:=fun i => O.offset i^2)
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp)
  rw [avg_const,one_mul,raw_eq] at ht
  exact ⟨he,le_of_sq_le_sq (ht.trans he) (by norm_num)⟩

lemma pay_error {t : ℝ} (ht : 60/500000 < |t|) :
    coeff t*|t| *(2/10^8)+6000*(2/10^8)^2 ≤ credit t*t^2-3/3600*t^2 := by
  unfold coeff credit; rw [← sq_abs t]
  split <;> nlinarith

omit [Nonempty V] in
lemma sheet_avg (O : OrderedSheets θ) (r : Fin 4 → ℝ) :
    avg (fun k => r (O.label k)) = ∑ j, r j*O.X j := by
  simp_rw [O.mass_indicator,← avg_mul]; rw [← avg_sum];simp [mul_ite]

lemma star_bound (O : OrderedSheets s.θ) (hh : O.sheets.width ≤ 1/10^8)
    {f : Test V} (fs : Stars O f) :
    starPay O f 60 ≤ -(3/3600)*Z O 60 := by
  unfold starPay Z out pairAvg
  rw [sub_le_iff_le_add,← avg_mul,← avg_mul,← avg_add]
  apply avg_mono; intro i
  by_cases h : |O.offset i| ≤ 60/500000
  · simp [share,maskO,h,avg_const]
  have ht := lt_of_not_ge h
  obtain ⟨r,hr,he,hk⟩ := fs i ht
  have hl (k) : share 60 (O.offset i) (O.offset k)*max (f.K s i k) 0 ≤
      r (O.label k)+coeff (O.offset i)*|O.offset i| *|O.offset k|+6000*O.offset k^2 := by
    have hb : 0 ≤ r (O.label k)+coeff (O.offset i)*|O.offset i| *|O.offset k|+6000*O.offset k^2 := by
      have := hr (O.label k);have := coeff_nn (O.offset i); positivity
    rcases le_or_gt |O.offset k| |O.offset i| with h1|h1
    · refine le_trans (mul_le_of_le_one_left (le_max_right _ _) ?_) (max_le (hk k h1) hb)
      unfold share maskO earlier;split_ifs <;> norm_num
    · simpa [share,maskO,h,earlier,h1,not_lt_of_ge h1.le] using hb
  have hu := avg_mono hl
  rw [avg_add,avg_add,sheet_avg,avg_mul,avg_mul,raw_eq] at hu
  obtain ⟨ha,hb⟩ := rms O hh
  have hx := mul_le_mul_of_nonneg_left hb (mul_nonneg (coeff_nn (O.offset i)) (abs_nonneg (O.offset i)))
  simp only [maskO,ite_eq_right h,rad]
  linarith only [hu,he,ha,hx,pay_error ht]
end
end Kuramoto.Near.Ultra
