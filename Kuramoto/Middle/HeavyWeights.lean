import Kuramoto.Middle.Minorants
/-! PROVED. The five checked subintervals define actual heavy multiplier fields. -/
namespace Kuramoto.Middle.Heavy
open Kuramoto.Near Mu0
noncomputable section
set_option maxHeartbeats 1000000

def localAt (p : Minorant) (x : ℝ) := (x-(p.lo:ℝ))/((p.hi:ℝ)-p.lo)
def value (p : Minorant) (x : ℝ) := x^2*poly p.y (localAt p x)

lemma value_bound {p : Minorant} {yt gt : Kernel.Bernstein.SignTree}
    (he : good p yt gt = true) (hm : Matches p) {x : ℝ}
    (hp : (p.lo:ℝ) < p.hi) (hl : (p.lo:ℝ) ≤ x) (hh : x ≤ p.hi) :
    0 ≤ value p x ∧ value p x ≤ qAt x := by
  have hd := sub_pos.mpr hp
  have ht : localAt p x ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hx : location p (localAt p x) = x := by
    unfold location localAt
    field_simp [ne_of_gt hd]
    <;> ring
  have h := bound he hm ht
  rw [hx] at h
  exact h

def raw25 (x : ℝ) : ℝ :=
  if x ≤ 6/100 then value first0 x else
  if x ≤ 18/100 then value first1 x else
  if x ≤ 4/10 then value first2 x else
  if x ≤ 65/100 then value first3 x else value first4 x

def raw (x : ℝ) : ℝ :=
  if x ≤ 6/100 then value standard0 x else
  if x ≤ 18/100 then value standard1 x else
  if x ≤ 4/10 then value standard2 x else
  if x ≤ 65/100 then value standard3 x else value standard4 x

lemma raw25_bound {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ 829/1000) :
    0 ≤ raw25 x ∧ raw25 x ≤ qAt x := by
  unfold raw25
  split_ifs with h0 h1 h2 h3
  · apply value_bound first0_check first0_matches <;> norm_num [first0] <;> linarith
  · apply value_bound first1_check first1_matches <;> norm_num [first1] <;> linarith
  · apply value_bound first2_check first2_matches <;> norm_num [first2] <;> linarith
  · apply value_bound first3_check first3_matches <;> norm_num [first3] <;> linarith
  · apply value_bound first4_check first4_matches <;> norm_num [first4] <;> linarith

lemma raw_bound {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ 829/1000) :
    0 ≤ raw x ∧ raw x ≤ qAt x := by
  unfold raw
  split_ifs with h0 h1 h2 h3
  · apply value_bound standard0_check standard0_matches <;> norm_num [standard0] <;> linarith
  · apply value_bound standard1_check standard1_matches <;> norm_num [standard1] <;> linarith
  · apply value_bound standard2_check standard2_matches <;> norm_num [standard2] <;> linarith
  · apply value_bound standard3_check standard3_matches <;> norm_num [standard3] <;> linarith
  · apply value_bound standard4_check standard4_matches <;> norm_num [standard4] <;> linarith

lemma qAt_abs (x : ℝ) : qAt |x| = qAt x := by simp [qAt,chartC,chartD,sq_abs]

def multiplier (first : Bool) (x : ℝ) := if first then raw25 |x| else raw |x|
lemma multiplier_bound (first : Bool) {x : ℝ} (hx : |x| ≤ 829/1000) :
    0 ≤ multiplier first x ∧ multiplier first x ≤ qAt x := by
  have h1 := raw25_bound (abs_nonneg x) hx
  have h2 := raw_bound (abs_nonneg x) hx
  rw [qAt_abs] at h1 h2
  cases first
  · simpa only [multiplier, Bool.false_eq_true, ite_false] using h2
  · simpa only [multiplier, ite_true] using h1

variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ}
lemma chart_qAt (P : FullSheets θ) (v : V) : qAt (chart (P.u v)) = P.q v := by
  exact ((chart_q (t:=P.u v) (P.abs_u v)).symm.trans (P.q_eq v).symm)

def field (P : FullSheets θ) (first : Bool) (v : V) := multiplier first (chart (P.u v))

/-- Both H25 and the standard H31/H38/H106/CAPS multipliers have the required mean. -/
theorem field_bounds (P : FullSheets θ) (first : Bool) {H : ℝ}
    (hH : 0 < H) (hz : P.z ≤ H^2) :
    (∀ v, 0 ≤ field P first v/H^2) ∧ avg (fun v => field P first v/H^2) ≤ 1 := by
  apply mean_le_one P hH hz (field P first)
  intro v
  have he := multiplier_bound first (chart_bound (P.abs_u v)).le
  rw [chart_qAt] at he
  exact he
end
end Kuramoto.Middle.Heavy
