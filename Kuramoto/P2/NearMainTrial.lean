import Kuramoto.P2.Trial
import Kuramoto.P2.NearMainTrig

/-! PROVED: analytic pair estimates of Appendix D.3. -/
namespace Kuramoto.P2.NearMain
set_option maxHeartbeats 800000

lemma cubic_form_nonneg (a b : ℝ) : 0 ≤ a^2+a*b+b^2 := by
  nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]

lemma cubic_form_le {a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) :
    a^2+a*b+b^2 ≤ 3*T^2 := by
  have ha2 : a^2 ≤ T^2 := sq_le_sq.mpr (ha.trans (le_abs_self T))
  have hb2 : b^2 ≤ T^2 := sq_le_sq.mpr (hb.trans (le_abs_self T))
  nlinarith [sq_nonneg (a-b)]

lemma multiplier_factor_bounds {a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hT : 2*T^2 ≤ 1) : 0 ≤ 1-2/3*(a^2+a*b+b^2) ∧
      1-2/3*(a^2+a*b+b^2) ≤ 1 := by
  have hc := cubic_form_nonneg a b
  have hu := cubic_form_le ha hb
  constructor <;> linarith only [hc, hu, hT]

lemma multiplier_lipschitz {a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hT : 2*T^2 ≤ 1) : |torqueMultiplier a-torqueMultiplier b| ≤ |a-b| := by
  rw [torqueMultiplier_sub, abs_mul,
    abs_of_nonneg (multiplier_factor_bounds ha hb hT).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (multiplier_factor_bounds ha hb hT).2

lemma multiplier_abs_le {a T : ℝ} (ha : |a| ≤ T) (hT : 2*T^2 ≤ 1) :
    |torqueMultiplier a| ≤ |a| := by
  have hT0 : 0 ≤ T := (abs_nonneg a).trans ha
  simpa only [torqueMultiplier, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, sub_zero] using
    multiplier_lipschitz ha (by simpa using hT0 : |(0:ℝ)| ≤ T) hT

lemma multiplier_sin_bounds {a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hT : 2*T^2 ≤ 1) (hv : |a-b| ≤ 1) :
    0 ≤ (torqueMultiplier a-torqueMultiplier b)*Real.sin (a-b) ∧
      (torqueMultiplier a-torqueMultiplier b)*Real.sin (a-b) ≤ (a-b)^2 := by
  obtain ⟨h0, h1⟩ := multiplier_factor_bounds ha hb hT
  obtain ⟨hv0, hv1, _⟩ := mul_sin_bounds hv
  rw [torqueMultiplier_sub]
  constructor
  · nlinarith only [mul_nonneg h0 hv0]
  · have hm := mul_nonneg hv0 (sub_nonneg.mpr h1)
    nlinarith only [hm, hv1]

noncomputable def adjacentRemainder (a b : ℝ) : ℝ :=
  4*((1-a^2-b^2)*Real.sin (a-b)-
    (torqueMultiplier a-torqueMultiplier b)*Real.cos (a-b))

lemma adjacent_remainder_identity (a b : ℝ) :
    adjacentRemainder a b = 4*(
      (Real.sin (a-b)-(a-b)*Real.cos (a-b)-(a-b)^3/3)+
      ((a-b)^2/3)*((a-b)-Real.sin (a-b))-
      (2*(a^2+a*b+b^2)/3)*(Real.sin (a-b)-(a-b)*Real.cos (a-b))) := by
  unfold adjacentRemainder torqueMultiplier
  ring

lemma adjacent_remainder_bound (a b : ℝ) :
    |adjacentRemainder a b| ≤ 16/45*|a-b|^5+
      8/9*(a^2+a*b+b^2)*|a-b|^3 := by
  let v := a-b
  let C := a^2+a*b+b^2
  have hC : 0 ≤ C := cubic_form_nonneg a b
  have hC' : 0 ≤ 2*C/3 := by positivity
  have hv2 : 0 ≤ v^2/3 := by positivity
  rw [adjacent_remainder_identity, abs_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
  change 4 * |(Real.sin v-v*Real.cos v-v^3/3)+
    (v^2/3)*(v-Real.sin v)-(2*C/3)*(Real.sin v-v*Real.cos v)| ≤ _
  calc
    _ ≤ 4*(|Real.sin v-v*Real.cos v-v^3/3|+
        (v^2/3)*|v-Real.sin v|+(2*C/3)*|Real.sin v-v*Real.cos v|) := by
      have ht1 := abs_sub ((Real.sin v-v*Real.cos v-v^3/3)+(v^2/3)*(v-Real.sin v))
        ((2*C/3)*(Real.sin v-v*Real.cos v))
      have ht2 := abs_add_le (Real.sin v-v*Real.cos v-v^3/3) ((v^2/3)*(v-Real.sin v))
      have ht : |(Real.sin v-v*Real.cos v-v^3/3)+
          (v^2/3)*(v-Real.sin v)-(2*C/3)*(Real.sin v-v*Real.cos v)| ≤
          |Real.sin v-v*Real.cos v-v^3/3|+|(v^2/3)*(v-Real.sin v)|+
          |(2*C/3)*(Real.sin v-v*Real.cos v)| := by linarith only [ht1, ht2]
      simpa only [abs_mul, abs_of_nonneg hv2, abs_of_nonneg hC'] using
        mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)
    _ ≤ 4*(|v|^5/30+(v^2/3)*(|v|^3/6)+(2*C/3)*(|v|^3/3)) := by
      gcongr
      · exact abs_sin_virial_remainder v
      · exact abs_sin_sub_linear v
      · exact abs_sin_virial v
    _ = _ := by dsimp [v, C]; rw [← sq_abs (a-b)]; ring

/-- Interval form used when summing the remainder. -/
lemma adjacent_remainder_interval {a b D : ℝ} (hv : |a-b| ≤ D) :
    |adjacentRemainder a b| ≤
      D*(16/45*(a-b)^4+8/9*(a^2+a*b+b^2)*(a-b)^2) := by
  have hC := cubic_form_nonneg a b
  calc
    _ ≤ 16/45*|a-b|^5+8/9*(a^2+a*b+b^2)*|a-b|^3 := adjacent_remainder_bound a b
    _ = |a-b| * (16/45*(a-b)^4+8/9*(a^2+a*b+b^2)*(a-b)^2) := by
      rw [show (a-b)^4 = ((a-b)^2)^2 by ring, ← sq_abs (a-b)]; ring
    _ ≤ _ := by gcongr

lemma same_trial_upper {k a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) :
    Complex.normSq (trial k a-trial k b) ≤
      (k^2+4*(ell k)^2*T^2)*(a-b)^2 := by
  have hab : |a+b| ≤ 2*T := (abs_add_le a b).trans (by linarith)
  have hs : (a+b)^2 ≤ (2*T)^2 := sq_le_sq.mpr (hab.trans (le_abs_self _))
  rw [same_trial_normSq]
  nlinarith only [mul_nonneg (sq_nonneg (ell k)) (sub_nonneg.mpr hs) |>
    mul_nonneg (sq_nonneg (a-b))]

/-- The lower bound used before reversing the sign of opposite edges. -/
lemma opposite_trial_lower {k a b D : ℝ} (hk : ell k ≤ 0)
    (hab : a^2+b^2 ≤ D^2/2) :
    4+2*ell k*D^2 ≤ Complex.normSq (trial k a+trial k b) := by
  rw [opposite_trial_normSq]
  have hm := mul_nonneg (neg_nonneg.mpr hk) (sub_nonneg.mpr hab)
  nlinarith only [hm, sq_nonneg (ell k*(a^2+b^2)),
    mul_nonneg (sq_nonneg k) (sq_nonneg (a+b))]

lemma opposite_cos_trial_lower {k a b D : ℝ}
    (hD : D^2 ≤ 2) (hk : ell k ≤ 0) (hab : a^2+b^2 ≤ D^2/2)
    (hv : (a-b)^2 ≤ D^2) (hpos : 0 ≤ 4+2*ell k*D^2) :
    4-(2-2*ell k)*D^2 ≤
      Real.cos (a-b)*Complex.normSq (trial k a+trial k b) := by
  have hcos : 1-D^2/2 ≤ Real.cos (a-b) := by
    linarith only [cos_lower_two (a-b), hv]
  have hlo := opposite_trial_lower hk hab
  have hp : 0 ≤ 1-D^2/2 := by linarith only [hD]
  have hm := mul_le_mul hcos hlo hpos (hp.trans hcos)
  have he : (1-D^2/2)*(4+2*ell k*D^2) =
      4-(2-2*ell k)*D^2-ell k*D^4 := by ring
  rw [he] at hm
  nlinarith only [hm, mul_nonpos_of_nonpos_of_nonneg hk (by positivity : 0 ≤ D^4)]

lemma adjacent_cost_identity (k a b : ℝ) :
    2*Real.sin (a-b)*Complex.normSq (trial k a-Complex.I*trial k b) =
      4*(torqueMultiplier a-torqueMultiplier b)*Real.cos (a-b)+adjacentRemainder a b-
      4*k*(a-b)*Real.sin (a-b)+4*ell k*k*a*b*(a-b)*Real.sin (a-b)+
      2*(ell k)^2*(a^4+b^4)*Real.sin (a-b) := by
  rw [adjacent_trial_normSq]
  unfold adjacentRemainder
  ring

lemma adjacent_linear_sin {k v : ℝ} (hk : 0 ≤ k) (hv : |v| ≤ 1) :
    -4*k*v*Real.sin v ≤ -4*k*v^2+2*k/3*v^4 := by
  have hl := (mul_sin_bounds hv).2.2
  nlinarith only [mul_nonneg hk (sub_nonneg.mpr hl)]

lemma adjacent_cubic_sin {k a b : ℝ} (hk : 0 ≤ k) (hv : |a-b| ≤ 1) :
    4*ell k*k*a*b*(a-b)*Real.sin (a-b) ≤ -(ell k)*k*(a-b)^4 := by
  have he : ell k ≤ 0 := by unfold ell; nlinarith only [sq_nonneg k]
  obtain ⟨h0, h1, _⟩ := mul_sin_bounds hv
  have hab : 0 ≤ a*b+(a-b)^2/4 := by nlinarith only [sq_nonneg (a+b)]
  have hprod := add_nonneg (mul_nonneg hab h0)
    (mul_nonneg (by positivity : 0 ≤ (a-b)^2/4) (sub_nonneg.mpr h1))
  have hmult := mul_nonneg (mul_nonneg (neg_nonneg.mpr he) hk) hprod
  nlinarith only [hmult]

lemma adjacent_quartic_sin {k a b D : ℝ} (hv : |a-b| ≤ D) :
    2*(ell k)^2*(a^4+b^4)*Real.sin (a-b) ≤ 2*(ell k)^2*D*(a^4+b^4) := by
  have hs : Real.sin (a-b) ≤ D := (le_abs_self _).trans (Real.abs_sin_le_abs.trans hv)
  have hm := mul_nonneg (by positivity : 0 ≤ 2*(ell k)^2*(a^4+b^4))
    (sub_nonneg.mpr hs)
  nlinarith only [hm]

lemma same_cos_trial_upper (k a b : ℝ) :
    Real.cos (a-b)*Complex.normSq (trial k a-trial k b) ≤
      k^2*(a-b)^2+(ell k)^2*(a^2-b^2)^2 := by
  have hm := mul_nonneg (Complex.normSq_nonneg (trial k a-trial k b))
    (sub_nonneg.mpr (Real.cos_le_one (a-b)))
  rw [same_trial_normSq] at hm ⊢
  nlinarith only [hm]

end Kuramoto.P2.NearMain
