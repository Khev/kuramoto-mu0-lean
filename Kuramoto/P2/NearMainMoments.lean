import Kuramoto.P2.NearMainAbsorption
import Kuramoto.P2.NearMainTrial

/-! PROVED: finite weighted centering and moment identities for D.1 and D.3.
Ordered pair sums are used, avoiding a choice of ordering on vertices. -/
namespace Kuramoto.P2.NearMain
open Finset

variable {ι : Type*}

lemma centered_offset_bound {u m h alpha : ℝ} (hu : |u| ≤ h) (hm : |m| ≤ alpha) :
    |u-m| ≤ h+alpha := (abs_sub u m).trans (add_le_add hu hm)

lemma weighted_cauchy (s : Finset ι) (x u : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i*u i)^2 ≤ (∑ i ∈ s, x i)*(∑ i ∈ s, x i*u i^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s hx
    (fun i hi => mul_nonneg (hx i hi) (sq_nonneg _))
  intro i hi
  exact le_of_eq (by ring)

lemma centered_first (s : Finset ι) (x u : ι → ℝ) {m : ℝ}
    (hm : ∑ i ∈ s, x i*u i = m*∑ i ∈ s, x i) :
    ∑ i ∈ s, x i*(u i-m) = 0 := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  nlinarith only [hm]

lemma centered_second (s : Finset ι) (x u : ι → ℝ) {m : ℝ}
    (hm : ∑ i ∈ s, x i*u i = m*∑ i ∈ s, x i) :
    ∑ i ∈ s, x i*(u i-m)^2 =
      (∑ i ∈ s, x i*u i^2)-m^2*(∑ i ∈ s, x i) := by
  have he (i : ι) : x i*(u i-m)^2 = x i*u i^2-2*m*(x i*u i)+m^2*x i := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hm]
  ring

lemma centered_second_le (s : Finset ι) (x u : ι → ℝ) {m : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : ∑ i ∈ s, x i*u i = m*∑ i ∈ s, x i) :
    ∑ i ∈ s, x i*(u i-m)^2 ≤ ∑ i ∈ s, x i*u i^2 := by
  rw [centered_second s x u hm]
  have hmass : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hx
  nlinarith only [mul_nonneg (sq_nonneg m) hmass]

lemma weighted_abs_first (s : Finset ι) (x u : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hm : ∑ i ∈ s, x i ≤ 1) :
    ∑ i ∈ s, x i*|u i| ≤ Real.sqrt (∑ i ∈ s, x i*u i^2) := by
  have hc := weighted_cauchy s x (fun i => |u i|) hx
  simp only [sq_abs] at hc
  have h2 : 0 ≤ ∑ i ∈ s, x i*u i^2 := sum_nonneg fun i hi => mul_nonneg (hx i hi) (sq_nonneg _)
  have hp := mul_nonneg (sub_nonneg.mpr hm) h2
  have hs := Real.sq_sqrt h2
  have hn := Real.sqrt_nonneg (∑ i ∈ s, x i*u i^2)
  nlinarith only [hc, hp, hs, hn]

lemma mean_bound (s : Finset ι) (x u : ι → ℝ) {m alpha beta phi : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (ha : 0 ≤ alpha)
    (hmass : 0 < ∑ i ∈ s, x i)
    (hb : 1-beta ≤ ∑ i ∈ s, x i)
    (hm : ∑ i ∈ s, x i*u i = m*∑ i ∈ s, x i)
    (h2 : ∑ i ∈ s, x i*u i^2 ≤ phi)
    (hphi : phi ≤ alpha^2*(1-beta)) : |m| ≤ alpha := by
  have hc := weighted_cauchy s x u hx
  have hphi' : (∑ i ∈ s, x i*u i^2) ≤ alpha^2*(∑ i ∈ s, x i) := by
    nlinarith only [h2, hphi, mul_nonneg (sq_nonneg alpha) (sub_nonneg.mpr hb)]
  rw [hm] at hc
  have hmul := mul_le_mul_of_nonneg_left hphi' hmass.le
  have hs : m^2 ≤ alpha^2 := by
    nlinarith only [hc, hmul, sq_pos_of_pos hmass]
  exact (sq_le_sq₀ (abs_nonneg m) ha).mp (by simpa only [sq_abs] using hs)

lemma pair_second (s : Finset ι) (x u : ι → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, x a*x b*(u a-u b)^2) =
      2*(∑ a ∈ s, x a)*(∑ a ∈ s, x a*u a^2)-2*(∑ a ∈ s, x a*u a)^2 := by
  have he (a b : ι) : x a*x b*(u a-u b)^2 =
      (x a*u a^2)*x b+x a*(x b*u b^2)-2*(x a*u a)*(x b*u b) := by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp_rw [← mul_sum]
  ring

lemma pair_fourth (s : Finset ι) (x u : ι → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, x a*x b*(u a-u b)^4) =
      2*(∑ a ∈ s, x a)*(∑ a ∈ s, x a*u a^4)+6*(∑ a ∈ s, x a*u a^2)^2-
      8*(∑ a ∈ s, x a*u a)*(∑ a ∈ s, x a*u a^3) := by
  have he (a b : ι) : x a*x b*(u a-u b)^4 =
      (x a*u a^4)*x b+x a*(x b*u b^4)+6*(x a*u a^2)*(x b*u b^2)-
      4*(x a*u a^3)*(x b*u b)-4*(x a*u a)*(x b*u b^3) := by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp_rw [← mul_sum]
  ring

lemma pair_cubic_form (s : Finset ι) (x u : ι → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, x a*x b*(u a^2+u a*u b+u b^2)*(u a-u b)^2) =
      2*(∑ a ∈ s, x a)*(∑ a ∈ s, x a*u a^4)-
      2*(∑ a ∈ s, x a*u a)*(∑ a ∈ s, x a*u a^3) := by
  have he (a b : ι) : x a*x b*(u a^2+u a*u b+u b^2)*(u a-u b)^2 =
      (x a*u a^4)*x b+x a*(x b*u b^4)-
      (x a*u a^3)*(x b*u b)-(x a*u a)*(x b*u b^3) := by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

lemma fourth_moment_le (s : Finset ι) (x u : ι → ℝ) {T : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, |u i| ≤ T) :
    ∑ i ∈ s, x i*u i^4 ≤ T^2*(∑ i ∈ s, x i*u i^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hs : u i^2 ≤ T^2 := sq_le_sq.mpr ((hu i hi).trans (le_abs_self T))
  nlinarith only [mul_nonneg (mul_nonneg (hx i hi) (sq_nonneg (u i))) (sub_nonneg.mpr hs)]

/-- An oriented subset counts at most one orientation of each unordered pair.
This is the interface for the adjacent cuts, including the wraparound cut. -/
lemma oriented_pair_bound (s : Finset ι) (w : ι → ι → ℝ) (x : ι → ℝ)
    (f : ι → ι → ℝ)
    (hdom : ∀ a ∈ s, ∀ b ∈ s, w a b+w b a ≤ x a*x b)
    (hf : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ f a b)
    (hsym : ∀ a b, f a b = f b a) :
    2*(∑ a ∈ s, ∑ b ∈ s, w a b*f a b) ≤
      ∑ a ∈ s, ∑ b ∈ s, x a*x b*f a b := by
  have hs : (∑ a ∈ s, ∑ b ∈ s, w b a*f a b) =
      ∑ a ∈ s, ∑ b ∈ s, w a b*f a b := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [hsym]
  have hd : (∑ a ∈ s, ∑ b ∈ s, (w a b+w b a)*f a b) ≤
      ∑ a ∈ s, ∑ b ∈ s, x a*x b*f a b :=
    sum_le_sum fun a ha => sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_right (hdom a ha b hb) (hf a ha b hb)
  simp_rw [add_mul, sum_add_distrib] at hd
  rw [hs] at hd
  linarith only [hd]

lemma oriented_fourth_le (s : Finset ι) (w : ι → ι → ℝ) (x u : ι → ℝ)
    {T phi V : ℝ} (hx : ∀ a ∈ s, 0 ≤ x a)
    (hu : ∀ a ∈ s, |u a| ≤ T)
    (hdom : ∀ a ∈ s, ∀ b ∈ s, w a b+w b a ≤ x a*x b)
    (hmass : ∑ a ∈ s, x a ≤ 1) (hcenter : ∑ a ∈ s, x a*u a = 0)
    (hsecond : ∑ a ∈ s, x a*u a^2 = V) (hphi : V ≤ phi) :
    (∑ a ∈ s, ∑ b ∈ s, w a b*(u a-u b)^4) ≤ (T^2+3*phi)*V := by
  have hp := oriented_pair_bound s w x (fun a b => (u a-u b)^4) hdom
    (fun _ _ _ _ => by positivity) (fun a b => by ring)
  rw [pair_fourth, hcenter, hsecond] at hp
  have hm4 := fourth_moment_le s x u hx hu
  rw [hsecond] at hm4
  have h4 : 0 ≤ ∑ a ∈ s, x a*u a^4 := sum_nonneg fun a ha => mul_nonneg (hx a ha) (by positivity)
  have hV : 0 ≤ V := by rw [← hsecond]; exact sum_nonneg fun a ha => mul_nonneg (hx a ha) (sq_nonneg _)
  have hm := mul_nonneg (sub_nonneg.mpr hmass) h4
  have hv := mul_nonneg hV (sub_nonneg.mpr hphi)
  nlinarith only [hp, hm4, hm, hv]

lemma oriented_cubic_form_le (s : Finset ι) (w : ι → ι → ℝ) (x u : ι → ℝ)
    {T V : ℝ} (hx : ∀ a ∈ s, 0 ≤ x a)
    (hu : ∀ a ∈ s, |u a| ≤ T)
    (hdom : ∀ a ∈ s, ∀ b ∈ s, w a b+w b a ≤ x a*x b)
    (hmass : ∑ a ∈ s, x a ≤ 1) (hcenter : ∑ a ∈ s, x a*u a = 0)
    (hsecond : ∑ a ∈ s, x a*u a^2 = V) :
    (∑ a ∈ s, ∑ b ∈ s, w a b*(u a^2+u a*u b+u b^2)*(u a-u b)^2) ≤ T^2*V := by
  have hp := oriented_pair_bound s w x
    (fun a b => (u a^2+u a*u b+u b^2)*(u a-u b)^2) hdom
    (fun a _ b _ => mul_nonneg (cubic_form_nonneg _ _) (sq_nonneg _)) (fun a b => by ring)
  have he (a b : ι) : w a b*((u a^2+u a*u b+u b^2)*(u a-u b)^2) =
      w a b*(u a^2+u a*u b+u b^2)*(u a-u b)^2 := by ring
  have he' (a b : ι) : x a*x b*((u a^2+u a*u b+u b^2)*(u a-u b)^2) =
      x a*x b*(u a^2+u a*u b+u b^2)*(u a-u b)^2 := by ring
  simp_rw [he, he'] at hp
  rw [pair_cubic_form, hcenter] at hp
  have hm4 := fourth_moment_le s x u hx hu
  rw [hsecond] at hm4
  have h4 : 0 ≤ ∑ a ∈ s, x a*u a^4 := sum_nonneg fun a ha => mul_nonneg (hx a ha) (by positivity)
  have hm := mul_nonneg (sub_nonneg.mpr hmass) h4
  nlinarith only [hp, hm4, hm]

lemma same_squared_diff_le (s : Finset ι) (x u : ι → ℝ) {M : ℝ}
    (hx : ∀ a ∈ s, 0 ≤ x a) (hM : ∑ a ∈ s, x a ≤ M) :
    (∑ a ∈ s, ∑ b ∈ s, x a*x b*(u a^2-u b^2)^2) ≤
      2*M*(∑ a ∈ s, x a*u a^4) := by
  have hp := pair_second s x (fun a => u a^2)
  simp only [← pow_mul, show 2*2=4 by decide] at hp
  have h4 : 0 ≤ ∑ a ∈ s, x a*u a^4 := sum_nonneg fun a ha => mul_nonneg (hx a ha) (by positivity)
  have hm := mul_nonneg (sub_nonneg.mpr hM) h4
  nlinarith only [hp, hm, sq_nonneg (∑ a ∈ s, x a*u a^2)]

/-- Fourth moments on adjacent edges count the incident mass at each endpoint. -/
lemma incident_fourth_le (s : Finset ι) (w : ι → ι → ℝ) (x u : ι → ℝ) {M : ℝ}
    (hrow : ∀ a ∈ s, (∑ b ∈ s, (w a b+w b a)) ≤ 2*M*x a) :
    (∑ a ∈ s, ∑ b ∈ s, w a b*(u a^4+u b^4)) ≤
      2*M*(∑ a ∈ s, x a*u a^4) := by
  have he : (∑ a ∈ s, ∑ b ∈ s, w a b*(u a^4+u b^4)) =
      ∑ a ∈ s, (∑ b ∈ s, (w a b+w b a))*u a^4 := by
    simp_rw [mul_add, sum_add_distrib]
    rw [sum_comm (f := fun a b => w a b*u b^4)]
    simp only [← sum_add_distrib, ← sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [sum_add_distrib]
    ring
  rw [he, mul_sum]
  apply sum_le_sum
  intro a ha
  have hm := mul_le_mul_of_nonneg_right (hrow a ha) (by positivity : 0 ≤ u a^4)
  nlinarith only [hm]

end Kuramoto.P2.NearMain
