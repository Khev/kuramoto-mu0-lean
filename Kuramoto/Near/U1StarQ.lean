import Kuramoto.Near.Range
namespace Kuramoto.Near.Ultra.Star
open Kuramoto.Mu0
noncomputable section
set_option maxHeartbeats 1000000

def floor : ℝ := 6929077/10000000
def cap : ℝ := 33/125
def ratio : ℝ := (floor-cap)/cap

def qBeta (a s d : ℝ) := 2*ratio*a*s^2*d
def qTorque (a s d : ℝ) := -s/d*(a+a*ratio^2*s^2*d^2+(1-a)*d^4)
def qOwnDist (a s d : ℝ) := (1-a)*(d^2-1)^2+a*ratio^2*s^2*d^2
def qNearDist (a s d : ℝ) := (1-a)*d^4+a*(ratio*s*d-1)^2
def qOppDist (a s d : ℝ) := (1-a)*(d^2+1)^2+a*ratio^2*s^2*d^2
def qFarDist (a s d : ℝ) := (1-a)*d^4+a*(ratio*s*d+1)^2

def qOwn (a s d : ℝ) := qBeta a s d-qTorque a s d*s+qOwnDist a s d*d
def qNear (a s d : ℝ) := qBeta a s d+qTorque a s d*d+qNearDist a s d*s
def qOpp (a s d : ℝ) := qBeta a s d+qTorque a s d*s-qOppDist a s d*d
def qFar (a s d : ℝ) := qBeta a s d-qTorque a s d*d-qFarDist a s d*s

lemma floor_le : floor ≤ mu0 := by
  have h := q_bounds.1.le
  have hp := qStar_spec.1.1
  unfold floor mu0
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

lemma q_nn {a s d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) : 0 ≤ qBeta a s d := by
  unfold qBeta ratio floor cap
  positivity

lemma q_zero {a s d : ℝ} (hd : d ≠ 0) : qNear a s d = 0 ∧ qFar a s d = 0 := by
  unfold qNear qFar qBeta qTorque qNearDist qFarDist
  constructor <;> field_simp <;> ring

lemma q_own_nonneg {a s d : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 0 < d) :
    0 ≤ qOwn a s d := by
  have ht : 0 ≤ -qTorque a s d*s := by
    unfold qTorque
    have : 0 ≤ a+a*ratio^2*s^2*d^2+(1-a)*d^4 := by positivity
    have : 0 ≤ s^2/d*(a+a*ratio^2*s^2*d^2+(1-a)*d^4) := by positivity
    convert this using 1 <;> ring
  have hn : 0 ≤ qOwnDist a s d := by unfold qOwnDist; positivity
  unfold qOwn
  linarith only [q_nn (s:=s) ha hd.le,ht,mul_nonneg hn hd.le]

lemma q_opposite {a s d : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 0 < d)
    (hc : 2*ratio*a*s^2 ≤ (1-a)*(1+d^2)^2) : qOpp a s d ≤ 0 := by
  have hτ : qTorque a s d*s ≤ 0 := by
    have h : 0 ≤ s^2/d*(a+a*ratio^2*s^2*d^2+(1-a)*d^4) := by positivity
    unfold qTorque
    convert (neg_nonpos.mpr h) using 1 <;> ring
  have he : qBeta a s d ≤ qOppDist a s d*d := by
    have h := mul_le_mul_of_nonneg_right hc hd.le
    have hn : 0 ≤ a*ratio^2*s^2*d^2*d := by positivity
    unfold qBeta qOppDist
    nlinarith only [h,hn]
  unfold qOpp
  linarith only [he,hτ]

lemma q_identity {a s d : ℝ} (hd : d ≠ 0) (hu : s^2+d^2=1) :
    cap*qOwn a s d-floor*qBeta a s d =
      -cap*s^2*d*(a*(ratio^2-(s/d)^2)-1) := by
  have hc : floor=cap*(1+ratio) := by norm_num [ratio,floor,cap]
  rw [hc]
  unfold qOwn qBeta qTorque qOwnDist
  field_simp
  linear_combination
    cap*(-a*d^4+a*d^2*ratio^2*s^2+a*d^2-a*s^2+d^4-d^2)*hu

/-- Exact center-star majorants, before any partner error is charged. -/
theorem q_reference {a s d X C : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 0 < d) (hu : s^2+d^2=1)
    (hX : X ≤ cap) (hC : C ≤ cap*d*(a*(ratio^2-(s/d)^2)-1))
    (ho : 2*ratio*a*s^2 ≤ (1-a)*(1+d^2)^2) :
    0 ≤ qOwn a s d ∧ qNear a s d=0 ∧ qFar a s d=0 ∧ qOpp a s d≤0 ∧
    X*max (qOwn a s d) 0-mu0*qBeta a s d ≤ -C*s^2 := by
  have hn := q_own_nonneg (s:=s) ha hb hd
  obtain ⟨hnear,hfar⟩ := q_zero (a:=a) (s:=s) hd.ne'
  refine ⟨hn,hnear,hfar,q_opposite ha hb hd ho,?_⟩
  rw [max_eq_left hn]
  have he := q_identity (a:=a) hd.ne' hu
  have h1 := mul_le_mul_of_nonneg_right hX hn
  have h2 := mul_le_mul_of_nonneg_right floor_le (q_nn (s:=s) ha hd.le)
  have h3 := mul_le_mul_of_nonneg_right hC (sq_nonneg s)
  nlinarith only [he,h1,h2,h3]

/-- A monotone rational test implies both the credit and opposite sign. -/
theorem qworks_sound {a s d R C : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 0 < d) (hu : s^2+d^2=1)
    (hR : 0 ≤ R) (hr : |s/d| ≤ R) (hC : 0 ≤ C)
    (hc : C ≤ cap*(a*(ratio^2-R^2)-1)/(1+R^2))
    (ho : 2*ratio*a*(1-1/(1+R^2)) ≤ (1-a)*(1+1/(1+R^2))^2) :
    C ≤ cap*d*(a*(ratio^2-(s/d)^2)-1) ∧
    2*ratio*a*s^2 ≤ (1-a)*(1+d^2)^2 := by
  have hcap : 0 < cap := by norm_num [cap]
  have hratio : 0 ≤ ratio := by norm_num [ratio,floor,cap]
  have hR2 : 0 < 1+R^2 := by positivity
  have hr2 : (s/d)^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hsmall : 1/(1+R^2) ≤ d^2 := by
    rw [div_pow] at hr2
    have := (div_le_iff₀ (sq_pos_of_pos hd)).mp hr2
    rw [div_le_iff₀ hR2]
    nlinarith only [this,hu]
  have hd1 : d ≤ 1 := by nlinarith only [hu,sq_nonneg s]
  have hd2 : d^2 ≤ d := by nlinarith only [hd.le,hd1]
  have hbr : 0 ≤ a*(ratio^2-R^2)-1 := by
    have h0 := hC.trans hc
    have := (le_div_iff₀ hR2).mp h0
    nlinarith only [this,hcap]
  have hab : a*(ratio^2-R^2)-1 ≤ a*(ratio^2-(s/d)^2)-1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hr2 ha]
  constructor
  · calc
      C ≤ cap*(a*(ratio^2-R^2)-1)/(1+R^2) := hc
      _ = cap*(1/(1+R^2))*(a*(ratio^2-R^2)-1) := by ring
      _ ≤ cap*d^2*(a*(ratio^2-R^2)-1) := by gcongr
      _ ≤ cap*d*(a*(ratio^2-(s/d)^2)-1) := by gcongr
  · have hl : 2*ratio*a*s^2 ≤ 2*ratio*a*(1-1/(1+R^2)) := by
      have : s^2 ≤ 1-1/(1+R^2) := by linarith only [hu,hsmall]
      gcongr
    apply hl.trans (ho.trans ?_)
    have hb0 : 0 ≤ 1-a := sub_nonneg.mpr hb
    apply mul_le_mul_of_nonneg_left _ hb0
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hsmall]
end
end Kuramoto.Near.Ultra.Star
