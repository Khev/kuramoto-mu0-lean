import Kuramoto.Near.U1StarQ
import Kuramoto.Kernel.Bernstein
namespace Kuramoto.Near.Ultra.Star
noncomputable section
set_option maxHeartbeats 1000000

def dBeta (da db s d : ℝ) := (d^2*db+s^2*da)/(s+d)
def dTorque (da db s d : ℝ) := (d*db-s*da)/(s+d)
def dOwn (da db dj s d : ℝ) := dBeta da db s d-dTorque da db s d*s+dj*d
def dNear (da db dn s d : ℝ) := dBeta da db s d+dTorque da db s d*d+dn*s
def dOpp (da db s d : ℝ) := dBeta da db s d+dTorque da db s d*s-db*d
def dFar (da db s d : ℝ) := dBeta da db s d-dTorque da db s d*d-da*s
def multiplier (s d : ℝ) := (1+s/d)/d

def dU (da db dj k : ℝ) := cap*(db+dj)-floor*db+2*k*db
def dV (da db dj dn k : ℝ) := cap*(dj-db)+k*(dn-da)
def dW (da db dn k C : ℝ) := (2*cap-floor)*da+2*C+k*(da+dn)
def dPoly (da db dj dn k C r : ℝ) :=
  dU da db dj k+dV da db dj dn k*r+dW da db dn k C*r^2

lemma d_zero {da db s d : ℝ} (h : s+d ≠ 0) :
    dOpp da db s d=0 ∧ dFar da db s d=0 := by
  unfold dOpp dFar dBeta dTorque
  constructor <;> field_simp <;> ring

lemma d_nonneg {da db s d : ℝ} (ha : 0 ≤ da) (hb : 0 ≤ db) (hs : 0 ≤ s) (hd : 0 < d) :
    0 ≤ dBeta da db s d := by unfold dBeta; positivity

lemma d_own_identity {da db dj s d : ℝ} (hd : d ≠ 0) (h : s+d ≠ 0) :
    multiplier s d*dOwn da db dj s d =
      (1-s/d)*db+2*(s/d)^2*da+(1+s/d)*dj := by
  unfold multiplier dOwn dBeta dTorque
  field_simp
  ring

lemma d_near_identity {da db dn s d : ℝ} (hd : d ≠ 0) (h : s+d ≠ 0) :
    multiplier s d*dNear da db dn s d =
      2*db-(s/d)*(1-s/d)*da+(s/d)*(1+s/d)*dn := by
  unfold multiplier dNear dBeta dTorque
  field_simp
  ring

lemma d_beta_identity {da db s d : ℝ} (hd : d ≠ 0) (h : s+d ≠ 0) :
    multiplier s d*dBeta da db s d=db+(s/d)^2*da := by
  unfold multiplier dBeta
  field_simp
  ring

lemma d_polynomial_identity {da db dj dn s d k C : ℝ} (hd : d ≠ 0) (h : s+d ≠ 0) :
    multiplier s d*(cap*dOwn da db dj s d+k*dNear da db dn s d-floor*dBeta da db s d)+
      2*C*(s/d)^2 = dPoly da db dj dn k C (s/d) := by
  rw [mul_sub,mul_add,mul_left_comm (multiplier s d) cap,
    mul_left_comm (multiplier s d) k,mul_left_comm (multiplier s d) floor,
    d_own_identity hd h,d_near_identity hd h,d_beta_identity hd h]
  unfold dPoly dU dV dW
  ring

lemma d_own_nonneg {da db dj s d : ℝ} (ha : 0 ≤ da) (hb : 0 ≤ db) (hj : 0 ≤ dj)
    (hs : 0 ≤ s) (hd : 0 < d) (hsd : s ≤ d) : 0 ≤ dOwn da db dj s d := by
  have hm : 0 < multiplier s d := by unfold multiplier; positivity
  have hn : 0 ≤ multiplier s d*dOwn da db dj s d := by
    rw [d_own_identity hd.ne' (by positivity)]
    have h1 : 0 ≤ 1-s/d := by rw [sub_nonneg,div_le_one hd]; exact hsd
    positivity
  exact nonneg_of_mul_nonneg_right hn hm

/-- Both near-sheet endpoints are necessary, because its kernel may have either sign. -/
theorem d_reference {da db dj dn s d X Y C : ℝ}
    (ha : 0 ≤ da) (hb : 0 ≤ db) (hj : 0 ≤ dj)
    (hs : 0 ≤ s) (hd : 0 < d) (hu : s^2+d^2=1) (hsd : s ≤ d)
    (hX : X ≤ cap) (hY : 0 ≤ Y) (hY' : Y ≤ cap) (hC : 0 ≤ C)
    (h0 : dPoly da db dj dn 0 C (s/d) ≤ 0)
    (h1 : dPoly da db dj dn cap C (s/d) ≤ 0) :
    0 ≤ dOwn da db dj s d ∧ dOpp da db s d=0 ∧ dFar da db s d=0 ∧
    X*max (dOwn da db dj s d) 0+Y*max (dNear da db dn s d) 0-
      mu0*dBeta da db s d ≤ -C*s^2 := by
  have hm : 0 < multiplier s d := by unfold multiplier; positivity
  have hh : s+d ≠ 0 := ne_of_gt (by positivity)
  have hn := d_own_nonneg ha hb hj hs hd hsd
  obtain ⟨hop,hfar⟩ := d_zero (da:=da) (db:=db) hh
  refine ⟨hn,hop,hfar,?_⟩
  have he (k : ℝ) := d_polynomial_identity (da:=da) (db:=db) (dj:=dj) (dn:=dn) (C:=C) (k:=k) hd.ne' hh
  have hb0 := d_nonneg ha hb hs hd
  have hd1 : d ≤ 1 := by nlinarith only [hu,sq_nonneg s]
  have hr1 : s/d ≤ 1 := (div_le_one hd).mpr hsd
  have hr0 : 0 ≤ s/d := div_nonneg hs hd.le
  have hpay : multiplier s d*(C*s^2) ≤ 2*C*(s/d)^2 := by
    have hd2 : (1+s/d)*d ≤ 2 := by
      calc
        _ ≤ 2*d := by gcongr; linarith
        _ ≤ 2 := by linarith
    have hp := mul_le_mul_of_nonneg_right hd2 (mul_nonneg hC (sq_nonneg (s/d)))
    convert hp using 1 <;> (try unfold multiplier) <;> field_simp <;> ring
  have hμ := mul_le_mul_of_nonneg_right floor_le hb0
  have hx := mul_le_mul_of_nonneg_right hX hn
  rw [max_eq_left hn]
  by_cases hnear : 0 ≤ dNear da db dn s d
  · rw [max_eq_left hnear]
    have hy := mul_le_mul_of_nonneg_right hY' hnear
    have hp := he cap
    have ht : cap*dOwn da db dj s d+cap*dNear da db dn s d-floor*dBeta da db s d ≤ -C*s^2 := by
      apply (mul_le_mul_iff_right₀ hm).mp
      nlinarith only [hp,h1,hpay]
    linarith only [hx,hy,hμ,ht]
  · rw [max_eq_right (le_of_not_ge hnear),mul_zero,add_zero]
    have hp := he 0
    have ht : cap*dOwn da db dj s d-floor*dBeta da db s d ≤ -C*s^2 := by
      apply (mul_le_mul_iff_right₀ hm).mp
      nlinarith only [hp,h0,hpay]
    linarith only [hx,hμ,ht]

/-- Degree-two Bernstein control points on an arbitrary closed interval. -/
theorem quadratic_le {U V W l h r : ℝ} (hl : l ≤ r) (hr : r ≤ h) (hlh : l < h)
    (h0 : U+V*l+W*l^2 ≤ 0) (h1 : U+V*(l+h)/2+W*l*h ≤ 0)
    (h2 : U+V*h+W*h^2 ≤ 0) : U+V*r+W*r^2 ≤ 0 := by
  let t := (r-l)/(h-l)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hlh).le
    · rw [div_le_one (sub_pos.mpr hlh)]; linarith
  have hweights : 0 ≤ (1-t)^2 ∧ 0 ≤ 2*t*(1-t) ∧ 0 ≤ t^2 := by
    refine ⟨sq_nonneg _,?_,sq_nonneg _⟩
    exact mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  have he : U+V*r+W*r^2 =
      (U+V*l+W*l^2)*(1-t)^2+
      (U+V*(l+h)/2+W*l*h)*(2*t*(1-t))+(U+V*h+W*h^2)*t^2 := by
    dsimp [t]
    field_simp
    ring
  rw [he]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 hweights.1)
    (mul_nonpos_of_nonpos_of_nonneg h1 hweights.2.1))
    (mul_nonpos_of_nonpos_of_nonneg h2 hweights.2.2)
end
end Kuramoto.Near.Ultra.Star
