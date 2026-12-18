import Kuramoto.P2.OrderAlgebra

open Finset
namespace Kuramoto.P2.Caps
variable {V : Type} [Fintype V]

noncomputable def avg (x f : V → ℝ) : ℝ := ∑ u, x u * f u

lemma avg_add (x f g : V → ℝ) : avg x (fun u => f u + g u) = avg x f + avg x g := by
  simp [avg, mul_add, sum_add_distrib]
lemma avg_sub (x f g : V → ℝ) : avg x (fun u => f u - g u) = avg x f - avg x g := by
  simp [avg, mul_sub, sum_sub_distrib]
lemma avg_mul (x f : V → ℝ) (a : ℝ) : avg x (fun u => a * f u) = a * avg x f := by
  unfold avg; rw [mul_sum]; apply sum_congr rfl; intros; ring
lemma avg_mul_right (x f : V → ℝ) (a : ℝ) : avg x (fun u => f u * a) = avg x f * a := by
  unfold avg; rw [sum_mul]; apply sum_congr rfl; intros; ring
lemma avg_div (x f : V → ℝ) (a : ℝ) : avg x (fun u => f u / a) = avg x f / a := by
  simp only [div_eq_mul_inv, avg_mul_right]
lemma avg_const (x : V → ℝ) (a : ℝ) : avg x (fun _ => a) = a * ∑ u, x u := by
  unfold avg; rw [← sum_mul]; ring
lemma avg_nonneg {x f : V → ℝ} (hx : ∀ u, 0 ≤ x u) (hf : ∀ u, 0 ≤ f u) :
    0 ≤ avg x f := sum_nonneg fun u _ => mul_nonneg (hx u) (hf u)
lemma avg_mono {x f g : V → ℝ} (hx : ∀ u, 0 ≤ x u) (h : ∀ u, f u ≤ g u) :
    avg x f ≤ avg x g := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (hx u)

/-- Weighted Cauchy--Schwarz, including zero weights and zero total mass. -/
lemma weighted_cs {x : V → ℝ} (hx : ∀ u, 0 ≤ x u) (f : V → ℝ) :
    (avg x f) ^ 2 ≤ (∑ u, x u) * avg x (fun u => f u ^ 2) := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun u _ => hx u) (fun u _ => mul_nonneg (hx u) (sq_nonneg _))
    (fun u _ => by nlinarith only [sq_nonneg (x u), sq_nonneg (f u)])

/-- Scalar data in a gauge where the first order parameter is nonnegative real.
The graph bridge proves these hypotheses from equilibrium and stability. -/
structure Model (V : Type) [Fintype V] where
  x : V → ℝ
  c : V → ℝ
  s : V → ℝ
  P : V → V → ℝ
  r : ℝ
  xpos : ∀ u, 0 < x u
  mass : ∑ u, x u = 1
  unit : ∀ u, c u ^ 2 + s u ^ 2 = 1
  Psymm : ∀ u v, P u v = P v u
  Pnonneg : ∀ u v, 0 ≤ P u v
  Ple : ∀ u v, P u v ≤ 1
  rnonneg : 0 ≤ r
  mean_c : avg x c = r
  mean_s : avg x s = 0
  torque : ∀ u, avg x (fun v => P u v * (c u * s v - s u * c v)) = 0
  diag : ∀ u, 0 ≤ avg x (fun v => P u v * (c u * c v + s u * s v))
  test : 0 ≤ avg x (fun u => avg x (fun v => P u v *
    ((c u * c v + s u * s v) - (c u * c v + s u * s v) ^ 2)))

namespace Model
variable (m : Model V)
noncomputable def dot (u v : V) := m.c u * m.c v + m.s u * m.s v
noncomputable def cross (u v : V) := m.c u * m.s v - m.s u * m.c v
noncomputable def missing (u v : V) := m.x v * (1 - m.P u v)
noncomputable def q (u : V) := ∑ v, m.missing u v
noncomputable def row (u : V) := avg (m.missing u) (fun v => |m.dot u v|)
noncomputable def C2 := avg m.x (fun u => m.c u ^ 2 - m.s u ^ 2)
noncomputable def S2 := avg m.x (fun u => 2 * m.c u * m.s u)

lemma xnonneg (u : V) : 0 ≤ m.x u := (m.xpos u).le
lemma missing_nonneg (u v : V) : 0 ≤ m.missing u v :=
  mul_nonneg (m.xnonneg v) (sub_nonneg.mpr (m.Ple u v))
lemma dot_cross (u v : V) : m.dot u v ^ 2 + m.cross u v ^ 2 = 1 := by
  dsimp [dot, cross]
  nlinarith only [m.unit u, m.unit v,
    mul_nonneg (sq_nonneg (m.c u)) (sq_nonneg (m.c v))]

lemma mean_dot (u : V) : avg m.x (m.dot u) = m.c u * m.r := by
  change avg m.x (fun v => m.c u * m.c v + m.s u * m.s v) = _
  rw [avg_add, avg_mul, avg_mul, m.mean_c, m.mean_s]; ring
lemma mean_cross (u : V) : avg m.x (m.cross u) = -m.s u * m.r := by
  change avg m.x (fun v => m.c u * m.s v - m.s u * m.c v) = _
  rw [avg_sub, avg_mul, avg_mul, m.mean_c, m.mean_s]; ring
lemma missing_cross (u : V) : avg (m.missing u) (m.cross u) = -m.s u * m.r := by
  have he : avg (m.missing u) (m.cross u) = avg m.x (m.cross u) -
      avg m.x (fun v => m.P u v * m.cross u v) := by
    rw [← avg_sub]; unfold avg missing; apply sum_congr rfl; intros; ring
  rw [he, m.mean_cross, show avg m.x (fun v => m.P u v * m.cross u v) = 0 from m.torque u,
    sub_zero]

/-- The two Cauchy--Schwarz estimates in Eq. (cs), without division. -/
lemma row_sq (u : V) : m.row u ^ 2 + m.r ^ 2 * m.s u ^ 2 ≤ m.q u ^ 2 := by
  have h1 := weighted_cs (m.missing_nonneg u) (fun v => |m.dot u v|)
  have h2 := weighted_cs (m.missing_nonneg u) (m.cross u)
  have he : avg (m.missing u) (fun v => m.dot u v ^ 2) +
      avg (m.missing u) (fun v => m.cross u v ^ 2) = m.q u := by
    rw [← avg_add]
    simp_rw [m.dot_cross]
    simp [avg_const, q]
  simp only [sq_abs] at h1
  rw [m.missing_cross] at h2
  change m.row u ^ 2 ≤ m.q u * _ at h1
  change (-m.s u * m.r) ^ 2 ≤ m.q u * _ at h2
  nlinarith only [h1, h2, congrArg (fun z => m.q u * z) he]

lemma sine_second : avg m.x (fun u => m.s u ^ 2) = (1 - m.C2) / 2 := by
  have h : avg m.x (fun u => m.c u ^ 2) + avg m.x (fun u => m.s u ^ 2) = 1 := by
    rw [← avg_add]; simp_rw [m.unit]; simp [avg_const, m.mass]
  dsimp [C2]; rw [avg_sub]; linarith

lemma complete_dot : avg m.x (fun u => avg m.x (m.dot u)) = m.r ^ 2 := by
  simp_rw [m.mean_dot]
  have he : (fun u => m.c u * m.r) = fun u => m.r * m.c u := by funext; ring
  rw [he, avg_mul, m.mean_c]; ring

lemma complete_dot_sq : avg m.x (fun u => avg m.x (fun v => m.dot u v ^ 2)) =
    (1 + (m.C2 ^ 2 + m.S2 ^ 2)) / 2 := by
  have hpoint (u v : V) : m.dot u v ^ 2 =
      (1 + (m.c u ^ 2 - m.s u ^ 2) * (m.c v ^ 2 - m.s v ^ 2) +
      (2 * m.c u * m.s u) * (2 * m.c v * m.s v)) / 2 := by
    have he := congrArg₂ (· * ·) (m.unit u) (m.unit v)
    dsimp [dot]; nlinarith only [he]
  have hi (u : V) : avg m.x (fun v => m.dot u v ^ 2) =
      (1 + (m.c u ^ 2 - m.s u ^ 2) * m.C2 + (2 * m.c u * m.s u) * m.S2) / 2 := by
    simp_rw [hpoint]
    rw [avg_div, avg_add, avg_add, avg_const, m.mass, mul_one, avg_mul, avg_mul]
    rfl
  simp_rw [hi]
  rw [avg_div, avg_add, avg_add, avg_const, m.mass, mul_one,
    avg_mul_right, avg_mul_right]
  change (1 + m.C2 * m.C2 + m.S2 * m.S2) / 2 = _
  ring

/-- Missing-pair form of the Hessian test, Eq. (O1). -/
lemma missing_test : avg m.x (fun u => avg (m.missing u)
    (fun v => m.dot u v - m.dot u v ^ 2)) ≤ (2 * m.r ^ 2 - 1 -
      (m.C2 ^ 2 + m.S2 ^ 2)) / 2 := by
  have he : avg m.x (fun u => avg (m.missing u) (fun v => m.dot u v - m.dot u v ^ 2)) =
      avg m.x (fun u => avg m.x (m.dot u)) -
      avg m.x (fun u => avg m.x (fun v => m.dot u v ^ 2)) -
      avg m.x (fun u => avg m.x (fun v => m.P u v * (m.dot u v - m.dot u v ^ 2))) := by
    simp only [← avg_sub]
    unfold avg missing; apply sum_congr rfl; intro u _
    congr 1
    apply sum_congr rfl; intros; ring
  rw [he, m.complete_dot, m.complete_dot_sq]
  have hh := m.test
  change 0 ≤ avg m.x (fun u => avg m.x (fun v => m.P u v * (m.dot u v - m.dot u v ^ 2))) at hh
  linarith

lemma dot_lower (u v : V) : -2 * |m.dot u v| ≤ m.dot u v - m.dot u v ^ 2 := by
  have hd : m.dot u v ^ 2 ≤ 1 := by nlinarith only [m.dot_cross u v, sq_nonneg (m.cross u v)]
  rcases le_total 0 (m.dot u v) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (m.dot u v + 1)]

/-- Analytic quartic bound from normalized row degree, Eq. (O2). -/
theorem quartic {a y : ℝ} (ha : 0 ≤ a) (ha2 : a < 1 / 2)
    (hdeg : ∀ u, m.q u ≤ a) (hr : m.r ^ 2 ≤ a ^ 2)
    (hy : 0 ≤ y) (hy2 : y ^ 2 = m.C2 ^ 2 + m.S2 ^ 2) :
    (1 - 2 * m.r ^ 2 + y ^ 2) ^ 2 ≤ 16 * a ^ 2 - 8 * m.r ^ 2 * (1 - y) := by
  have hCy : m.C2 ≤ y := by nlinarith [sq_nonneg m.S2]
  have hrows (u : V) : m.row u ^ 2 + m.r ^ 2 * m.s u ^ 2 ≤ a ^ 2 := by
    have hq0 : 0 ≤ m.q u := sum_nonneg fun v _ => m.missing_nonneg u v
    nlinarith only [m.row_sq u, hdeg u, hq0, ha]
  have havg := avg_mono m.xnonneg hrows
  rw [avg_add, avg_mul, avg_const, m.mass, mul_one, m.sine_second] at havg
  have hcs := weighted_cs m.xnonneg m.row
  rw [m.mass, one_mul] at hcs
  have hT : 0 ≤ avg m.x m.row := avg_nonneg m.xnonneg (fun u =>
    avg_nonneg (m.missing_nonneg u) (fun v => abs_nonneg _))
  have hlower : -2 * avg m.x m.row ≤ avg m.x (fun u => avg (m.missing u)
      (fun v => m.dot u v - m.dot u v ^ 2)) := by
    rw [← avg_mul]
    apply avg_mono m.xnonneg; intro u
    change -2 * avg (m.missing u) (fun v => |m.dot u v|) ≤ _
    rw [← avg_mul]
    exact avg_mono (m.missing_nonneg u) (m.dot_lower u)
  have ht := m.missing_test
  rw [← hy2] at ht
  have hL : 0 ≤ 1 - 2 * m.r ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hupper : 1 - 2 * m.r ^ 2 + y ^ 2 ≤ 4 * avg m.x m.row := by linarith
  have hsq : (1 - 2 * m.r ^ 2 + y ^ 2) ^ 2 ≤ 16 * (avg m.x m.row) ^ 2 := by
    nlinarith only [hL, hupper, hT]
  have hmul : 0 ≤ m.r ^ 2 * (y - m.C2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hCy)
  nlinarith only [havg, hcs, hsq, hmul]

end Model
end Kuramoto.P2.Caps
