import Mathlib
/-! PROVED. A coefficient certificate for the EXACT split rigid trace in
physical masses. Both the angular gradient and the two midpoint contributions
are retained, even on the zero cone. -/
open Finset
namespace Kuramoto.P3

/-- Each half of the midpoint trace is controlled by the B,D derivative squares
with the opposite mobility. No comparison of the two masses is needed. -/
lemma split_midpoint_spare (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (v-u)*x*y/2 ≤ (1/2:ℝ)*(u*(x-y)^2+v*(x+y)^2)/4 := by
  nlinarith only [mul_nonneg hu (sq_nonneg (x+y)),mul_nonneg hv (sq_nonneg (x-y))]

/-- Physical count inequalities for the less favorable two-piece coefficient.
Here k is neighbor count divided by n, y is the other corner's mass. -/
lemma split_mass_coefficient {μ l y xi k diff : ℝ}
    (hμ : 11/16 ≤ μ) (hl : l ≤ 1-μ)
    (hy : (μ-l)/2 ≤ y) (hy' : y ≤ 1+2*l-2*μ)
    (hxi : xi ≤ 1-μ-y) (hk : μ ≤ xi+2*k)
    (hD : diff ≤ 2*l-(μ-y)/2) :
    diff ≤ (13/9)*k := by linarith

lemma adjacent_split_degree {A B C D s t μ : ℝ} (hm : A+B+C+D=1)
    (hsB : s ≤ B) (hsD : s ≤ D) (htA : t ≤ A) (htC : t ≤ C)
    (ha : μ ≤ A/2+2*s) (hb : μ ≤ B/2+2*t) : μ ≤ 5/8 := by linarith

lemma triple_split_degree {A C l μ : ℝ} (hm : A+C+2*l ≤ 1)
    (hc : μ ≤ l+2*C) (hl : l ≤ 1-μ) (ha : 3*(μ-2*l) ≤ A) : μ ≤ 11/16 := by linarith

/-- Move a coefficient from its cubic value D to its exact trigonometric
value D'. This budget is uniform over the finitely many pieces. -/
lemma exact_split_coefficient {σ D D' k h : ℝ} (hk : 0 ≤ k) (hs : |σ| ≤ 1)
    (hD : σ*D ≤ (13/9)*k) (hd : |D'-D| ≤ k/144) (hh : 255/256 ≤ h^2) :
    σ*D' ≤ 2*(53/72)*k*h^2 := by
  have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg (D'-D))
  rw [← abs_mul] at h1
  have h2 := le_abs_self (σ*(D'-D))
  have h3 := mul_le_mul_of_nonneg_left hh hk
  nlinarith

/-- Exact rigid trace multiplied by the energy. Inputs are edge and component
coefficients and the two masses, with one elementary upper bound per piece. -/
theorem exact_split_trace {ι : Type*} [Fintype ι] (σ m k y h : ι → ℝ)
    (b c Q H D u v κ : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 1/2 ≤ κ)
    (hm : ∀ i, 0 ≤ m i) (hQ : Q = ∑ i, σ i*m i*(y i)^2)
    (hcoeff : ∀ i, σ i*D ≤ 2*κ*k i*(h i)^2) :
    (b*Q)*(2*b*D+c*H*(v-u)-(b*Q)*(u+v)/2) ≤
    κ*(4*b^2*(∑ i, m i*k i*(y i)^2*(h i)^2)+
       (u*(c*Q-2*b*H)^2+v*(c*Q+2*b*H)^2)/4) := by
  have hs : Q*D ≤ 2*κ*∑ i, m i*k i*(y i)^2*(h i)^2 := by
    rw [hQ,sum_mul,mul_sum]
    apply sum_le_sum
    intro i _
    have h0 := mul_le_mul_of_nonneg_right (hcoeff i) (mul_nonneg (hm i) (sq_nonneg (y i)))
    nlinarith only [h0]
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*b^2 by positivity)
  have h2 := split_midpoint_spare (c*Q) (2*b*H) u v hu hv
  have h3 := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (u*(c*Q-2*b*H)^2+v*(c*Q+2*b*H)^2)/4 by positivity)
  have h4 := mul_nonneg (sq_nonneg (b*Q)) (add_nonneg hu hv)
  nlinarith only [h1,h2,h3,h4]

/-- Radial coercivity at every direction of the quadratic cone, including its
intersection with b=0. n is the weighted Euclidean length of the piece angles. -/
theorem exact_split_radial {r b Q n A C K : ℝ}
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hrn : r ≤ C*(|b|+n)) (hQ : |Q| ≤ n^2)
    (hq2 : Q^2 ≤ K*A) (hbn : (b*n)^2 ≤ K*A) :
    |b*Q| *r ≤ 2*C*K*A := by
  rw [abs_mul]
  have h0 := mul_le_mul_of_nonneg_left hrn (mul_nonneg (abs_nonneg b) (abs_nonneg Q))
  have h1 := mul_le_mul_of_nonneg_left hQ (sq_nonneg |b|)
  have h2 := sq_nonneg (|Q|-|b| *n)
  have h3 : |b| *|Q| *(|b|+n) ≤ 2*K*A := by
    rw [mul_pow,← sq_abs b] at hbn
    nlinarith only [h1,h2,hbn,hq2,sq_abs Q]
  nlinarith only [h0,mul_le_mul_of_nonneg_left h3 hC]

#print axioms exact_split_trace
end Kuramoto.P3
