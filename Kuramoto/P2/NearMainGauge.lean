import Kuramoto.P2.NearMainTrig

/-! PROVED: elementary gauge, four-point Fourier algebra, and coarse floor (D.1). -/
namespace Kuramoto.P2.NearMain

lemma nearest_corner (theta : ℝ) :
    ∃ j : ℤ, ∃ u : ℝ, theta = j*Real.pi/2+u ∧ |u| ≤ Real.pi/4 := by
  let j : ℤ := round (2*theta/Real.pi)
  refine ⟨j, theta-j*Real.pi/2, by ring, ?_⟩
  have h := abs_sub_round (2*theta/Real.pi)
  have he : theta-(j:ℝ)*Real.pi/2 =
      (2*theta/Real.pi-(j:ℝ))*(Real.pi/2) := by field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < Real.pi/2)]
  have hm := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.pi/2)
  dsimp [j]
  nlinarith only [hm]

lemma fourier_mass_floor {X0 X1 X2 X3 b R1 R2 : ℝ}
    (hmass : X0+X1+X2+X3 = 1-b)
    (heven : |X0-X2| ≤ R1) (hodd : |X1-X3| ≤ R1)
    (hsecond : |X0-X1+X2-X3| ≤ R2) :
    1/4-b/4-R1/2-R2/4 ≤ X0 ∧
    1/4-b/4-R1/2-R2/4 ≤ X1 ∧
    1/4-b/4-R1/2-R2/4 ≤ X2 ∧
    1/4-b/4-R1/2-R2/4 ≤ X3 := by
  rw [abs_le] at heven hodd hsecond
  constructor
  · linarith only [hmass, heven.1, hsecond.1]
  constructor
  · linarith only [hmass, hodd.1, hsecond.2]
  constructor
  · linarith only [hmass, heven.2, hsecond.1]
  · linarith only [hmass, hodd.2, hsecond.2]

lemma coarse_floor_of_order {A B r1 r2 alpha beta X m : ℝ}
    (hA : 0 < A) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (horder : 2*r1^2+A*r2^2 ≤ B)
    (hX : 1/4-r1/2-r2/4-beta-alpha ≤ X)
    (hallow : 0 ≤ 1/4-m-beta-alpha)
    (htest : B*(1/8+1/(16*A)) ≤ (1/4-m-beta-alpha)^2) : m ≤ X := by
  have hcoeff : 0 ≤ 1/8+1/(16*A) := by positivity
  have hm := mul_nonneg hcoeff (sub_nonneg.mpr horder)
  have hid : (2*r1^2+A*r2^2)*(1/8+1/(16*A))-(r1/2+r2/4)^2 =
      (r1-A*r2)^2/(8*A) := by field_simp; ring
  have hgap : 0 ≤ (r1-A*r2)^2/(8*A) := by positivity
  have hsq : (r1/2+r2/4)^2 ≤ (1/4-m-beta-alpha)^2 := by
    nlinarith only [htest, hm, hid, hgap]
  have hl : 0 ≤ r1/2+r2/4 := by positivity
  have hlin : r1/2+r2/4 ≤ 1/4-m-beta-alpha :=
    (sq_le_sq₀ hl hallow).mp hsq
  linarith only [hlin, hX]

/-- D4 is bounded by twice the rotated fourth-moment cosine defect. -/
lemma modulus_defect_le (z : ℂ) : 1-‖z‖^2 ≤ 2*(1-z.re) := by
  have hs := sq_nonneg (1-z.re)
  have hi := sq_nonneg z.im
  have hn : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith only [hs, hi, hn]

lemma fourth_cosine_defect (t : ℝ) : 1-Real.cos (4*t) ≤ 8*t^2 := by
  have h := cos_defect (4*t)
  nlinarith only [h.2]

/-- Final D4 moment comparison; `z` is the rotated fourth order parameter.
Its real-part decomposition is supplied by the chosen graph gauge. -/
lemma fourth_defect_moments {ι κ : Type*} (main : Finset ι) (stray : Finset κ)
    (x t : ι → ℝ) (y phi : κ → ℝ) (z : ℂ)
    (hx : ∀ a ∈ main, 0 ≤ x a) (hy : ∀ e ∈ stray, 0 ≤ y e)
    (hmass : (∑ a ∈ main, x a)+(∑ e ∈ stray, y e) = 1)
    (hre : z.re = (∑ a ∈ main, x a*Real.cos (4*t a))+
      (∑ e ∈ stray, y e*Real.cos (phi e))) :
    1-‖z‖^2 ≤ 16*(∑ a ∈ main, x a*t a^2)+4*(∑ e ∈ stray, y e) := by
  have hmain : (∑ a ∈ main, x a*(1-Real.cos (4*t a))) ≤
      8*(∑ a ∈ main, x a*t a^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    nlinarith only [mul_nonneg (hx a ha) (sub_nonneg.mpr (fourth_cosine_defect (t a)))]
  have hstray : (∑ e ∈ stray, y e*(1-Real.cos (phi e))) ≤
      2*(∑ e ∈ stray, y e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hcos := Real.neg_one_le_cos (phi e)
    nlinarith only [mul_nonneg (hy e he) (by linarith only [hcos] : 0 ≤ 1+Real.cos (phi e))]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at hmain hstray
  have hmod := modulus_defect_le z
  rw [hre] at hmod
  linarith only [hmass, hmain, hstray, hmod]

end Kuramoto.P2.NearMain
