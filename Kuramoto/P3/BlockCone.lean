import Kuramoto.P3.SaddleChart
import Kuramoto.P3.SpectralData

/-! # Perturbing an expanding/nonexpanding spectral splitting
PROVED: a small Lipschitz remainder preserves a strict quadratic field cone.
This makes the error estimate needed by the dynamical trap theorem explicit.
-/
open Set
namespace Kuramoto.P3
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

lemma prod_norm_sq_le_sum (d : A × B) : ‖d‖^2 ≤ ‖d.1‖^2+‖d.2‖^2 := by
  rcases le_total ‖d.1‖ ‖d.2‖ with h | h
  · rw [Prod.norm_def, max_eq_right h]
    nlinarith [sq_nonneg ‖d.1‖]
  · rw [Prod.norm_def, max_eq_left h]
    nlinarith [sq_nonneg ‖d.2‖]

lemma block_error_inner_bounds (d r : A × B) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ‖r‖ ≤ ε*‖d‖) :
    |inner ℝ d.1 r.1| ≤ ε*(‖d.1‖^2+‖d.2‖^2) ∧
      |inner ℝ d.2 r.2| ≤ ε*(‖d.1‖^2+‖d.2‖^2) := by
  have hb : ‖d‖*‖r‖ ≤ ε*(‖d.1‖^2+‖d.2‖^2) := by
    calc ‖d‖*‖r‖ ≤ ‖d‖*(ε*‖d‖) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
         _ = ε*‖d‖^2 := by ring
         _ ≤ ε*(‖d.1‖^2+‖d.2‖^2) :=
           mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum d) hε
  constructor
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_fst_le d) (norm_fst_le r) (norm_nonneg _) (norm_nonneg _)).trans hb)
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_snd_le d) (norm_snd_le r) (norm_nonneg _) (norm_nonneg _)).trans hb)

/-- The perturbation is estimated in the ordinary product norm. Its size is
relative to the full difference, so the bound remains valid on cone axes. -/
lemma block_cone_of_small_error (L : (A × B) →L[ℝ] A × B)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hstable : ∀ d, inner ℝ d.1 (L d).1 ≤ 0)
    (hunstable : ∀ d, lam*‖d.2‖^2 ≤ inner ℝ d.2 (L d).2)
    (d f : A × B) (herr : ‖f-L d‖ ≤ ε*‖d‖) :
    lam*(‖d.2‖^2-‖d.1‖^2)+(lam-4*ε)*(‖d.2‖^2+‖d.1‖^2) ≤
      2*inner ℝ d.2 f.2-2*inner ℝ d.1 f.1 := by
  obtain ⟨h1, h2⟩ := block_error_inner_bounds d (f-L d) hε herr
  have he1 : inner ℝ d.1 (f-L d).1 = inner ℝ d.1 f.1-inner ℝ d.1 (L d).1 := by
    change inner ℝ d.1 (f.1-(L d).1) = _
    rw [inner_sub_right]
  have he2 : inner ℝ d.2 (f-L d).2 = inner ℝ d.2 f.2-inner ℝ d.2 (L d).2 := by
    change inner ℝ d.2 (f.2-(L d).2) = _
    rw [inner_sub_right]
  rw [he1] at h1
  rw [he2] at h2
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).1
  have hs := hstable d
  have hu := hunstable d
  nlinarith

end Kuramoto.P3
