import Kuramoto.Kernel.Polarization
import Kuramoto.Middle.Charged
/-! PROVED. The actual mass tilt is concave and lies below the incident deficit. -/
namespace Kuramoto.Middle
open Kuramoto.Near Mu0
noncomputable section

def massTilt (j : Fin 4) (τ : ℝ) (X : Fin 4 → ℝ) :=
  X j*(m-X j)-(X 0+X 3)^2/2+τ*(X 3-X 0)-τ^2/2

lemma massTilt_identity (j : Fin 4) (τ : ℝ) (X : Fin 4 → ℝ) :
    massTilt j τ X = X j*(m-X j)-2*X 0*X 3-(X 3-X 0-τ)^2/2 := by
  unfold massTilt; ring

lemma massTilt_le (j : Fin 4) (τ : ℝ) (X : Fin 4 → ℝ) :
    massTilt j τ X ≤ X j*(m-X j)-2*X 0*X 3 := by
  rw [massTilt_identity]
  linarith only [sq_nonneg (X 3-X 0-τ)]

lemma massTilt_mix (j : Fin 4) (τ a b : ℝ) (X Y : Fin 4 → ℝ) (hab : a+b=1) :
    massTilt j τ (fun i => a*X i+b*Y i)-
      (a*massTilt j τ X+b*massTilt j τ Y) =
    a*b*((X j-Y j)^2+((X 0+X 3)-(Y 0+Y 3))^2/2) := by
  have hb : b = 1-a := by linarith
  rw [hb]; unfold massTilt; ring

/-- Exactly the concave mass function used by the L/H/M/U scalar polarizations. -/
theorem massTilt_concave (j : Fin 4) (τ : ℝ) :
    ConcaveOn ℝ Set.univ (massTilt j τ) := by
  refine ⟨convex_univ,?_⟩
  intro X _ Y _ a b ha hb hab
  have h := massTilt_mix j τ a b X Y hab
  have hp : 0 ≤ a*b*((X j-Y j)^2+((X 0+X 3)-(Y 0+Y 3))^2/2) := by positivity
  simp only [smul_eq_mul] at *
  change a*massTilt j τ X+b*massTilt j τ Y ≤ massTilt j τ (fun i => a*X i+b*Y i)
  linarith only [h,hp]
end
end Kuramoto.Middle
