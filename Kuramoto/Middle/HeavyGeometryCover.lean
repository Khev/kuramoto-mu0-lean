import Kuramoto.Middle.HeavyMoments
/-! PROVED. Scalar width intervals may extend below the selected middle region.
Their checked geometry must agree in vertices and contain the root width slab. -/
namespace Kuramoto.Middle.HeavyMoments
open Kuramoto.Near.Poly

def coversGeometry (a : Data) (b : Box) : Bool :=
  decide (a.lo ≤ (b.lo:ℚ)/10000 ∧ (b.hi:ℚ)/10000 ≤ a.hi ∧ b.vs.map point=a.vertices)

lemma coversGeometry_sound (a : Data) (b : Box) (h : coversGeometry a b = true) :
    a.lo ≤ (b.lo:ℚ)/10000 ∧ (b.hi:ℚ)/10000 ≤ a.hi ∧ b.vs.map point=a.vertices :=
  of_decide_eq_true h

lemma covers_of_geometry (a : Data) (b : Box) (h : geometry a b = true) :
    coversGeometry a b = true := by
  obtain ⟨hl,hh,hv⟩ := geometry_sound a b h
  exact decide_eq_true ⟨hl.ge,hh.le,hv⟩
end Kuramoto.Middle.HeavyMoments
