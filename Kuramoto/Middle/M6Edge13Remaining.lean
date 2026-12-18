import Kuramoto.Middle.M6Edge13Complete
import Kuramoto.Middle.M6Edge23Complete
/-! The precise remaining M6 boundary after closing both C-edge fragments. -/
namespace Kuramoto.Middle.M6Edge13
open Kuramoto.Near Mu0
structure Remaining : Prop where
  core1 : M6.Part 1 (26189/100000) (299/1000) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  core2 : M6.Part 2 (26189/100000) (57/200) (fun X => 235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3)
  edge1B : M6.Part 1 (265/1000) (299/1000) (fun X => X 2 ≤ 235/1000)
theorem fragments (d : Remaining) : M6.Fragments :=
  ⟨d.core1,d.core2,d.edge1B,fragment,M6Edge23.edge2C⟩
theorem zone1 (d : Remaining) : Zone 1 (3/40) (53/500) (26189/100000) (299/1000) :=
  (fragments d).zone1
theorem zone2 (d : Remaining) : Zone 2 (3/40) (53/500) (26189/100000) (57/200) :=
  (fragments d).zone2
end Kuramoto.Middle.M6Edge13
