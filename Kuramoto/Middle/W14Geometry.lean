import Kuramoto.Near.PackW14
namespace Kuramoto.Middle.W14Geometry
open Kuramoto.Near.Poly
def allBoxes : List Box :=
  (Kuramoto.Near.Middle.W14R0.T.leaves ⟨500,750,Kuramoto.Near.Middle.W14R0.vs⟩) ++
  (Kuramoto.Near.Middle.W14R1.T.leaves ⟨500,750,Kuramoto.Near.Middle.W14R1.vs⟩) ++
  (Kuramoto.Near.Middle.W14R2.T.leaves ⟨750,1060,Kuramoto.Near.Middle.W14R2.vs⟩) ++
  (Kuramoto.Near.Middle.W14R3.T.leaves ⟨750,1060,Kuramoto.Near.Middle.W14R3.vs⟩)
def boxes : List Box := allBoxes.filter (fun b => !b.vs.isEmpty)
theorem count : boxes.length=38 := by decide +kernel
end Kuramoto.Middle.W14Geometry
