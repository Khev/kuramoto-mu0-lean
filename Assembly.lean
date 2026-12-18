import Kuramoto.Mu0
import Kuramoto.Near.NearComplete
import Kuramoto.Middle.ReadyCAPS
import Kuramoto.Middle.M6Edge13Remaining
import Kuramoto.Middle.LowL31Complete
import Kuramoto.Middle.LowL38Complete
import Kuramoto.Middle.LowL50Complete
import Kuramoto.Middle.LowL75Complete
import Kuramoto.Middle.H31
import Kuramoto.Middle.H38
import Kuramoto.Middle.M6Zone2
import Kuramoto.Middle.M6Primary
import LeanFar.HighConcrete.All
import LeanFar.LowConcrete.B00
import LeanFar.LowConcrete.B01
import LeanFar.LowConcrete.B02
import LeanFar.LowConcrete.B03
import LeanFar.LowConcrete.B04
import LeanFar.Complete

namespace Kuramoto.Assembled
open Mu0 Kuramoto.Near
theorem near : NearExclusion := Kuramoto.Near.near_exclusion
structure OpenMiddle : Prop where

theorem remaining13 (d : OpenMiddle) : Middle.ReadyCAPS.Remaining13 :=
  {
    L31_0 := Kuramoto.Middle.LowL31Complete.L31_0
    L38_0 := Kuramoto.Middle.LowL38Complete.L38_0
    L38_1 := Kuramoto.Middle.LowL38Complete.L38_1
    L50_0 := Kuramoto.Middle.LowL50Complete.L50_0
    L50_1 := Kuramoto.Middle.LowL50Complete.L50_1
    L75_0 := Kuramoto.Middle.LowL75Complete.L75_0
    L75_1 := Kuramoto.Middle.LowL75Complete.L75_1
    H31_0 := Kuramoto.Middle.H31.H31_0
    H31_1 := Kuramoto.Middle.H31.H31_1
    H38_0 := Kuramoto.Middle.H38.H38_0
    H38_1 := Kuramoto.Middle.H38.H38_1
    M6_0 := Kuramoto.Middle.Completed.M6_0
    M6_1 := Kuramoto.Middle.Completed.M6_1
  }
theorem middle (d : OpenMiddle) : MiddleExclusion := Middle.ReadyCAPS.middle_exclusion (remaining13 d)
def BandExclusion (lo hi : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V),
    DegreeGE s (6929/10000:ℝ) → lo ≤ D4 s.θ → D4 s.θ ≤ hi → False
structure OpenFar : Prop where

theorem far (d : OpenFar) : FarExclusion := by
  exact Kuramoto.Mu0.LeanFar.Complete.far_exclusion
theorem upper_bound {V : Type} [Fintype V]
    (d : OpenMiddle) (f : OpenFar)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) :
    IsSync θ := Mu0.upper_bound near (middle d) (far f) G hn hG θ hθ
theorem upper_bound_mod_rotation {V : Type} [Fintype V]
    (d : OpenMiddle) (f : OpenFar)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (a : V)
    (hθ : LocalMinModRotation G θ a) : IsSync θ :=
  Mu0.upper_bound_mod_rotation near (middle d) (far f) G hn hG θ a hθ
theorem critical_connectivity_eq (d : OpenMiddle) (f : OpenFar) : muC = mu0 :=
  Mu0.critical_connectivity_eq near (middle d) (far f)
end Kuramoto.Assembled
