import Kuramoto.Middle.H106Leaves.C12
namespace Kuramoto.Middle.H106
open Mu0 Kuramoto.Near Kuramoto.Near.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem right_box : HeavyMoments.boxes.getD 12 ⟨0,0,[]⟩ =
    (⟨101,1060,Middle.H106R3.vs⟩ : Box) := by rfl

theorem right_root : Middle.H106R3.Left := by
  intro V _ _ s hd O hm b hb hc
  simp only [Middle.H106R3.T,Split.leaves,List.mem_singleton] at hb
  subst b
  have hp : 0<O.sheets.width := by
    have h := hc.1
    change (101:ℝ)≤O.sheets.width*10000 at h
    linarith only [h]
  rw [← right_box] at hc
  exact H106Leaves.C12.exclude V s hd O hp hc

/-- Closed term for the exact original Primary.Remaining.H106_2 field. -/
theorem H106_2 : Zone 2 (101/10000) (53/500) (29/100) (37/100) := by
  apply (Middle.H106R3.zone right_root).weaken <;> norm_num
end Kuramoto.Middle.H106
