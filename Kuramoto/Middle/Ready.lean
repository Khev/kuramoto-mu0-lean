import Kuramoto.Middle.ClosedLow
import Kuramoto.Middle.H25
/-! PROVED conditional integration. The five completed Primary fields are
instantiated by their closed terms; exactly 22 actual zones remain inputs. -/
namespace Kuramoto.Middle.Ready
open Mu0 Kuramoto.Near
structure Remaining22 : Prop where
  L31_0 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (101/10000) (31/1000) (13/50) (27/100)
  L38_0 : Zone 1 (31/1000) (19/500) (13071/50000) (27/100)
  L38_1 : Zone 2 (31/1000) (19/500) (13071/50000) (27/100)
  L50_0 : Zone 1 (19/500) (1/20) (13071/50000) (29/100)
  L50_1 : Zone 2 (19/500) (1/20) (13071/50000) (561/2000)
  L75_0 : Zone 1 (1/20) (3/40) (26189/100000) (147/500)
  L75_1 : Zone 2 (1/20) (3/40) (26189/100000) (141/500)
  H31_0 : Zone 1 (63/2500) (31/1000) (27/100) (3/10)
  H31_1 : Zone 2 (63/2500) (31/1000) (27/100) (29/100)
  H38_0 : Zone 1 (31/1000) (19/500) (27/100) (3/10)
  H38_1 : Zone 2 (31/1000) (19/500) (27/100) (29/100)
  H106_0 : Zone 1 (101/10000) (53/500) (8/25) (37/100)
  H106_1 : Zone 1 (63/2500) (53/500) (3/10) (8/25)
  H106_2 : Zone 2 (101/10000) (53/500) (29/100) (37/100)
  CAPS_0 : Zone 1 (19/500) (29/500) (29/100) (147/500)
  CAPS_1 : Zone 1 (19/500) (3/40) (147/500) (3/10)
  CAPS_2 : Zone 1 (3/40) (53/500) (299/1000) (3/10)
  CAPS_3 : Zone 2 (19/500) (29/500) (561/2000) (141/500)
  CAPS_4 : Zone 2 (19/500) (3/40) (141/500) (29/100)
  CAPS_5 : Zone 2 (3/40) (53/500) (57/200) (29/100)
  M6_0 : Zone 1 (3/40) (53/500) (26189/100000) (299/1000)
  M6_1 : Zone 2 (3/40) (53/500) (26189/100000) (57/200)

theorem primary (d : Remaining22) : Primary.Remaining :=
  {
    L31_0 := d.L31_0
    L38_0 := d.L38_0
    L38_1 := d.L38_1
    L50_0 := d.L50_0
    L50_1 := d.L50_1
    L75_0 := d.L75_0
    L75_1 := d.L75_1
    H25_0 := H25.H25_0
    H31_0 := d.H31_0
    H31_1 := d.H31_1
    H38_0 := d.H38_0
    H38_1 := d.H38_1
    H106_0 := d.H106_0
    H106_1 := d.H106_1
    H106_2 := d.H106_2
    CAPS_0 := d.CAPS_0
    CAPS_1 := d.CAPS_1
    CAPS_2 := d.CAPS_2
    CAPS_3 := d.CAPS_3
    CAPS_4 := d.CAPS_4
    CAPS_5 := d.CAPS_5
    M6_0 := d.M6_0
    M6_1 := d.M6_1
    W6_t4 := Completed.W6_t4
    W6_t5 := Completed.W6_t5
    W8_t12 := Completed.W8_t12
    W11_k6 := Completed.W11_k6
  }

theorem middle_exclusion (d : Remaining22) : MiddleExclusion :=
  Primary.middle_assembly (primary d)

/-- The remaining assumptions can be extracted without strengthening any zone. -/
theorem remaining_of_primary (d : Primary.Remaining) : Remaining22 :=
  {
    L31_0 := d.L31_0
    L38_0 := d.L38_0
    L38_1 := d.L38_1
    L50_0 := d.L50_0
    L50_1 := d.L50_1
    L75_0 := d.L75_0
    L75_1 := d.L75_1
    H31_0 := d.H31_0
    H31_1 := d.H31_1
    H38_0 := d.H38_0
    H38_1 := d.H38_1
    H106_0 := d.H106_0
    H106_1 := d.H106_1
    H106_2 := d.H106_2
    CAPS_0 := d.CAPS_0
    CAPS_1 := d.CAPS_1
    CAPS_2 := d.CAPS_2
    CAPS_3 := d.CAPS_3
    CAPS_4 := d.CAPS_4
    CAPS_5 := d.CAPS_5
    M6_0 := d.M6_0
    M6_1 := d.M6_1
  }
end Kuramoto.Middle.Ready
