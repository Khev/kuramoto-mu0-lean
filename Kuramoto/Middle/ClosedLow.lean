import Kuramoto.Middle.W6Complete
import Kuramoto.Middle.W8Complete
import Kuramoto.Middle.W11Complete
namespace Kuramoto.Middle.ClosedLow
open Mu0 Kuramoto.Near Primary
/-! PROVED closed W5/W9/WIDTH boundaries and the two lower middle joins.
Every input is an actual finite marked law; no packet premise remains. -/
theorem W5_boundary (j : Fin 4) :
    Zone j (101/10000) (53/500) (1/4) (26142/100000) := first j

theorem W9_chain (j : Fin 4) :
    Zone j (309/10000) (56/1000) (1/4) (26153/100000) := by
  intro V _ _ s hd O hm hl hh _ hb
  obtain ⟨i,hi⟩ := W9_raw hd O hl hh
  exact hi.not_ge ((hm i).trans hb)

theorem WIDTH_boundary : Width := Bounds.width

theorem Low50 (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    Zone j (1/20) (3/40) (1/4) (26189/100000) := by
  have a : Zone j (1/20) (56/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(261705/1000000)) ((from_middle Kuramoto.Middle.W9_sx3).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (Completed.W11_k6 j hj).weaken <;> norm_num
  have b : Zone j (56/1000) (73/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26165/100000)) ((from_slab Kuramoto.Near.slab4).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    refine Zone.mass (b:=(26185/100000)) ((Completed.W6_t4 j hj).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (Completed.W8_t12 j hj).weaken <;> norm_num
  have c : Zone j (73/1000) (3/40) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26180/100000)) ((from_slab Kuramoto.Near.slab5).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (Completed.W6_t5 j hj).weaken <;> norm_num
  exact a.width b |>.width c

theorem Low75 (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    Zone j (3/40) (53/500) (1/4) (26189/100000) := by
  have a : Zone j (3/40) (89/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26180/100000)) ((from_slab Kuramoto.Near.slab5).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (Completed.W6_t5 j hj).weaken <;> norm_num
  have b : Zone j (89/1000) (53/500) (1/4) (26189/100000) := by
    apply (from_slab Kuramoto.Near.slab6).weaken <;> norm_num
  exact a.width b

/-- The first exact W14 alternative field needs no W14 arithmetic. -/
theorem W14_0 : Zone 1 (1/20) (3/40) (1/4) (26189/100000) :=
  Low50 1 (by decide)

/-- The third exact W14 alternative field needs no W14 arithmetic. -/
theorem W14_2 : Zone 2 (1/20) (3/40) (1/4) (26189/100000) :=
  Low50 2 (by decide)

/-- Uniform closed low-mass exclusion across all later middle widths. -/
theorem late (j : Fin 4) (hj : j=1 ∨ j=2) :
    Zone j (1/20) (53/500) (1/4) (26189/100000) :=
  (Low50 j hj).width (Low75 j hj)
end Kuramoto.Middle.ClosedLow
