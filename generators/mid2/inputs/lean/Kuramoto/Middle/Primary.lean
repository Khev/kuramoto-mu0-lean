import Kuramoto.Near.Route
import Kuramoto.Middle.W9
import Kuramoto.Near.Width
/-! PROVED closed joins, conditional on the listed packet propositions.
    The entries are generated from the pinned the audited F428 M6 route. -/
namespace Kuramoto.Middle.Primary
open Kuramoto.Near
open Mu0
structure Remaining : Prop where
  L31_0 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (101/10000) (31/1000) (13/50) (27/100)
  L38_0 : Zone 1 (31/1000) (19/500) (13071/50000) (27/100)
  L38_1 : Zone 2 (31/1000) (19/500) (13071/50000) (27/100)
  L50_0 : Zone 1 (19/500) (1/20) (13071/50000) (29/100)
  L50_1 : Zone 2 (19/500) (1/20) (13071/50000) (561/2000)
  L75_0 : Zone 1 (1/20) (3/40) (26189/100000) (147/500)
  L75_1 : Zone 2 (1/20) (3/40) (26189/100000) (141/500)
  H25_0 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (101/10000) (63/2500) (27/100) (37/100)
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
  W6_t4 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (56/1000) (73/1000) (26165/100000) (26185/100000)
  W6_t5 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (73/1000) (89/1000) (26180/100000) (262/1000)
  W8_t12 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (56/1000) (73/1000) (26185/100000) (262/1000)
  W11_k6 : ∀ j : Fin 4, j = 1 ∨ j = 2 → Zone j (50/1000) (56/1000) (261705/1000000) (26189/100000)


lemma from_slab {j : Fin 4} {l h k : ℝ} (hs : Kuramoto.Near.Slab l h k) :
    Zone j l h (1/4) k := by
  intro V _ _ s hd O hm hl hh _ hb
  exact hs V s hd O hl hh (fun i => (hm i).trans hb)

lemma from_middle {j : Fin 4} {l h k : ℝ} (hs : Kuramoto.Middle.Slab l h k) :
    Zone j l h (1/4) k := by
  intro V _ _ s hd O hm hl hh _ hb
  exact hs V s hd O hl hh (fun i => (hm i).trans hb)

lemma Low50 (d : Remaining) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    Zone j (1/20) (3/40) (1/4) (26189/100000) := by
  have a : Zone j (1/20) (56/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(261705/1000000)) ((from_middle Kuramoto.Middle.W9_sx3).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (d.W11_k6 j hj).weaken <;> norm_num
  have b : Zone j (56/1000) (73/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26165/100000)) ((from_slab Kuramoto.Near.slab4).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    refine Zone.mass (b:=(26185/100000)) ((d.W6_t4 j hj).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (d.W8_t12 j hj).weaken <;> norm_num
  have c : Zone j (73/1000) (3/40) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26180/100000)) ((from_slab Kuramoto.Near.slab5).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (d.W6_t5 j hj).weaken <;> norm_num
  exact a.width b |>.width c

lemma Low75 (d : Remaining) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    Zone j (3/40) (53/500) (1/4) (26189/100000) := by
  have a : Zone j (3/40) (89/1000) (1/4) (26189/100000) := by
    refine Zone.mass (b:=(26180/100000)) ((from_slab Kuramoto.Near.slab5).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
    apply (d.W6_t5 j hj).weaken <;> norm_num
  have b : Zone j (89/1000) (53/500) (1/4) (26189/100000) := by
    apply (from_slab Kuramoto.Near.slab6).weaken <;> norm_num
  exact a.width b

lemma o1w0 (d : Remaining) : Zone 1 (101/10000) (63/2500) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 1).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) ((d.L31_0 1 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply (d.H25_0 1 (by decide)).weaken <;> norm_num

lemma o1w1 (d : Remaining) : Zone 1 (63/2500) (31/1000) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 1).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) ((d.L31_0 1 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(3/10)) (d.H31_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(8/25)) (d.H106_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_0.weaken <;> norm_num

lemma o1w2 (d : Remaining) : Zone 1 (31/1000) (19/500) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 1).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) (d.L38_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(3/10)) (d.H38_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(8/25)) (d.H106_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_0.weaken <;> norm_num

lemma o1w3 (d : Remaining) : Zone 1 (19/500) (1/20) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 1).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.L50_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(147/500)) (d.CAPS_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(3/10)) (d.CAPS_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(8/25)) (d.H106_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_0.weaken <;> norm_num

lemma o1w4 (d : Remaining) : Zone 1 (1/20) (3/40) (1/4) (37/100) := by
  refine Zone.mass (b:=(26189/100000)) ((Low50 d 1 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(147/500)) (d.L75_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(3/10)) (d.CAPS_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(8/25)) (d.H106_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_0.weaken <;> norm_num

lemma o1w5 (d : Remaining) : Zone 1 (3/40) (53/500) (1/4) (37/100) := by
  refine Zone.mass (b:=(26189/100000)) ((Low75 d 1 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(299/1000)) (d.M6_0.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(3/10)) (d.CAPS_2.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(8/25)) (d.H106_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_0.weaken <;> norm_num

lemma orientation1 (d : Remaining) : Zone 1 (101/10000) (53/500) (1/4) (37/100) :=
  (o1w0 d).width (o1w1 d) |>.width (o1w2 d) |>.width (o1w3 d) |>.width (o1w4 d) |>.width (o1w5 d)

lemma o2w0 (d : Remaining) : Zone 2 (101/10000) (63/2500) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 2).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) ((d.L31_0 2 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply (d.H25_0 2 (by decide)).weaken <;> norm_num

lemma o2w1 (d : Remaining) : Zone 2 (63/2500) (31/1000) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 2).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) ((d.L31_0 2 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.H31_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_2.weaken <;> norm_num

lemma o2w2 (d : Remaining) : Zone 2 (31/1000) (19/500) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 2).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(27/100)) (d.L38_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.H38_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_2.weaken <;> norm_num

lemma o2w3 (d : Remaining) : Zone 2 (19/500) (1/20) (1/4) (37/100) := by
  refine Zone.mass (b:=(13071/50000)) ((first 2).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(561/2000)) (d.L50_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(141/500)) (d.CAPS_3.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.CAPS_4.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_2.weaken <;> norm_num

lemma o2w4 (d : Remaining) : Zone 2 (1/20) (3/40) (1/4) (37/100) := by
  refine Zone.mass (b:=(26189/100000)) ((Low50 d 2 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(141/500)) (d.L75_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.CAPS_4.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_2.weaken <;> norm_num

lemma o2w5 (d : Remaining) : Zone 2 (3/40) (53/500) (1/4) (37/100) := by
  refine Zone.mass (b:=(26189/100000)) ((Low75 d 2 (by decide)).weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(57/200)) (d.M6_1.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  refine Zone.mass (b:=(29/100)) (d.CAPS_5.weaken ?_ ?_ ?_ ?_) ?_ <;> norm_num
  apply d.H106_2.weaken <;> norm_num

lemma orientation2 (d : Remaining) : Zone 2 (101/10000) (53/500) (1/4) (37/100) :=
  (o2w0 d).width (o2w1 d) |>.width (o2w2 d) |>.width (o2w3 d) |>.width (o2w4 d) |>.width (o2w5 d)

theorem middle_assembly (d : Remaining) : MiddleExclusion := by
  intro V _ _ s hd O a b
  have r := Kuramoto.Near.Bounds.width V s hd O a b
  rcases O.heaviest with h|h
  · exact orientation1 d V s hd O h a b (quarter O h) (r 1)
  · exact orientation2 d V s hd O h a b (quarter O h) (r 2)

theorem conditional (u : U1) (c : M1) (e : E3) (d : Remaining)
    (far : FarExclusion) : muC = mu0 :=
  critical_connectivity_eq (near_assembly u c e) (middle_assembly d) far
end Kuramoto.Middle.Primary
