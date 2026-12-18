import LeanFar.FiniteModel

/-! PROVED: structural binding of complete upper-triangular row tables.
The statements quantify over arbitrary integer data. The proof never evaluates
factor vectors or matrix entries; only finite list shape is checked at instances.
-/
namespace LeanFar.FastBinding
open LeanBench

def indexed (offset : Nat) : List (List Int) → List (Nat × List Int)
  | [] => []
  | u :: us => (offset, u) :: indexed (offset + 1) us

def rows : List (List Int) → List (List Lin) → List Row
  | [], _ => []
  | u :: us, h :: hs => (u, u :: us, h) :: rows us hs
  | _ :: _, [] => []

def triangle (offset : Nat) (hs : List (List Lin)) (i j : Nat) : Lin :=
  if i ≤ j then (hs.getD (i-offset) []).getD (j-i) []
  else (hs.getD (j-offset) []).getD (i-j) []

lemma map_snd (offset : Nat) (us : List (List Int)) :
    (indexed offset us).map Prod.snd = us := by
  induction us generalizing offset with
  | nil => rfl
  | cons u us ih => simp only [indexed, List.map_cons, ih]

lemma lower_bound (offset : Nat) (us : List (List Int))
    (x : Nat × List Int) (hx : x ∈ indexed offset us) : offset ≤ x.1 := by
  induction us generalizing offset with
  | nil => simp [indexed] at hx
  | cons u us ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl _
    · exact (by omega : offset ≤ offset + 1).trans (ih _ hx)

lemma groupRows_congr (H K : Kernel) (fs : List (Nat × List Int))
    (h : ∀ a ∈ fs, ∀ b ∈ fs, H a.1 b.1 = K a.1 b.1) :
    groupRows H fs = groupRows K fs := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    simp only [groupRows]
    have he : (a :: fs).map (fun g => H a.1 g.1) =
        (a :: fs).map (fun g => K a.1 g.1) :=
      List.map_congr_left (fun b hb => h a (by simp) b hb)
    rw [he, ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))]

lemma triangle_tail (offset : Nat) (h : List Lin) (hs : List (List Lin))
    (i j : Nat) (hi : offset + 1 ≤ i) (hj : offset + 1 ≤ j) :
    triangle offset (h :: hs) i j = triangle (offset+1) hs i j := by
  unfold triangle
  have hei : i-offset = (i-(offset+1))+1 := by omega
  have hej : j-offset = (j-(offset+1))+1 := by omega
  simp only [hei, hej, List.getD_cons_succ]

lemma indexed_map (offset : Nat) (us : List (List Int)) (f : Nat → Lin) :
    (indexed offset us).map (fun x => f x.1) =
      (List.range' offset us.length).map f := by
  induction us generalizing offset with
  | nil => rfl
  | cons u us ih => simp only [indexed, List.map_cons, List.length_cons, List.range'_succ, ih]

lemma getD_range (h : List Lin) :
    (List.range h.length).map (fun i => h.getD i []) = h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simpa only [List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.getD_cons_zero, List.map_map, Function.comp_def, List.getD_cons_succ] using
      congrArg (List.cons a) ih

lemma map_getD (h : List Lin) (us : List (List Int)) (offset : Nat)
    (hlen : h.length = us.length) :
    (indexed offset us).map (fun x => h.getD (x.1-offset) []) = h := by
  rw [indexed_map offset us (fun j => h.getD (j-offset) [])]
  rw [List.range'_eq_map_range]
  simp only [List.map_map, Function.comp_def, Nat.add_sub_cancel_left]
  rw [← hlen]
  exact getD_range h

lemma binding (offset : Nat) (us : List (List Int)) (hs : List (List Lin))
    (hlen : hs.length = us.length)
    (hshape : ∀ i < us.length, (hs.getD i []).length = us.length-i) :
    groupRows (triangle offset hs) (indexed offset us) = rows us hs := by
  induction us generalizing offset hs with
  | nil => rfl
  | cons u us ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have hfirst : h.length = (u :: us).length := by simpa using hshape 0 (by simp)
      have htail : ∀ i < us.length, (hs.getD i []).length = us.length-i := by
        intro i hi
        have hh := hshape (i+1) (by simp; omega)
        simpa only [List.getD_cons_succ, List.length_cons, Nat.add_sub_add_right] using hh
      have hmap : (indexed offset (u :: us)).map
          (fun x => triangle offset (h :: hs) offset x.1) = h := by
        have he : ∀ x ∈ indexed offset (u :: us),
            triangle offset (h :: hs) offset x.1 = h.getD (x.1-offset) [] := by
          intro x hx
          simp only [triangle, if_pos (lower_bound offset _ x hx), Nat.sub_self, List.getD_cons_zero]
        rw [List.map_congr_left he]
        exact map_getD h (u :: us) offset hfirst
      simp only [indexed, groupRows, rows]
      change (u, (indexed offset (u :: us)).map Prod.snd,
        (indexed offset (u :: us)).map (fun x => triangle offset (h :: hs) offset x.1)) ::
        groupRows (triangle offset (h :: hs)) (indexed (offset+1) us) = _
      rw [map_snd, hmap]
      congr 1
      rw [groupRows_congr _ (triangle (offset+1) hs)]
      · exact ih (offset+1) hs (by simpa using hlen) htail
      · intro a ha b hb
        exact triangle_tail offset h hs _ _ (lower_bound _ _ _ ha) (lower_bound _ _ _ hb)

#print axioms binding
end LeanFar.FastBinding
