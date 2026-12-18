import LeanFar.ScaledTransport

namespace Kuramoto.Mu0.LeanFar.Frozen.LowProofs
open _root_.LeanFar LeanBench LeanBench.Sound

theorem triangular_symmetric (rows : List (List Lin)) (i j : Nat) :
    triangularKernel rows i j = triangularKernel rows j i := by
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have he : i = j := by omega
      subst j
      rfl
    · simp only [triangularKernel, if_pos hij, if_neg hji]
  · have hji : j ≤ i := by omega
    simp only [triangularKernel, if_neg hij, if_pos hji]

theorem row_symmetric_of_checks {table : List RawCoord} {box : MomentBox}
    (raw : FrozenGram table box)
    (checked : ((List.range raw.dimension).all fun i =>
      (List.range raw.dimension).all fun j => decide (raw.row i j = raw.row j i)) = true) :
    ∀ i j, raw.row i j = raw.row j i := by
  intro i j
  by_cases h : i < raw.dimension ∧ j < raw.dimension
  · exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp checked i (List.mem_range.mpr h.1)) j (List.mem_range.mpr h.2))
  · have hji : ¬ (j < raw.dimension ∧ i < raw.dimension) := by omega
    simp only [FrozenGram.row, if_neg h, if_neg hji]

theorem row_symmetric_of_same_data
    {oldTable table : List RawCoord} {oldBox box : MomentBox}
    (source : FrozenGram oldTable oldBox) (raw : FrozenGram table box)
    (hdim : source.dimension = raw.dimension) (hdata : source.data = raw.data)
    (hsym : ∀ i j, source.row i j = source.row j i) :
    ∀ i j, raw.row i j = raw.row j i := by
  intro i j
  simpa only [FrozenGram.row, hdim, hdata] using hsym i j

theorem all_pairs_of_upper (n : Nat) (p : Nat → Nat → Bool)
    (hsym : ∀ i j, p i j = p j i)
    (hu : ∀ i j, i < n → i ≤ j → j < n → p i j = true) :
    ((List.range n).all fun i => (List.range n).all fun j => p i j) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have hin := List.mem_range.mp hi
  have hjn := List.mem_range.mp hj
  by_cases hij : i ≤ j
  · exact hu i j hin hij hjn
  · rw [hsym i j]
    exact hu j i hjn (by omega) hin

theorem coefficient_checks_of_upper {table : List RawCoord} {box : MomentBox}
    (raw : FrozenGram table box) (rows : List (List Lin)) (frame : Nat → QLin)
    (hsym : ∀ i j, raw.row i j = raw.row j i)
    (hu : ∀ i j, i < raw.dimension → i ≤ j → j < raw.dimension →
      checkQEq (asRational (triangularKernel rows i j)) (substitute frame (raw.row i j)) = true) :
    ((List.range raw.dimension).all fun i => (List.range raw.dimension).all fun j =>
      checkQEq (asRational (triangularKernel rows i j)) (substitute frame (raw.row i j))) = true := by
  apply all_pairs_of_upper raw.dimension _ _ hu
  intro i j
  rw [triangular_symmetric rows i j, hsym i j]

def decodeRow (catalog : Nat → ℚ) (codes : List (Nat × Nat)) : QLin :=
  codes.map fun x => (catalog x.1, x.2)

def decodeMatrix (catalog : Nat → ℚ) (codes : List (List (List (Nat × Nat)))) :
    List (List QLin) := codes.map fun row => row.map (decodeRow catalog)

theorem map_getD {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem row_of_codes {table : List RawCoord} {box : MomentBox}
    (raw : FrozenGram table box) (catalog : Nat → ℚ)
    (codes : List (List (List (Nat × Nat))))
    (binding : raw.data.map (fun row => row.map ReadRow.row) = decodeMatrix catalog codes)
    (i j : Nat) :
    raw.row i j = if i < raw.dimension ∧ j < raw.dimension then
      decodeRow catalog ((codes.getD i []).getD j []) else [] := by
  unfold FrozenGram.row
  split_ifs with h
  · have he := congrArg (fun matrix : List (List QLin) => (matrix.getD i []).getD j []) binding
    have hl1 : (raw.data.map (fun row => row.map ReadRow.row)).getD i [] =
        (raw.data.getD i []).map ReadRow.row :=
      map_getD (fun row => row.map ReadRow.row) raw.data i []
    have hl2 : ((raw.data.getD i []).map ReadRow.row).getD j [] =
        ((raw.data.getD i []).getD j ⟨[], []⟩).row :=
      map_getD ReadRow.row (raw.data.getD i []) j ⟨[], []⟩
    have hr1 : (codes.map (fun row => row.map (decodeRow catalog))).getD i [] =
        (codes.getD i []).map (decodeRow catalog) :=
      map_getD (fun row => row.map (decodeRow catalog)) codes i []
    have hr2 : ((codes.getD i []).map (decodeRow catalog)).getD j [] =
        decodeRow catalog ((codes.getD i []).getD j []) :=
      map_getD (decodeRow catalog) (codes.getD i []) j []
    change ((raw.data.map (fun row => row.map ReadRow.row)).getD i []).getD j [] =
      ((codes.map (fun row => row.map (decodeRow catalog))).getD i []).getD j [] at he
    rw [hl1, hl2, hr1, hr2] at he
    exact he
  · rfl

theorem row_symmetric_of_codes {table : List RawCoord} {box : MomentBox}
    (raw : FrozenGram table box) (catalog : Nat → ℚ)
    (codes : List (List (List (Nat × Nat))))
    (binding : raw.data.map (fun row => row.map ReadRow.row) = decodeMatrix catalog codes)
    (checked : ((List.range raw.dimension).all fun i =>
      (List.range raw.dimension).all fun j =>
        decide ((codes.getD i []).getD j [] = (codes.getD j []).getD i [])) = true) :
    ∀ i j, raw.row i j = raw.row j i := by
  intro i j
  by_cases h : i < raw.dimension ∧ j < raw.dimension
  · have hji : j < raw.dimension ∧ i < raw.dimension := ⟨h.2, h.1⟩
    have he := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp checked i (List.mem_range.mpr h.1)) j (List.mem_range.mpr h.2))
    rw [row_of_codes raw catalog codes binding i j, row_of_codes raw catalog codes binding j i,
      if_pos h, if_pos hji, he]
  · have hji : ¬ (j < raw.dimension ∧ i < raw.dimension) := by omega
    rw [row_of_codes raw catalog codes binding i j, row_of_codes raw catalog codes binding j i,
      if_neg h, if_neg hji]

#print axioms coefficient_checks_of_upper
#print axioms row_symmetric_of_same_data
#print axioms row_symmetric_of_codes
end Kuramoto.Mu0.LeanFar.Frozen.LowProofs
