import LeanFar.Frozen.LowProofs.SymmetricCompiler

namespace Kuramoto.Mu0.LeanFar.Frozen.LowProofs
open _root_.LeanFar LeanBench LeanBench.Sound

def decodePackedRow (catalog : Nat → ℚ) (radix base : Nat) : Nat → Nat → QLin
  | 0, _ => []
  | fuel+1, word => if word = 0 then [] else
    let token := word % base - 1
    (catalog (token / radix), token % radix) :: decodePackedRow catalog radix base fuel (word / base)

def packedWord (codes : List (List Nat)) (i j : Nat) : Nat :=
  if i ≤ j then (codes.getD i []).getD (j-i) 0 else (codes.getD j []).getD (i-j) 0

def packedTriangular (catalog : Nat → ℚ) (radix base fuel : Nat)
    (codes : List (List Nat)) (i j : Nat) : QLin :=
  decodePackedRow catalog radix base fuel (packedWord codes i j)

theorem packedTriangular_symmetric (catalog : Nat → ℚ) (radix base fuel : Nat)
    (codes : List (List Nat)) (i j : Nat) :
    packedTriangular catalog radix base fuel codes i j = packedTriangular catalog radix base fuel codes j i := by
  unfold packedTriangular packedWord
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have he : i = j := by omega
      subst j
      rfl
    · simp only [if_pos hij, if_neg hji]
  · have hji : j ≤ i := by omega
    simp only [if_neg hij, if_pos hji]

theorem packed_range_map_getD {α : Type} (f : Nat → α) (n j : Nat) (d : α) (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem raw_symmetric_of_packed_rows {table : List RawCoord} {box : MomentBox}
    (raw : FrozenGram table box) (catalog : Nat → ℚ) (radix base fuel : Nat)
    (codes : List (List Nat))
    (binding : ∀ i, i < raw.dimension →
      (raw.data.getD i []).map ReadRow.row =
        (List.range raw.dimension).map (fun j => packedTriangular catalog radix base fuel codes i j)) :
    ∀ i j, raw.row i j = raw.row j i := by
  have entry (i j : Nat) (hi : i < raw.dimension) (hj : j < raw.dimension) :
      raw.row i j = packedTriangular catalog radix base fuel codes i j := by
    have he := congrArg (fun row : List QLin => row.getD j []) (binding i hi)
    have hm : ((raw.data.getD i []).map ReadRow.row).getD j [] =
        ((raw.data.getD i []).getD j ⟨[], []⟩).row :=
      map_getD ReadRow.row (raw.data.getD i []) j ⟨[], []⟩
    rw [hm, packed_range_map_getD _ _ _ _ hj] at he
    simpa only [FrozenGram.row, if_pos (And.intro hi hj)] using he
  intro i j
  by_cases h : i < raw.dimension ∧ j < raw.dimension
  · rw [entry i j h.1 h.2, entry j i h.2 h.1]
    exact packedTriangular_symmetric catalog radix base fuel codes i j
  · have hji : ¬ (j < raw.dimension ∧ i < raw.dimension) := by omega
    simp only [FrozenGram.row, if_neg h, if_neg hji]

#print axioms raw_symmetric_of_packed_rows
end Kuramoto.Mu0.LeanFar.Frozen.LowProofs
