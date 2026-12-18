import LeanFar.PhysicalCompiled

/-! PROVED: finite triangular compiler checks extend to the padded natural-index kernel. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar LeanBench LeanBench.Sound

def triangularKernel (rows : List (List Lin)) (i j : Nat) : Lin :=
  if i ≤ j then (rows.getD i []).getD (j-i) [] else (rows.getD j []).getD (i-j) []

lemma triangular_zero (rows : List (List Lin)) (n : Nat)
    (hlen : rows.length ≤ n)
    (hrows : (List.range n).all (fun i => decide ((rows.getD i []).length ≤ n-i)) = true)
    (i j : Nat) (hout : ¬ (i < n ∧ j < n)) : triangularKernel rows i j = [] := by
  have rowlen (a : Nat) (ha : a < n) : (rows.getD a []).length ≤ n-a :=
    of_decide_eq_true (List.all_eq_true.mp hrows a (List.mem_range.mpr ha))
  unfold triangularKernel
  split_ifs with hij
  · by_cases hi : i < n
    · apply List.getD_eq_default
      have hl := rowlen i hi
      omega
    · rw [List.getD_eq_default _ _ (by omega : rows.length ≤ i)]
      rfl
  · by_cases hj : j < n
    · apply List.getD_eq_default
      have hl := rowlen j hj
      omega
    · rw [List.getD_eq_default _ _ (by omega : rows.length ≤ j)]
      rfl

instance clearedDecidable (scale : ℚ) (source : QLin) (target : Lin) : Decidable (Cleared scale source target) :=
  inferInstanceAs (Decidable (checkQEq (asRational target) (qscale scale source) = true))

def CompiledGram.of_checks {table : List RawCoord} {box : MomentBox}
    (transport : Nat → QLin) (scale : ℚ) (raw : FrozenGram table box)
    (rows : List (List Lin)) (hlen : rows.length ≤ raw.dimension)
    (hrows : (List.range raw.dimension).all (fun i => decide ((rows.getD i []).length ≤ raw.dimension-i)) = true)
    (hcheck : (List.range raw.dimension).all (fun i => (List.range raw.dimension).all (fun j =>
      decide (Cleared scale (substitute transport (raw.row i j)) (triangularKernel rows i j)))) = true) :
    CompiledGram table box transport scale where
  raw := raw
  target := triangularKernel rows
  checked := by
    intro i j
    by_cases h : i < raw.dimension ∧ j < raw.dimension
    · exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hcheck i (List.mem_range.mpr h.1)) j (List.mem_range.mpr h.2))
    · rw [triangular_zero rows raw.dimension hlen hrows i j h]
      simp only [FrozenGram.row,if_neg h,substitute,List.flatMap_nil]
      exact empty_cleared scale

#print axioms CompiledGram.of_checks
end Kuramoto.Mu0.LeanFar
