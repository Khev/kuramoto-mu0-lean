import LeanFar.CachedPackets

/-! CERTIFIED proposal: scale a finite substitution table once, preserving every
original coefficient check and the existing physical certificate structures. -/
namespace Kuramoto.Mu0.LeanFar.ScaledTransport
open _root_.LeanFar LeanBench LeanBench.Sound

lemma scale_append (D : ℚ) (a b : QLin) :
    qscale D (a ++ b) = qscale D a ++ qscale D b := by
  exact List.map_append

lemma scale_comm (D c : ℚ) (a : QLin) :
    qscale D (qscale c a) = qscale c (qscale D a) := by
  simp only [qscale, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x hx
  apply Prod.ext
  · dsimp
    ring
  · rfl

lemma substitute_scaled (D : ℚ) (table frame : Nat → QLin)
    (h : ∀ k, qscale D (table k) = frame k) (row : QLin) :
    qscale D (substitute table row) = substitute frame row := by
  induction row with
  | nil => rfl
  | cons x xs ih =>
    change qscale D (qscale x.1 (table x.2) ++ substitute table xs) =
      qscale x.1 (frame x.2) ++ substitute frame xs
    rw [scale_append, scale_comm, h, ih]

lemma cleared_of_frame (D : ℚ) (table frame : Nat → QLin)
    (h : ∀ k, qscale D (table k) = frame k) (row : QLin) (target : Lin)
    (hc : checkQEq (asRational target) (substitute frame row) = true) :
    Cleared D (substitute table row) target := by
  unfold Cleared
  rw [substitute_scaled D table frame h]
  exact hc

def compiledGram {table : List RawCoord} {box : MomentBox}
    (transport cache frame : Nat → QLin) (he : transport = cache) (scale : ℚ)
    (hf : ∀ k, qscale scale (cache k) = frame k)
    (raw : FrozenGram table box) (rows : List (List Lin))
    (hlen : rows.length ≤ raw.dimension)
    (hrows : (List.range raw.dimension).all (fun i => decide ((rows.getD i []).length ≤ raw.dimension-i)) = true)
    (hcheck : (List.range raw.dimension).all (fun i => (List.range raw.dimension).all (fun j =>
      checkQEq (asRational (triangularKernel rows i j)) (substitute frame (raw.row i j)))) = true) :
    CompiledGram table box transport scale where
  raw := raw
  target := triangularKernel rows
  checked := by
    intro i j
    rw [he]
    apply cleared_of_frame scale cache frame hf
    by_cases h : i < raw.dimension ∧ j < raw.dimension
    · exact List.all_eq_true.mp (List.all_eq_true.mp hcheck i (List.mem_range.mpr h.1))
        j (List.mem_range.mpr h.2)
    · rw [triangular_zero rows raw.dimension hlen hrows i j h]
      simp only [FrozenGram.row, if_neg h, substitute, List.flatMap_nil, asRational, List.map_nil]
      rfl

#print axioms substitute_scaled
#print axioms compiledGram
end Kuramoto.Mu0.LeanFar.ScaledTransport
