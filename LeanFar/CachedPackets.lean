import LeanFar.PhysicalTriangular

/-! PROVED: optional finite-lookup caches preserve the original certificate types. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar LeanBench LeanBench.Sound

def cachedReadCheck (lookup : Nat → Option RawCoord) (key : Nat) (c : RawCoord) : Bool :=
  if key = 2 then decide (c.Same (.vertex [])) else
  if 3 ≤ key then
    match lookup (key-3) with
    | none => false
    | some d => decide (c.Same d) ||
      match c with
      | .vertex _ => false
      | .edge a b ms =>
        (if b = -1 then decide ((RawCoord.edge (a-2) 1 ms).Same d)
         else if b = 1 then decide ((RawCoord.edge (a+2) (-1) ms).Same d)
         else false)
  else false

lemma checkRawRead_cached (table : List RawCoord) (lookup : Nat → Option RawCoord)
    (he : (fun i => table[i]?) = lookup) (key : Nat) (c : RawCoord) :
    checkRawRead table key c = cachedReadCheck lookup key c := by
  change cachedReadCheck (fun i => table[i]?) key c = _
  rw [he]

def ReadRow.cachedCheck (lookup : Nat → Option RawCoord) (r : ReadRow) (form : RawForm) : Bool :=
  (form.all fun t => cachedReadCheck lookup (r.index t.2) t.2) &&
    checkQEq r.row (readForm r.index form)

lemma ReadRow.check_cached (table : List RawCoord) (lookup : Nat → Option RawCoord)
    (he : (fun i => table[i]?) = lookup) (r : ReadRow) (form : RawForm) :
    r.check table form = r.cachedCheck lookup form := by
  simp only [ReadRow.check,checkFormReads,ReadRow.cachedCheck,checkRawRead_cached table lookup he]

def FrozenGram.of_cached_reader (table : List RawCoord) (box : MomentBox)
    (n : Nat) (recipe : PhysicalGram) (valid : recipe.Valid box)
    (data : List (List ReadRow)) (lookup : Nat → Option RawCoord)
    (he : (fun i => table[i]?) = lookup)
    (checked : ((List.range n).all fun i => (List.range n).all fun j =>
      ((data.getD i []).getD j ⟨[],[]⟩).cachedCheck lookup (recipe.form box i j)) = true) :
    FrozenGram table box where
  dimension := n
  recipe := recipe
  valid := valid
  data := data
  checked := by simpa only [ReadRow.check_cached table lookup he] using checked

def CompiledGram.of_cached_transport {table : List RawCoord} {box : MomentBox}
    (transport cache : Nat → QLin) (he : transport = cache) (scale : ℚ)
    (raw : FrozenGram table box) (rows : List (List Lin))
    (hlen : rows.length ≤ raw.dimension)
    (hrows : (List.range raw.dimension).all (fun i => decide ((rows.getD i []).length ≤ raw.dimension-i)) = true)
    (hcheck : (List.range raw.dimension).all (fun i => (List.range raw.dimension).all (fun j =>
      decide (Cleared scale (substitute cache (raw.row i j)) (triangularKernel rows i j)))) = true) :
    CompiledGram table box transport scale where
  raw := raw
  target := triangularKernel rows
  checked := by
    intro i j
    rw [he]
    exact (CompiledGram.of_checks cache scale raw rows hlen hrows hcheck).checked i j

def FrozenScalar.of_cached_reader (table : List RawCoord) (box : MomentBox)
    (recipe : PhysicalScalar) (valid : recipe.Valid box) (data : ReadRow)
    (lookup : Nat → Option RawCoord) (he : (fun i => table[i]?) = lookup)
    (checked : data.cachedCheck lookup (recipe.form box) = true) : FrozenScalar table box where
  recipe := recipe
  valid := valid
  data := data
  checked := by simpa only [ReadRow.check_cached table lookup he] using checked

def FrozenEquation.of_cached_reader (table : List RawCoord) (recipe : EquationRecipe) (data : ReadRow)
    (lookup : Nat → Option RawCoord) (he : (fun i => table[i]?) = lookup)
    (checked : data.cachedCheck lookup recipe.form = true) : FrozenEquation table where
  recipe := recipe
  data := data
  checked := by simpa only [ReadRow.check_cached table lookup he] using checked

#print axioms FrozenGram.of_cached_reader
#print axioms CompiledGram.of_cached_transport
end Kuramoto.Mu0.LeanFar
