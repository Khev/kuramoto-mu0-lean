import LeanFar.CachedPackets

/-! Reuse an accepted finite raw check through explicit syntax equalities. -/
namespace Kuramoto.Mu0.LeanFar

def FrozenGram.of_reused_check {oldTable : List RawCoord} {oldBox : MomentBox}
    (source : FrozenGram oldTable oldBox) (table : List RawCoord) (box : MomentBox)
    (n : Nat) (recipe : PhysicalGram) (valid : recipe.Valid box)
    (data : List (List ReadRow))
    (table_eq : oldTable = table) (dimension_eq : source.dimension = n)
    (data_eq : source.data = data)
    (form_eq : source.recipe.form oldBox = recipe.form box) : FrozenGram table box where
  dimension := n
  recipe := recipe
  valid := valid
  data := data
  checked := by
    simpa only [table_eq,dimension_eq,data_eq,form_eq] using source.checked

#print axioms FrozenGram.of_reused_check
end Kuramoto.Mu0.LeanFar
