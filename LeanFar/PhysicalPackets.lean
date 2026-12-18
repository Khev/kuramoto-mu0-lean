import LeanFar.PhysicalReadCheck
import LeanFar.FiniteModel

/-! Finite frozen raw packets. Every acceptance field is a finite syntax or rational check. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar

structure ReadRow where
  row : QLin
  hints : List (RawCoord × Nat)
  deriving DecidableEq, Repr

def ReadRow.index (r : ReadRow) (c : RawCoord) : Nat :=
  ((r.hints.find? fun t => t.1 = c).map Prod.snd).getD 0

def ReadRow.check (table : List RawCoord) (r : ReadRow) (form : RawForm) : Bool :=
  checkFormReads table r.index form && checkQEq r.row (readForm r.index form)

def ReadRow.binding (table : List RawCoord) (r : ReadRow) (form : RawForm)
    (h : r.check table form = true) : FormBinding table r.row form := by
  have hh : checkFormReads table r.index form = true ∧ checkQEq r.row (readForm r.index form) = true := by
    simpa only [ReadRow.check,Bool.and_eq_true] using h
  exact FormBinding.of_check table r.index r.row form hh.1 hh.2

structure FrozenEquation (table : List RawCoord) where
  recipe : EquationRecipe
  data : ReadRow
  checked : data.check table recipe.form = true

structure FrozenScalar (table : List RawCoord) (box : MomentBox) where
  recipe : PhysicalScalar
  valid : recipe.Valid box
  data : ReadRow
  checked : data.check table (recipe.form box) = true

structure FrozenGram (table : List RawCoord) (box : MomentBox) where
  dimension : Nat
  recipe : PhysicalGram
  valid : recipe.Valid box
  data : List (List ReadRow)
  checked : ((List.range dimension).all fun i => (List.range dimension).all fun j =>
    ((data.getD i []).getD j ⟨[],[]⟩).check table (recipe.form box i j)) = true

def FrozenGram.row {table : List RawCoord} {box : MomentBox} (g : FrozenGram table box)
    (i j : Nat) : QLin :=
  if i < g.dimension ∧ j < g.dimension then ((g.data.getD i []).getD j ⟨[],[]⟩).row else []

def FrozenGram.binding {table : List RawCoord} {box : MomentBox} (g : FrozenGram table box)
    (i j : Nat) : FormBinding table (g.row i j) ((PhysicalGram.cut g.dimension g.recipe).form box i j) := by
  by_cases h : i < g.dimension ∧ j < g.dimension
  · simp only [FrozenGram.row,PhysicalGram.form,cutForm,if_pos h]
    exact ReadRow.binding table _ _ (List.all_eq_true.mp
      (List.all_eq_true.mp g.checked i (List.mem_range.mpr h.1)) j (List.mem_range.mpr h.2))
  · simp only [FrozenGram.row,PhysicalGram.form,cutForm,if_neg h]
    exact ⟨fun _ => 0,by simp,by rfl⟩

structure FrozenRaw (table : List RawCoord) (box : MomentBox) where
  equations : List (FrozenEquation table)
  scalars : List (FrozenScalar table box)
  grams : List (FrozenGram table box)

def FrozenRaw.source {table : List RawCoord} {box : MomentBox} (r : FrozenRaw table box) : QModel where
  equations i := match r.equations[i]? with | none => [] | some p => p.data.row
  inequalities i := match r.scalars[i]? with | none => [] | some p => p.data.row
  grams g i j := match r.grams[g]? with | none => [] | some p => p.row i j

def FrozenRaw.certificate {table : List RawCoord} {box : MomentBox} (r : FrozenRaw table box) :
    RawModelCertificate box table r.source where
  equations i := match r.equations[i]? with | none => .zero | some p => p.recipe
  scalars i := match r.scalars[i]? with | none => .base (.constant 0) | some p => p.recipe
  grams g := match r.grams[g]? with
    | none => .cut 0 (.base (.atom (.phase [])))
    | some p => .cut p.dimension p.recipe
  scalarValid := by
    intro i
    cases he : r.scalars[i]? with
    | none => simp only [he]; change (0:ℚ) ≤ 0; exact le_refl 0
    | some p => simp only [he]; exact p.valid
  gramValid := by
    intro g
    cases he : r.grams[g]? with
    | none => simp only [he]; trivial
    | some p => simp only [he]; exact p.valid
  equationBinding := by
    intro i
    cases he : r.equations[i]? with
    | none => simp only [FrozenRaw.source,he,EquationRecipe.form]; exact ⟨fun _ => 0,by simp,by rfl⟩
    | some p => simp only [FrozenRaw.source,he]; exact p.data.binding table _ p.checked
  scalarBinding := by
    intro i
    cases he : r.scalars[i]? with
    | none =>
      simp only [FrozenRaw.source,he,PhysicalScalar.form,ScalarRecipe.form,formConst]
      exact ⟨fun _ => 2,by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        subst t
        exact RawReads.one _ (by decide +kernel),by decide +kernel⟩
    | some p => simp only [FrozenRaw.source,he]; exact p.data.binding table _ p.checked
  gramBinding := by
    intro g i j
    cases he : r.grams[g]? with
    | none =>
      simp only [FrozenRaw.source,he,PhysicalGram.form,cutForm]
      simp only [Nat.not_lt_zero,false_and,if_false]
      exact ⟨fun _ => 0,by simp,by rfl⟩
    | some p => simp only [FrozenRaw.source,he]; exact p.binding i j

#print axioms FrozenRaw.certificate
end Kuramoto.Mu0.LeanFar
