import LeanFar.PhysicalScalars

/-! PROVED: the complete typed graph-law -> selected moment-model lift.
The finite data obligations are readers, rational coefficient checks, recipe
validity and compiler bindings. No physical feasibility premise is stored. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

inductive EquationRecipe where
  | zero
  | torque (k : Int) (ks : List Int)
  | scale (c : ℚ) (a : EquationRecipe)
  | add (a b : EquationRecipe)
  | localize (k : Int) (a : EquationRecipe)
  deriving DecidableEq, Repr

def EquationRecipe.form : EquationRecipe → RawForm
  | .zero => []
  | .torque k ks => [(1,.edge (k+1) (-1) ks),(-1,.edge (k-1) 1 ks)]
  | .scale c a => formScale c a.form
  | .add a b => a.form ++ b.form
  | .localize k a => formLocalize k a.form
lemma EquationRecipe.vanishes (a : EquationRecipe) : formValue s a.form = 0 := by
  induction a with
  | zero => rfl
  | torque k ks =>
    simp [EquationRecipe.form,formValue,RawCoord.value,s.torque_eq]
  | scale c a ih => rw [EquationRecipe.form,formValue_scale,ih,mul_zero]
  | add a b iha ihb => rw [EquationRecipe.form,formValue_append,iha,ihb,add_zero]
  | localize k a ih => rw [EquationRecipe.form,formValue_localize,ih,mul_zero]

structure FormBinding (table : List RawCoord) (row : QLin) (form : RawForm) where
  index : RawCoord → Nat
  reads : ∀ t ∈ form, RawReads table (index t.2) t.2
  coefficients : checkQEq row (readForm index form) = true
lemma FormBinding.value (table : List RawCoord) (row : QLin) (form : RawForm)
    (b : FormBinding table row form) :
    qev (rawTableValue s table) row = formValue s form :=
  checked_form_value s table b.index form row b.reads b.coefficients

structure RawModelCertificate (box : MomentBox) (table : List RawCoord) (source : QModel) where
  equations : Nat → EquationRecipe
  scalars : Nat → PhysicalScalar
  grams : Nat → PhysicalGram
  scalarValid : ∀ i, (scalars i).Valid box
  gramValid : ∀ g, (grams g).Valid box
  equationBinding : ∀ i, FormBinding table (source.equations i) (equations i).form
  scalarBinding : ∀ i, FormBinding table (source.inequalities i) ((scalars i).form box)
  gramBinding : ∀ g i j, FormBinding table (source.grams g i j) ((grams g).form box i j)

lemma RawModelCertificate.feasible (box : MomentBox) (table : List RawCoord) (source : QModel)
    (c : RawModelCertificate box table source) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    QFeasible source (rawTableValue s table) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [(c.equationBinding i).value s]
    exact (c.equations i).vanishes s
  · intro i
    rw [(c.scalarBinding i).value s]
    exact (c.scalars i).nonneg s box hb hd hD (c.scalarValid i)
  · intro g
    have he : (fun i j => qev (rawTableValue s table) (source.grams g i j)) =
        (fun i j => formValue s ((c.grams g).form box i j)) := by
      funext i j
      exact (c.gramBinding g i j).value s
    rw [he]
    exact (c.grams g).psd s box hb hd hD (c.gramValid g)

/-- All proof fields mention finite syntax, rational arithmetic or table readers;
none asserts that a graph state is feasible. -/
structure PhysicalLift (box : MomentBox) (target : Model) where
  coordinates : PhysicalCoordinates box
  source : QModel
  necessity : RawModelCertificate box (coordinates.bindings.map Prod.fst) source
  compilation : SelectedCompilation source target (forwardTable coordinates.bindings)

/-- The physical assignment is constructed, including key 2 and absent entries. -/
lemma PhysicalLift.feasible (box : MomentBox) (target : Model) (c : PhysicalLift box target)
    (hb : BoxHolds s box) (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    Feasible target (fiberTableValue s c.coordinates.fibers) := by
  exact c.compilation.feasible _ _ (c.necessity.feasible s box _ _ hb hd hD)
    (fiberTable_one s c.coordinates.fibers) (c.coordinates.bound s box hb)
    (c.coordinates.binding s box hb)

/-- Exact semantic exclusion for any concrete packet with a checked PhysicalLift. -/
theorem PhysicalLift.exclude (box : MomentBox) (target : Model) (c : PhysicalLift box target)
    (hinfeasible : ¬ ∃ v, Feasible target v) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) : False :=
  hinfeasible ⟨_,c.feasible s box target hb hd hD⟩

#print axioms RawModelCertificate.feasible
#print axioms PhysicalLift.feasible
#print axioms PhysicalLift.exclude
end Kuramoto.Mu0.LeanFar
