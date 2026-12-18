import LeanFar.SamplePolynomials
import LeanFar.FormCollapse

namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)
structure IndependentGram where
  samples : Nat
  features : List SamplePolynomial
  scale : ℚ
  deriving DecidableEq, Repr

def IndependentGram.form (a : IndependentGram) (i j : Nat) : RawForm :=
  formScale a.scale (collapseForm
    (samplePolynomialForm a.samples (a.features.getD i []) (a.features.getD j [])))

lemma IndependentGram.psd (a : IndependentGram) (ha : 0 ≤ a.scale) :
    Far.PSDk (fun i j => formValue s (a.form i j)) := by
  simp only [IndependentGram.form,formValue_scale,collapseForm_value]
  exact (samplePolynomialForm_psd s a.samples a.features).smul (by exact_mod_cast ha)

#print axioms IndependentGram.psd
end Kuramoto.Mu0.LeanFar
