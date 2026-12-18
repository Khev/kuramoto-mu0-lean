import LeanFar.IndependentGrams

/-! PROVED: finite exact syntax equality caches. The original polynomial form
and its original physical PSD proof are unchanged. -/
namespace Kuramoto.Mu0.LeanFar

def boundedFormKernel (n : Nat) (forms : List (List RawForm)) (i j : Nat) : RawForm :=
  if i < n ∧ j < n then (forms.getD i []).getD j [] else []

lemma IndependentGram.form_eq_of_finite_cache (a : IndependentGram) (n : Nat)
    (forms : List (List RawForm)) (hlen : a.features.length = n)
    (checked : ((List.range n).all fun i => (List.range n).all fun j =>
      decide (a.form i j = boundedFormKernel n forms i j)) = true) :
    a.form = boundedFormKernel n forms := by
  have hflat (f : SamplePolynomial) : f.flatMap (fun _ => ([] : RawForm)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  funext i j
  by_cases h : i < n ∧ j < n
  · exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp checked i (List.mem_range.mpr h.1)) j (List.mem_range.mpr h.2))
  · rw [boundedFormKernel,if_neg h]
    have ho : n ≤ i ∨ n ≤ j := by omega
    rcases ho with hi | hj
    · have he : a.features.getD i [] = [] := List.getD_eq_default _ _ (by omega)
      simp only [IndependentGram.form,he]
      simp [samplePolynomialForm,collapseForm,formScale,hflat]
    · have he : a.features.getD j [] = [] := List.getD_eq_default _ _ (by omega)
      simp only [IndependentGram.form,he]
      simp [samplePolynomialForm,collapseForm,formScale,hflat]

#print axioms IndependentGram.form_eq_of_finite_cache
end Kuramoto.Mu0.LeanFar
