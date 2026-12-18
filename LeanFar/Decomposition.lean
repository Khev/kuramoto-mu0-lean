import LeanFar.Grouped

/-! PROVED: finite-sum interchange from grouped columns to original Gram Terms.
This is independent of every certificate's integer values. -/
open Finset
namespace LeanFar
open LeanBench LeanBench.Sound

lemma certificateForms_value (m : Model) (v : Nat → ℝ) (ts : List Term) :
    formsValue v (certificateForms m ts) =
      (ts.map fun t => formsValue v (termForms m t)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [certificateForms,List.flatMap_cons,formsValue_append]
    simp only [List.map_cons,List.sum_cons]
    exact congrArg (fun x => formsValue v (termForms m t)+x) ih

lemma list_sum_range (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

def columnFactor (fs : List (Nat × List Int)) (t : Nat) : List Feature :=
  fs.map fun a => (a.1,a.2.getD t 0)

def groupTerms (g E : Nat) (fs : List (Nat × List Int)) (rank : Nat) : List Term :=
  (List.range rank).map fun t => Term.gram g E (columnFactor fs t)

lemma qf_comap {F G : Type} (H : F → F → ℝ) (f : G → F) (l : List (G × ℝ)) :
    Kuramoto.Far.qf (fun x y => H (f x) (f y)) l =
      Kuramoto.Far.qf H (l.map fun x => (f x.1,x.2)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [Kuramoto.Far.qf,ih,Function.comp_def]

lemma columnFactor_value (v : Nat → ℝ) (H : Kernel)
    (fs : List (Nat × List Int)) (t : Nat) :
    quadratic v H (columnFactor fs t) =
      Kuramoto.Far.qf (fun a b : Nat × List Int => kernelValue v H a.1 b.1)
        (fs.map fun a => (a,(a.2.getD t 0:ℝ))) := by
  rw [qf_comap]
  simp only [quadratic,columnFactor,List.map_map,Function.comp_def]

/-- PROVED: no original integer ray expansion is needed in generated source. -/
theorem groupTerms_decomposition (m : Model) (v : Nat → ℝ) (g E rank : Nat)
    (fs : List (Nat × List Int)) (hlen : ∀ a ∈ fs, a.2.length ≤ rank) :
    formsValue v (certificateForms m (groupTerms g E fs rank)) =
      (E:ℝ)*groupedKernelValue v (m.grams g) fs := by
  rw [certificateForms_value]
  simp only [groupTerms,List.map_map,Function.comp_def,termForms,scaleForms_value,
    expandQuad_value,Int.cast_natCast]
  rw [list_sum_range]
  unfold groupedKernelValue
  rw [grouped_eq _ _ fs rank hlen]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [columnFactor_value]

#print axioms groupTerms_decomposition
end LeanFar
