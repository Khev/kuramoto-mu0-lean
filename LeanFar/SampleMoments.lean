import LeanFar.PhysicalForms

/-! PROVED after validation: independent-sample Fourier monomials.
This helper is separate from the frozen production grammar. -/
namespace Kuramoto.Mu0.LeanFar
open Finset ComplexConjugate
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

noncomputable def sampleMonomial (n : Nat) (powers : List Int) (u : Fin n → V) : ℂ :=
  ∏ i : Fin n, s.e (powers.getD i.val 0) (u i)

lemma sampleMonomial_sum (n : Nat) (powers : List Int) :
    (∑ u : Fin n → V, sampleMonomial s n powers u) =
      s.nn^n*marks s (List.ofFn fun i : Fin n => powers.getD i.val 0) := by
  simp only [sampleMonomial]
  rw [← Fintype.prod_sum]
  simp only [sum_e_eq s]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [marks,List.map_ofFn,List.prod_ofFn,Function.comp_def]

lemma sampleMonomial_conj_mul (n : Nat) (a b : List Int) (u : Fin n → V) :
    conj (sampleMonomial s n a u)*sampleMonomial s n b u =
      ∏ i : Fin n, s.e (b.getD i.val 0-a.getD i.val 0) (u i) := by
  simp only [sampleMonomial,map_prod,← Finset.prod_mul_distrib,Far.St.conj_mul_e]

lemma sampleMonomial_cross_sum (n : Nat) (a b : List Int) :
    (∑ u : Fin n → V, conj (sampleMonomial s n a u)*sampleMonomial s n b u) =
      s.nn^n*marks s (List.ofFn fun i : Fin n => b.getD i.val 0-a.getD i.val 0) := by
  simp only [sampleMonomial_conj_mul]
  rw [← Fintype.prod_sum]
  simp only [sum_e_eq s]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [marks,List.map_ofFn,List.prod_ofFn,Function.comp_def]

abbrev SampleTerm := ℚ × List Int × List Int
noncomputable def sampleTermValue (n : Nat) (t : SampleTerm) (u : Fin n → V) : ℂ :=
  (t.1:ℂ)*sampleMonomial s n t.2.1 u*marks s t.2.2

def sampleTermForm (n : Nat) (a b : SampleTerm) : RawForm :=
  [(a.1*b.1,.vertex ((List.ofFn fun i : Fin n => b.2.1.getD i.val 0-a.2.1.getD i.val 0) ++
    a.2.2.map Neg.neg ++ b.2.2))]

lemma sampleTermForm_mean (n : Nat) (a b : SampleTerm) :
    formValue s (sampleTermForm n a b) =
      ((∑ u : Fin n → V, conj (sampleTermValue s n a u)*sampleTermValue s n b u)/s.nn^n).re := by
  have hn : s.nn^n ≠ 0 := pow_ne_zero _ s.nn_ne
  have hterm (u : Fin n → V) : conj (sampleTermValue s n a u)*sampleTermValue s n b u =
      ((a.1*b.1:ℚ):ℂ)*(conj (sampleMonomial s n a.2.1 u)*sampleMonomial s n b.2.1 u)*
        (conj (marks s a.2.2)*marks s b.2.2) := by
    simp only [sampleTermValue,map_mul,map_ratCast,Rat.cast_mul]
    ring
  simp only [hterm,← Finset.sum_mul,← Finset.mul_sum,sampleMonomial_cross_sum]
  rw [show (((a.1*b.1:ℚ):ℂ)*(s.nn^n*marks s (List.ofFn fun i : Fin n =>
      b.2.1.getD i.val 0-a.2.1.getD i.val 0))*(conj (marks s a.2.2)*marks s b.2.2))/s.nn^n =
      (((a.1*b.1:ℚ):ℂ)*marks s (List.ofFn fun i : Fin n =>
        b.2.1.getD i.val 0-a.2.1.getD i.val 0))*(conj (marks s a.2.2)*marks s b.2.2) by field_simp]
  simp only [sampleTermForm,formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,RawCoord.value,marks_append,← marks_conj,Rat.cast_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ratCast_re,Complex.ratCast_im]
  ring

#print axioms sampleMonomial_sum
#print axioms sampleMonomial_cross_sum
#print axioms sampleTermForm_mean
end Kuramoto.Mu0.LeanFar
