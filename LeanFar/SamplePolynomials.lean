import LeanFar.SampleMoments
import LeanFar.PhysicalRecipes

/-! Independent-sample Fourier polynomial Grams; frozen instances need readers. -/
namespace Kuramoto.Mu0.LeanFar
open Finset ComplexConjugate
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)
lemma sample_psd_sum {I F : Type} (S : Finset I) (H : I → F → F → ℝ)
    (h : ∀ p ∈ S, Far.PSDk (H p)) : Far.PSDk (fun i j => ∑ p ∈ S, H p i j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro l
    induction l with
    | nil => exact le_refl 0
    | cons x xs ih => simpa [Far.qf] using ih
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact psd_add (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

abbrev SamplePolynomial := List SampleTerm
noncomputable def samplePolynomialValue (n : Nat) (f : SamplePolynomial) (u : Fin n → V) : ℂ :=
  (f.map fun t => sampleTermValue s n t u).sum

def samplePolynomialForm (n : Nat) (f g : SamplePolynomial) : RawForm :=
  f.flatMap fun a => g.flatMap fun b => sampleTermForm n a b

lemma samplePolynomialForm_mean (n : Nat) (f g : SamplePolynomial) :
    formValue s (samplePolynomialForm n f g) =
      ((∑ u : Fin n → V, conj (samplePolynomialValue s n f u)*samplePolynomialValue s n g u)/s.nn^n).re := by
  induction f with
  | nil => simp [samplePolynomialForm,formValue,samplePolynomialValue]
  | cons a f ih =>
    simp only [samplePolynomialForm,List.flatMap_cons,formValue_append] at ih ⊢
    rw [ih]
    have hg : formValue s (g.flatMap fun b => sampleTermForm n a b) =
        ((∑ u : Fin n → V, conj (sampleTermValue s n a u)*samplePolynomialValue s n g u)/s.nn^n).re := by
      clear ih f
      induction g with
      | nil => simp [formValue,samplePolynomialValue]
      | cons b g ihg =>
        rw [List.flatMap_cons,formValue_append,sampleTermForm_mean,ihg]
        simp only [samplePolynomialValue,List.map_cons,List.sum_cons,mul_add,
          Finset.sum_add_distrib,add_div,Complex.add_re]
    rw [hg]
    simp only [samplePolynomialValue,List.map_cons,List.sum_cons,map_add,add_mul,
      Finset.sum_add_distrib,add_div,Complex.add_re]

lemma samplePolynomialForm_psd (n : Nat) (fs : List SamplePolynomial) :
    Far.PSDk (fun i j : Nat => formValue s
      (samplePolynomialForm n (fs.getD i []) (fs.getD j []))) := by
  simp only [samplePolynomialForm_mean]
  have hp : Far.PSDk (fun i j : Nat => ∑ u : Fin n → V,
      (conj (samplePolynomialValue s n (fs.getD i []) u)*
        samplePolynomialValue s n (fs.getD j []) u).re) := by
    apply sample_psd_sum
    intro u _
    exact phase_psd (fun i => samplePolynomialValue s n (fs.getD i []) u)
  have hn : 0 < (Fintype.card V:ℝ)^n := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have he : (fun i j : Nat =>
      ((∑ u : Fin n → V, conj (samplePolynomialValue s n (fs.getD i []) u)*
        samplePolynomialValue s n (fs.getD j []) u)/s.nn^n).re) =
      (fun i j => (1/(Fintype.card V:ℝ)^n)*∑ u : Fin n → V,
        (conj (samplePolynomialValue s n (fs.getD i []) u)*
          samplePolynomialValue s n (fs.getD j []) u).re) := by
    funext i j
    rw [show s.nn^n = (((Fintype.card V:ℝ)^n:ℝ):ℂ) by simp [Far.St.nn]]
    rw [Complex.div_ofReal_re,Complex.re_sum]
    ring
  rw [he]
  exact hp.smul (le_of_lt (one_div_pos.mpr hn))

#print axioms samplePolynomialForm_mean
#print axioms samplePolynomialForm_psd
end Kuramoto.Mu0.LeanFar
