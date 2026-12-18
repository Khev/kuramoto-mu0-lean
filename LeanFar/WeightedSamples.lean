import LeanFar.SamplePolynomials
import LeanFar.FormCollapse

namespace Kuramoto.Mu0.LeanFar
open Finset ComplexConjugate
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

inductive SampleWeightKind where
  | unit | edge | complement
  deriving DecidableEq, Repr

noncomputable def SampleWeightKind.weight : SampleWeightKind → V × V → ℝ
  | .unit, _ => 1
  | .edge, p => s.A p.1 p.2
  | .complement, p => 1-s.A p.1 p.2

lemma SampleWeightKind.weight_nonneg (w : SampleWeightKind) (p : V × V) :
    0 ≤ w.weight s p := by
  cases w
  · exact zero_le_one
  · exact s.nonneg _ _
  · exact sub_nonneg.mpr (s.le_one _ _)

noncomputable def SampleWeightKind.coefficient : SampleWeightKind → Int → Int → ℂ
  | .unit, a,b => s.rho a*s.rho b
  | .edge, a,b => s.N a b
  | .complement, a,b => s.rho a*s.rho b-s.N a b

lemma SampleWeightKind.edge_sum (w : SampleWeightKind) (a b : Int) :
    (∑ p : V × V, (w.weight s p:ℂ)*(s.e a p.1*s.e b p.2)) =
      s.nn^2*w.coefficient s a b := by
  have hu : (∑ p : V × V, s.e a p.1*s.e b p.2) = s.nn^2*(s.rho a*s.rho b) := by
    rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,sum_e_eq s,sum_e_eq s]
    ring
  have he : (∑ p : V × V, (s.A p.1 p.2:ℂ)*(s.e a p.1*s.e b p.2)) = s.nn^2*s.N a b := by
    rw [Fintype.sum_prod_type]
    rw [Far.St.N]
    field_simp [s.nn_ne]
  cases w with
  | unit => simpa only [SampleWeightKind.weight,SampleWeightKind.coefficient,Complex.ofReal_one,one_mul] using hu
  | edge => exact he
  | complement =>
    simp only [SampleWeightKind.weight,SampleWeightKind.coefficient,Complex.ofReal_sub,
      Complex.ofReal_one,sub_mul,one_mul,Finset.sum_sub_distrib,hu,he]
    ring

structure WeightedSampleTerm where
  coefficient : ℚ
  first : Int
  second : Int
  powers : List Int
  marks : List Int
  deriving DecidableEq, Repr

noncomputable def weightedTermValue (n : Nat) (t : WeightedSampleTerm)
    (p : (V × V) × (Fin n → V)) : ℂ :=
  (t.coefficient:ℂ)*(s.e t.first p.1.1*s.e t.second p.1.2)*
    sampleMonomial s n t.powers p.2*marks s t.marks

def weightedTermForm (w : SampleWeightKind) (n : Nat) (a b : WeightedSampleTerm) : RawForm :=
  let x := b.first-a.first
  let y := b.second-a.second
  let ms := (List.ofFn fun i : Fin n => b.powers.getD i.val 0-a.powers.getD i.val 0) ++
    crossMarks a.marks b.marks
  let c := a.coefficient*b.coefficient
  match w with
  | .unit => [(c,.vertex (x::y::ms))]
  | .edge => [(c,.edge x y ms)]
  | .complement => [(c,.vertex (x::y::ms)),(-c,.edge x y ms)]

lemma weightedTermForm_value (w : SampleWeightKind) (n : Nat) (a b : WeightedSampleTerm) :
    formValue s (weightedTermForm w n a b) =
      (((a.coefficient*b.coefficient:ℚ):ℂ)*w.coefficient s (b.first-a.first) (b.second-a.second)*
        marks s ((List.ofFn fun i : Fin n => b.powers.getD i.val 0-a.powers.getD i.val 0) ++
          crossMarks a.marks b.marks)).re := by
  cases w <;> simp [weightedTermForm,formValue,RawCoord.value,SampleWeightKind.coefficient,
    marks_cons,Complex.mul_re,Complex.mul_im] <;> ring

lemma weightedTermForm_mean (w : SampleWeightKind) (n : Nat) (a b : WeightedSampleTerm) :
    formValue s (weightedTermForm w n a b) =
      ((∑ p : (V × V) × (Fin n → V), (w.weight s p.1:ℂ)*
        (conj (weightedTermValue s n a p)*weightedTermValue s n b p))/s.nn^(n+2)).re := by
  let C : ℂ := ((a.coefficient*b.coefficient:ℚ):ℂ)*(conj (marks s a.marks)*marks s b.marks)
  have ht (p : (V × V) × (Fin n → V)) : (w.weight s p.1:ℂ)*
      (conj (weightedTermValue s n a p)*weightedTermValue s n b p) =
      C*((w.weight s p.1:ℂ)*(s.e (b.first-a.first) p.1.1*s.e (b.second-a.second) p.1.2))*
        (conj (sampleMonomial s n a.powers p.2)*sampleMonomial s n b.powers p.2) := by
    have hbase : (w.weight s p.1:ℂ)*
        (conj (weightedTermValue s n a p)*weightedTermValue s n b p) =
        C*(w.weight s p.1:ℂ)*(conj (s.e a.first p.1.1)*s.e b.first p.1.1)*
          (conj (s.e a.second p.1.2)*s.e b.second p.1.2)*
          (conj (sampleMonomial s n a.powers p.2)*sampleMonomial s n b.powers p.2) := by
      simp only [weightedTermValue,map_mul,map_ratCast,C,Rat.cast_mul]
      ring
    rw [hbase,Far.St.conj_mul_e,Far.St.conj_mul_e]
    ring
  have hsum : (∑ p : (V × V) × (Fin n → V), (w.weight s p.1:ℂ)*
      (conj (weightedTermValue s n a p)*weightedTermValue s n b p)) =
      C*(s.nn^2*w.coefficient s (b.first-a.first) (b.second-a.second))*
        (s.nn^n*marks s (List.ofFn fun i : Fin n => b.powers.getD i.val 0-a.powers.getD i.val 0)) := by
    simp only [ht]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    simp only [← Finset.mul_sum]
    rw [SampleWeightKind.edge_sum,sampleMonomial_cross_sum]
  rw [hsum]
  have hn := s.nn_ne
  have he : (C*(s.nn^2*w.coefficient s (b.first-a.first) (b.second-a.second))*
      (s.nn^n*marks s (List.ofFn fun i : Fin n => b.powers.getD i.val 0-a.powers.getD i.val 0)))/s.nn^(n+2) =
      ((a.coefficient*b.coefficient:ℚ):ℂ)*w.coefficient s (b.first-a.first) (b.second-a.second)*
        marks s ((List.ofFn fun i : Fin n => b.powers.getD i.val 0-a.powers.getD i.val 0) ++
          crossMarks a.marks b.marks) := by
    simp only [marks_append,crossMarks_value,C,pow_add]
    field_simp
    <;> ring
  rw [he]
  exact weightedTermForm_value s w n a b

abbrev WeightedPolynomial := List WeightedSampleTerm
noncomputable def weightedPolynomialValue (n : Nat) (f : WeightedPolynomial)
    (p : (V × V) × (Fin n → V)) : ℂ :=
  (f.map fun t => weightedTermValue s n t p).sum

def weightedPolynomialForm (w : SampleWeightKind) (n : Nat) (f g : WeightedPolynomial) : RawForm :=
  f.flatMap fun a => g.flatMap fun b => weightedTermForm w n a b

lemma weightedPolynomialForm_mean (w : SampleWeightKind) (n : Nat) (f g : WeightedPolynomial) :
    formValue s (weightedPolynomialForm w n f g) =
      ((∑ p : (V × V) × (Fin n → V), (w.weight s p.1:ℂ)*
        (conj (weightedPolynomialValue s n f p)*weightedPolynomialValue s n g p))/s.nn^(n+2)).re := by
  induction f with
  | nil => simp [weightedPolynomialForm,formValue,weightedPolynomialValue]
  | cons a f ih =>
    simp only [weightedPolynomialForm,List.flatMap_cons,formValue_append] at ih ⊢
    rw [ih]
    have hg : formValue s (g.flatMap fun b => weightedTermForm w n a b) =
        ((∑ p : (V × V) × (Fin n → V), (w.weight s p.1:ℂ)*
          (conj (weightedTermValue s n a p)*weightedPolynomialValue s n g p))/s.nn^(n+2)).re := by
      clear ih f
      induction g with
      | nil => simp [formValue,weightedPolynomialValue]
      | cons b g ihg =>
        rw [List.flatMap_cons,formValue_append,weightedTermForm_mean,ihg]
        simp only [weightedPolynomialValue,List.map_cons,List.sum_cons,mul_add,
          Finset.sum_add_distrib,add_div,Complex.add_re]
    rw [hg]
    simp only [weightedPolynomialValue,List.map_cons,List.sum_cons,map_add,add_mul,mul_add,
      Finset.sum_add_distrib,add_div,Complex.add_re]

lemma weightedPolynomialForm_psd (w : SampleWeightKind) (n : Nat) (fs : List WeightedPolynomial) :
    Far.PSDk (fun i j : Nat => formValue s
      (weightedPolynomialForm w n (fs.getD i []) (fs.getD j []))) := by
  refine Far.psdk_of_nonneg (P := (V × V) × (Fin n → V))
    (fun p => w.weight s p.1/(Fintype.card V:ℝ)^(n+2))
    (fun i p => weightedPolynomialValue s n (fs.getD i []) p)
    (fun p => div_nonneg (w.weight_nonneg s p.1) (by positivity)) ?_
  intro i j
  rw [weightedPolynomialForm_mean,Far.St.re_sum_real]
  congr 1
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Far.St.nn,div_mul_eq_mul_div,Finset.sum_div]

structure WeightedGram where
  weight : SampleWeightKind
  samples : Nat
  features : List WeightedPolynomial
  scale : ℚ
  deriving DecidableEq, Repr

def WeightedGram.form (a : WeightedGram) (i j : Nat) : RawForm :=
  formScale a.scale (collapseForm
    (weightedPolynomialForm a.weight a.samples (a.features.getD i []) (a.features.getD j [])))

lemma WeightedGram.psd (a : WeightedGram) (ha : 0 ≤ a.scale) :
    Far.PSDk (fun i j => formValue s (a.form i j)) := by
  simp only [WeightedGram.form,formValue_scale,collapseForm_value]
  exact (weightedPolynomialForm_psd s a.weight a.samples a.features).smul (by exact_mod_cast ha)

#print axioms weightedPolynomialForm_psd
#print axioms WeightedGram.psd
#print axioms SampleWeightKind.edge_sum
#print axioms weightedTermForm_mean
end Kuramoto.Mu0.LeanFar
