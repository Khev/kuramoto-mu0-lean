import LeanFar.SamplePolynomials

/-! Averaging a complex marked PSD kernel over another independent vertex. -/
namespace Kuramoto.Mu0.LeanFar
open Finset ComplexConjugate
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure SampledMarkedFeature where
  frequency : Int
  marks : List Int
  sampleFrequency : Int
  deriving DecidableEq, Repr

noncomputable def sampledMarkedKernel (K : Int → Int → ℂ)
    (f g : SampledMarkedFeature) : ℝ :=
  (K f.frequency g.frequency*(conj (marks s f.marks)*marks s g.marks)*
    s.rho (g.sampleFrequency-f.sampleFrequency)).re

lemma sampledMarkedKernel_psd (K : Int → Int → ℂ)
    (hK : Far.PSDk (fun f g : Int × ℂ => (K f.1 g.1*(conj f.2*g.2)).re)) :
    Far.PSDk (sampledMarkedKernel s K) := by
  have hp : Far.PSDk (fun f g : SampledMarkedFeature => ∑ u : V,
      (K f.frequency g.frequency*
        (conj (marks s f.marks*s.e f.sampleFrequency u)*
          (marks s g.marks*s.e g.sampleFrequency u))).re) := by
    apply sample_psd_sum
    intro u _
    exact hK.comap (fun f : SampledMarkedFeature =>
      (f.frequency,marks s f.marks*s.e f.sampleFrequency u))
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have he : (fun f g : SampledMarkedFeature => (1/(Fintype.card V:ℝ))*∑ u : V,
      (K f.frequency g.frequency*
        (conj (marks s f.marks*s.e f.sampleFrequency u)*
          (marks s g.marks*s.e g.sampleFrequency u))).re) = sampledMarkedKernel s K := by
    funext f g
    have ht (u : V) : K f.frequency g.frequency*
        (conj (marks s f.marks*s.e f.sampleFrequency u)*
          (marks s g.marks*s.e g.sampleFrequency u)) =
        (K f.frequency g.frequency*(conj (marks s f.marks)*marks s g.marks))*
          s.e (g.sampleFrequency-f.sampleFrequency) u := by
      rw [map_mul]
      rw [← Far.St.conj_mul_e]
      ring
    simp only [ht,← Complex.re_sum,← Finset.mul_sum,sum_e_eq s]
    simp only [sampledMarkedKernel,Far.St.nn,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im]
    field_simp
    <;> ring
  have h := hp.smul (le_of_lt (one_div_pos.mpr hn))
  rw [he] at h
  exact h

inductive SampledMarkedKind where
  | degree | hessian
  deriving DecidableEq, Repr

noncomputable def SampledMarkedKind.coefficient : SampledMarkedKind → Int → Int → ℂ
  | .degree, k,l => s.N (l-k) 0-(6929/10000:ℂ)*s.rho (l-k)
  | .hessian, k,l => (1/2:ℂ)*(s.N (l-k+1) (-1)+s.N (l-k-1) 1-
      s.N (-k+1) (l-1)-s.N (-k-1) (l+1))

def SampledMarkedKind.form (kind : SampledMarkedKind) (f g : SampledMarkedFeature) : RawForm :=
  let ms := crossMarks f.marks g.marks ++ [g.sampleFrequency-f.sampleFrequency]
  match kind with
  | .degree => [(1,.edge (g.frequency-f.frequency) 0 ms),
      (-(6929/10000),.vertex ((g.frequency-f.frequency)::ms))]
  | .hessian => [(1/2,.edge (g.frequency-f.frequency+1) (-1) ms),
      (1/2,.edge (g.frequency-f.frequency-1) 1 ms),
      (-1/2,.edge (-f.frequency+1) (g.frequency-1) ms),
      (-1/2,.edge (-f.frequency-1) (g.frequency+1) ms)]

lemma SampledMarkedKind.form_value (kind : SampledMarkedKind) (f g : SampledMarkedFeature) :
    formValue s (kind.form f g) = sampledMarkedKernel s (kind.coefficient s) f g := by
  cases kind <;>
    simp [SampledMarkedKind.form,SampledMarkedKind.coefficient,formValue,RawCoord.value,
      marks_cons,marks_nil,marks_append,crossMarks_value,sampledMarkedKernel,
      Complex.mul_re,Complex.mul_im] <;> ring

lemma SampledMarkedKind.psd (kind : SampledMarkedKind) (hd : DegreeGE s (6929/10000:ℝ)) :
    Far.PSDk (fun f g => formValue s (kind.form f g)) := by
  simp only [SampledMarkedKind.form_value]
  apply sampledMarkedKernel_psd
  cases kind with
  | degree =>
    have he : (fun f g : Int × ℂ =>
        ((SampledMarkedKind.degree.coefficient s) f.1 g.1*(conj f.2*g.2)).re) =
        markedDegree s (6929/10000:ℝ) := by
      funext f g
      simp [SampledMarkedKind.coefficient,markedDegree,Complex.mul_re,Complex.mul_im]
      <;> ring
    rw [he]
    exact markedDegree_psd s _ (degree_sum s hd)
  | hessian =>
    have he : (fun f g : Int × ℂ =>
        ((SampledMarkedKind.hessian.coefficient s) f.1 g.1*(conj f.2*g.2)).re) =
        (fun f g => (1/2:ℝ)*markedHessian s f g) := by
      funext f g
      simp [SampledMarkedKind.coefficient,markedHessian,Complex.mul_re,Complex.mul_im]
      <;> ring
    rw [he]
    exact (markedHessian_psd s).smul (by norm_num)

structure SampledMarkedRecipe where
  kind : SampledMarkedKind
  features : List SampledMarkedFeature
  scale : ℚ
  deriving DecidableEq, Repr

def SampledMarkedRecipe.form (a : SampledMarkedRecipe) (i j : Nat) : RawForm :=
  formScale a.scale (a.kind.form (a.features.getD i ⟨0,[],0⟩) (a.features.getD j ⟨0,[],0⟩))
lemma SampledMarkedRecipe.psd {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)
    (a : SampledMarkedRecipe) (ha : 0 ≤ a.scale) (hd : DegreeGE s (6929/10000:ℝ)) :
    Far.PSDk (fun i j => formValue s (a.form i j)) := by
  simp only [SampledMarkedRecipe.form,formValue_scale]
  exact ((a.kind.psd s hd).comap (fun i => a.features.getD i ⟨0,[],0⟩)).smul (by exact_mod_cast ha)

#print axioms SampledMarkedRecipe.psd
#print axioms SampledMarkedKind.psd
#print axioms sampledMarkedKernel_psd
end Kuramoto.Mu0.LeanFar
