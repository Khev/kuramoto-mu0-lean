import LeanFar.PhysicalCoordinates
import LeanFar.IndependentGrams
import LeanFar.SampledMarked
import LeanFar.WeightedSamples
import Kuramoto.P2.FarExtFamilies

/-! PROVED: products of real raw forms with vertex polynomials, scalar-weighted
Grams, and arbitrary-mark diagonal stability. These operations cover point and
interval localizers without assuming their archived labels are meaningful. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar ComplexConjugate Finset
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

noncomputable def RawCoord.complexValue : RawCoord → ℂ
  | .vertex ks => marks s ks
  | .edge a b ks => s.N a b*marks s ks
lemma RawCoord.re_complexValue (c : RawCoord) : (c.complexValue s).re = c.value s := by
  cases c <;> rfl

def RawCoord.appendMarks : RawCoord → List Int → RawCoord
  | .vertex ks, ms => .vertex (ks++ms)
  | .edge a b ks, ms => .edge a b (ks++ms)
lemma RawCoord.appendMarks_value (c : RawCoord) (ms : List Int) :
    (c.appendMarks ms).complexValue s = c.complexValue s*marks s ms := by
  cases c <;> simp only [RawCoord.appendMarks,RawCoord.complexValue,marks_append] <;> ring

def realMarkProduct (c : RawCoord) (ms : List Int) : RawForm :=
  [(1/2,c.appendMarks ms),(1/2,c.appendMarks (ms.map Neg.neg))]
lemma realMarkProduct_value (c : RawCoord) (ms : List Int) :
    formValue s (realMarkProduct c ms) = c.value s*(marks s ms).re := by
  simp only [realMarkProduct,formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    ← RawCoord.re_complexValue,RawCoord.appendMarks_value,← marks_conj,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

abbrev VertexForm := List (ℚ × List Int)
def asRawForm (v : VertexForm) : RawForm := v.map fun t => (t.1,.vertex t.2)
noncomputable def vertexValue (v : VertexForm) : ℝ := formValue s (asRawForm v)
def formTimesVertex (f : RawForm) (v : VertexForm) : RawForm :=
  f.flatMap fun t => v.flatMap fun u => formScale (t.1*u.1) (realMarkProduct t.2 u.2)
lemma formTimesVertex_value (f : RawForm) (v : VertexForm) :
    formValue s (formTimesVertex f v) = formValue s f*vertexValue s v := by
  induction f with
  | nil => simp [formTimesVertex,formValue]
  | cons t f ih =>
    simp only [formTimesVertex,List.flatMap_cons,formValue_append] at ih ⊢
    rw [ih]
    have hv : formValue s (v.flatMap fun u => formScale (t.1*u.1) (realMarkProduct t.2 u.2)) =
        (t.1:ℝ)*t.2.value s*vertexValue s v := by
      clear ih f
      induction v with
      | nil => simp [vertexValue,asRawForm,formValue]
      | cons u v ihv =>
        rw [List.flatMap_cons,formValue_append,formValue_scale,realMarkProduct_value,ihv]
        simp only [vertexValue,asRawForm,List.map_cons,formValue,List.sum_cons,RawCoord.value,
          Rat.cast_mul] at ihv ⊢
        ring
    rw [hv]
    simp only [formValue,List.map_cons,List.sum_cons]
    ring

/-- Multiplying a physical nonnegative scalar by a phase Gram needs only one
edge factor, even when the scalar itself contains edge moments. -/
lemma pointGram_psd (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ)
    (scalar : ScalarRecipe) (hs : scalar.Valid) (features : Nat → List Int) :
    Far.PSDk (fun i j => formValue s (formTimesVertex (scalar.form box)
      [(1,crossMarks (features i) (features j))])) := by
  have he : (fun i j => formValue s (formTimesVertex (scalar.form box)
      [(1,crossMarks (features i) (features j))])) =
      (fun i j => formValue s (scalar.form box)*
        (conj (marks s (features i))*marks s (features j)).re) := by
    funext i j
    rw [formTimesVertex_value]
    simp only [vertexValue,asRawForm,List.map_cons,List.map_nil]
    rw [show [(1,RawCoord.vertex (crossMarks (features i) (features j)))] =
      phaseForm (features i) (features j) from rfl,phaseForm_value]
  rw [he]
  exact (phase_psd (fun i => marks s (features i))).smul (scalar.nonneg s box hb hd hD hs)

/-- Any typed scalar whose displayed form has only vertex marks can localize
an arbitrary physical Gram. The representation equality is finite syntax. -/
lemma vertexWeighted_psd (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ)
    (scalar : ScalarRecipe) (hs : scalar.Valid) (v : VertexForm)
    (hv : asRawForm v = scalar.form box) (H : Nat → Nat → RawForm)
    (hH : Far.PSDk (fun i j => formValue s (H i j))) :
    Far.PSDk (fun i j => formValue s (formTimesVertex (H i j) v)) := by
  simp only [formTimesVertex_value,vertexValue,hv]
  have hp := hH.smul (scalar.nonneg s box hb hd hD hs)
  simpa only [mul_comm] using hp

noncomputable def markedDiagonal (f g : Int × ℂ) : ℝ :=
  ((s.N (g.1-f.1+1) (-1)+s.N (g.1-f.1-1) 1)*(conj f.2*g.2)).re
lemma markedDiagonal_psd : Far.PSDk (markedDiagonal s) := by
  refine Far.psdk_of_nonneg (P := V)
    (fun u => 2*(∑ v, s.A u v*Real.cos (s.θ u-s.θ v))/(Fintype.card V:ℝ)^2)
    (fun f u => s.e f.1 u*f.2)
    (fun u => div_nonneg (mul_nonneg (by norm_num) (s.cosine_row_nonneg u)) (by positivity))
    (fun f g => ?_)
  rw [Far.St.re_sum_real]
  unfold markedDiagonal
  congr 1
  have key (u : V) : conj (s.e f.1 u*f.2)*(s.e g.1 u*g.2) =
      s.e (g.1-f.1) u*(conj f.2*g.2) := by
    rw [map_mul,← Far.St.conj_mul_e]
    ring
  simp only [key]
  set M := conj f.2*g.2
  have term (u v : V) :
      ((2*(s.A u v*Real.cos (s.θ u-s.θ v)):ℝ):ℂ)*(s.e (g.1-f.1) u*M) =
      ((s.A u v:ℂ)*(s.e (g.1-f.1+1) u*s.e (-1) v)+
       (s.A u v:ℂ)*(s.e (g.1-f.1-1) u*s.e 1 v))*M := by
    push_cast only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [s.cos_eq]
    simp only [sub_eq_add_neg,Far.St.e_add]
    ring
  unfold Far.St.N
  rw [← add_div,← sum_add_distrib,div_mul_eq_mul_div,sum_mul,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib,sum_mul,sum_div]
  have he : ((2*∑ v, s.A u v*Real.cos (s.θ u-s.θ v):ℝ):ℂ) =
      ∑ v, ((2*(s.A u v*Real.cos (s.θ u-s.θ v)):ℝ):ℂ) := by
    rw [← Complex.ofReal_sum,← mul_sum]
  push_cast only [Complex.ofReal_div,Complex.ofReal_pow]
  rw [he,div_mul_eq_mul_div,sum_mul,sum_div]
  apply sum_congr rfl
  intro v _
  rw [show ((Fintype.card V:ℝ):ℂ) = s.nn from rfl]
  linear_combination -(term u v)/s.nn^2


def diagonalForm (f g : NodeFeature) : RawForm :=
  [(1/2,.edge (g.frequency-f.frequency+1) (-1) (crossMarks f.marks g.marks)),
   (1/2,.edge (g.frequency-f.frequency-1) 1 (crossMarks f.marks g.marks))]
lemma diagonalForm_value (f g : NodeFeature) : formValue s (diagonalForm f g) =
    (1/2:ℝ)*markedDiagonal s (f.frequency,marks s f.marks) (g.frequency,marks s g.marks) := by
  simp only [diagonalForm,formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    RawCoord.value,crossMarks_value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    markedDiagonal,add_mul,Complex.add_re]
  ring

noncomputable def featureSum (f : VertexForm) : ℂ :=
  (f.map fun t => (t.1:ℂ)*marks s t.2).sum

def featureSumForm (f g : VertexForm) : RawForm :=
  f.flatMap fun a => g.map fun b => (a.1*b.1,.vertex (crossMarks a.2 b.2))

lemma featureSumForm_value (f g : VertexForm) :
    formValue s (featureSumForm f g) = (conj (featureSum s f)*featureSum s g).re := by
  induction f with
  | nil => simp [featureSumForm,formValue,featureSum]
  | cons a f ih =>
    simp only [featureSumForm,List.flatMap_cons,formValue_append] at ih ⊢
    rw [ih]
    have hg : formValue s (g.map fun b => (a.1*b.1,RawCoord.vertex (crossMarks a.2 b.2))) =
        (conj ((a.1:ℂ)*marks s a.2)*featureSum s g).re := by
      clear ih f
      induction g with
      | nil => simp [formValue,featureSum]
      | cons b g ihg =>
        simp only [List.map_cons,formValue,List.sum_cons,RawCoord.value,crossMarks_value,
          Rat.cast_mul,featureSum] at ihg ⊢
        push_cast
        simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,
          Complex.conj_im,Complex.ratCast_re,Complex.ratCast_im] at ihg ⊢
        nlinarith only [ihg]
    rw [hg]
    simp only [featureSum,List.map_cons,List.sum_cons,map_add,add_mul,Complex.add_re]

lemma featureSumForm_psd (fs : List VertexForm) :
    Far.PSDk (fun i j : Nat => formValue s (featureSumForm (fs.getD i []) (fs.getD j []))) := by
  simp only [featureSumForm_value]
  exact phase_psd (fun i => featureSum s (fs.getD i []))


lemma psd_finset_sum {I F : Type} (S : Finset I) (H : I → F → F → ℝ)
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

noncomputable def sampledDegree (mu : ℝ) (f g : Int × Int) : ℝ :=
  (s.N (g.1-f.1) 0*s.rho (g.2-f.2)).re-
    mu*(s.rho (g.1-f.1)*s.rho (g.2-f.2)).re

lemma sampledDegree_psd (mu : ℝ) (hd : ∀ u, mu*Fintype.card V ≤ ∑ v, s.A u v) :
    Far.PSDk (sampledDegree s mu) := by
  have hp : Far.PSDk (fun f g : Int × Int => ∑ v,
      markedDegree s mu (f.1,s.e f.2 v) (g.1,s.e g.2 v)) := by
    apply psd_finset_sum
    intro v _
    exact (markedDegree_psd s mu hd).comap (fun f : Int × Int => (f.1,s.e f.2 v))
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hq := hp.smul (le_of_lt (one_div_pos.mpr hn))
  have he : (fun f g : Int × Int => (1/(Fintype.card V:ℝ))*∑ v,
      markedDegree s mu (f.1,s.e f.2 v) (g.1,s.e g.2 v)) = sampledDegree s mu := by
    funext f g
    simp only [markedDegree,Far.St.conj_mul_e,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum]
    rw [sum_e_eq s (g.2-f.2)]
    simp only [sampledDegree,Far.St.nn,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
    field_simp
    <;> ring
  rw [he] at hq
  exact hq

def sampledDegreeForm (f g : Int × Int) : RawForm :=
  [(1,.edge (g.1-f.1) 0 [g.2-f.2]),(-(6929/10000),.vertex [g.1-f.1,g.2-f.2])]
lemma sampledDegreeForm_value (f g : Int × Int) :
    formValue s (sampledDegreeForm f g) = sampledDegree s (6929/10000:ℝ) f g := by
  simp [sampledDegreeForm,formValue,RawCoord.value,marks_cons,marks_nil,sampledDegree] <;> ring

lemma sampledPhase_psd : Far.PSDk (fun f g : Int × Int =>
    (s.rho (g.1-f.1)*s.rho (g.2-f.2)).re) := by
  refine Far.psdk_of_nonneg (P := V × V)
    (fun _ => 1/(Fintype.card V:ℝ)^2)
    (fun f p => s.e f.1 p.1*s.e f.2 p.2) (fun _ => by positivity) ?_
  intro f g
  rw [Far.St.re_sum_real]
  congr 1
  have term (p : V × V) : conj (s.e f.1 p.1*s.e f.2 p.2)*
      (s.e g.1 p.1*s.e g.2 p.2) = s.e (g.1-f.1) p.1*s.e (g.2-f.2) p.2 := by
    rw [map_mul]
    rw [← Far.St.conj_mul_e,← Far.St.conj_mul_e]
    ring
  simp only [term]
  rw [Fintype.sum_prod_type]
  push_cast only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_natCast]
  have hs : (∑ u, ∑ v, (1/(Fintype.card V:ℂ)^2)*(s.e (g.1-f.1) u*s.e (g.2-f.2) v)) =
      (1/(Fintype.card V:ℂ)^2)*((∑ u, s.e (g.1-f.1) u)*(∑ v, s.e (g.2-f.2) v)) := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  rw [hs]
  rw [sum_e_eq s (g.1-f.1),sum_e_eq s (g.2-f.2)]
  have hn := s.nn_ne
  change _ = (1/s.nn^2)*(s.nn*s.rho (g.1-f.1)*(s.nn*s.rho (g.2-f.2)))
  field_simp


inductive PhysicalGram where
  | sampledPhase (features : List (Int × Int))
  | sampledDegree (features : List (Int × Int))
  | polynomial (features : List VertexForm)
  | restrict (indices : List Nat) (a : PhysicalGram)
  | lower (k : Int) (a : PhysicalGram)
  | upper (k : Int) (a : PhysicalGram)
  | base (a : GramRecipe)
  | diagonal (features : List NodeFeature)
  | point (scalar : ScalarRecipe) (features : List (List Int))
  | vertexWeight (scalar : ScalarRecipe) (v : VertexForm) (a : PhysicalGram)
  | scale (c : ℚ) (a : PhysicalGram)
  | add (a b : PhysicalGram)
  | cut (n : Nat) (a : PhysicalGram)
  | independent (a : IndependentGram)
  | sampledMarked (a : SampledMarkedRecipe)
  | weighted (a : WeightedGram)
  | collapse (a : PhysicalGram)
  deriving DecidableEq, Repr

def PhysicalGram.form (box : MomentBox) : PhysicalGram → Nat → Nat → RawForm
  | .sampledPhase fs, i,j => [(1,.vertex [(fs.getD j (0,0)).1-(fs.getD i (0,0)).1, (fs.getD j (0,0)).2-(fs.getD i (0,0)).2])]
  | .sampledDegree fs, i,j => sampledDegreeForm (fs.getD i (0,0)) (fs.getD j (0,0))
  | .polynomial fs, i,j => featureSumForm (fs.getD i []) (fs.getD j [])
  | .restrict ids a, i,j => a.form box (ids.getD i 0) (ids.getD j 0)
  | .lower k a, i,j => formLocalize k (a.form box i j) ++ formScale (-(box k).1) (a.form box i j)
  | .upper k a, i,j => formScale (box k).2 (a.form box i j) ++ formScale (-1) (formLocalize k (a.form box i j))
  | .base a, i,j => a.form box i j
  | .diagonal fs, i,j => diagonalForm (fs.getD i ⟨0,[]⟩) (fs.getD j ⟨0,[]⟩)
  | .point scalar fs, i,j => formTimesVertex (scalar.form box)
      [(1,crossMarks (fs.getD i []) (fs.getD j []))]
  | .vertexWeight _ v a, i,j => formTimesVertex (a.form box i j) v
  | .scale c a, i,j => formScale c (a.form box i j)
  | .add a b, i,j => a.form box i j ++ b.form box i j
  | .cut n a, i,j => cutForm n (a.form box) i j
  | .independent a, i,j => a.form i j
  | .sampledMarked a, i,j => a.form i j
  | .weighted a, i,j => a.form i j
  | .collapse a, i,j => collapseForm (a.form box i j)

def PhysicalGram.Valid (box : MomentBox) : PhysicalGram → Prop
  | .sampledPhase _ | .sampledDegree _ | .polynomial _ => True
  | .restrict _ a | .lower _ a | .upper _ a => a.Valid box
  | .base a => a.Valid
  | .diagonal _ => True
  | .point scalar _ => scalar.Valid
  | .vertexWeight scalar v a => scalar.Valid ∧ asRawForm v = scalar.form box ∧ a.Valid box
  | .scale c a => 0 ≤ c ∧ a.Valid box
  | .add a b => a.Valid box ∧ b.Valid box
  | .cut _ a | .collapse a => a.Valid box
  | .independent a => 0 ≤ a.scale
  | .sampledMarked a => 0 ≤ a.scale
  | .weighted a => 0 ≤ a.scale
instance physicalGramValidDecidable (box : MomentBox) : (a : PhysicalGram) → Decidable (a.Valid box)
  | .sampledPhase _ | .sampledDegree _ | .polynomial _ => isTrue trivial
  | .restrict _ a | .lower _ a | .upper _ a => physicalGramValidDecidable box a
  | .base a => gramValidDecidable a
  | .diagonal _ => isTrue trivial
  | .point a _ => scalarValidDecidable a
  | .vertexWeight scalar v a => by
    haveI := physicalGramValidDecidable box a
    change Decidable (scalar.Valid ∧ asRawForm v = scalar.form box ∧ a.Valid box)
    infer_instance
  | .scale c a => by
    haveI := physicalGramValidDecidable box a
    change Decidable (0 ≤ c ∧ a.Valid box)
    infer_instance
  | .add a b => by
    haveI := physicalGramValidDecidable box a
    haveI := physicalGramValidDecidable box b
    change Decidable (a.Valid box ∧ b.Valid box)
    infer_instance
  | .cut _ a | .collapse a => physicalGramValidDecidable box a
  | .independent a => inferInstanceAs (Decidable (0 ≤ a.scale))
  | .sampledMarked a => inferInstanceAs (Decidable (0 ≤ a.scale))
  | .weighted a => inferInstanceAs (Decidable (0 ≤ a.scale))

lemma PhysicalGram.psd (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) (a : PhysicalGram)
    (ha : a.Valid box) : Far.PSDk (fun i j => formValue s (a.form box i j)) := by
  induction a with
  | sampledPhase fs =>
    have he : (fun i j => formValue s ((PhysicalGram.sampledPhase fs).form box i j)) =
        (fun i j => (s.rho ((fs.getD j (0,0)).1-(fs.getD i (0,0)).1)*
          s.rho ((fs.getD j (0,0)).2-(fs.getD i (0,0)).2)).re) := by
      funext i j
      simp [PhysicalGram.form,formValue,RawCoord.value,marks_cons,marks_nil]
    rw [he]
    exact (sampledPhase_psd s).comap (fun i => fs.getD i (0,0))
  | sampledDegree fs =>
    simp only [PhysicalGram.form,sampledDegreeForm_value]
    exact (sampledDegree_psd s (6929/10000:ℝ) (degree_sum s hd)).comap (fun i => fs.getD i (0,0))
  | polynomial fs => exact featureSumForm_psd s fs
  | restrict ids a ih => exact (ih ha).comap (fun i => ids.getD i 0)
  | lower k a ih =>
    have hp := (ih ha).smul (sub_nonneg.mpr (hb k).1)
    have he : (fun i j => formValue s ((PhysicalGram.lower k a).form box i j)) =
        (fun i j => (invariant s k-(box k).1)*formValue s (a.form box i j)) := by
      funext i j
      simp only [PhysicalGram.form,formValue_append,formValue_scale,formValue_localize,Rat.cast_neg]
      ring
    rw [he]
    exact hp
  | upper k a ih =>
    have hp := (ih ha).smul (sub_nonneg.mpr (hb k).2)
    have he : (fun i j => formValue s ((PhysicalGram.upper k a).form box i j)) =
        (fun i j => ((box k).2-invariant s k)*formValue s (a.form box i j)) := by
      funext i j
      simp only [PhysicalGram.form,formValue_append,formValue_scale,formValue_localize,
        Rat.cast_neg,Rat.cast_one]
      ring
    rw [he]
    exact hp
  | base a => exact a.psd s box hb hd ha
  | diagonal fs =>
    simp only [PhysicalGram.form,diagonalForm_value]
    exact ((markedDiagonal_psd s).comap (fun i =>
      ((fs.getD i ⟨0,[]⟩).frequency,marks s (fs.getD i ⟨0,[]⟩).marks))).smul (by norm_num)
  | point scalar fs => exact pointGram_psd s box hb hd hD scalar ha (fun i => fs.getD i [])
  | vertexWeight scalar v a ih =>
    exact vertexWeighted_psd s box hb hd hD scalar ha.1 v ha.2.1 (a.form box) (ih ha.2.2)
  | scale c a ih =>
    simp only [PhysicalGram.form,formValue_scale]
    exact (ih ha.2).smul (by exact_mod_cast ha.1)
  | add a b iha ihb =>
    simp only [PhysicalGram.form,formValue_append]
    exact psd_add (iha ha.1) (ihb ha.2)
  | cut n a ih => exact cutForm_psd s n (a.form box) (ih ha)
  | independent a => exact a.psd s ha
  | sampledMarked a => exact a.psd s ha hd
  | weighted a => exact a.psd s ha
  | collapse a ih =>
    simp only [PhysicalGram.form,collapseForm_value]
    exact ih ha

#print axioms PhysicalGram.psd

#print axioms realMarkProduct_value
#print axioms pointGram_psd
#print axioms vertexWeighted_psd
#print axioms markedDiagonal_psd
end Kuramoto.Mu0.LeanFar
