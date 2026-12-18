import LeanFar.PhysicalProducts

/-! PROVED: scalar family certificates including arbitrary isolated-mark
amplitude bounds, full physical Gram diagonals and the analytic quartic row. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma frequencyCaps_product (box : MomentBox) (p : AmplitudePlan) (hp : p.Valid box)
    (hb : BoxHolds s box) (caps : List FrequencyCap) (hc : ∀ c ∈ caps, c.Valid p) :
    ‖marks s (caps.map FrequencyCap.frequency)‖ ≤ (caps.map fun c => (c.bound p:ℝ)).prod := by
  induction caps with
  | nil => simp [marks]
  | cons c cs ih =>
    rw [List.map_cons,marks_cons,norm_mul,List.map_cons,List.prod_cons]
    have h1 := c.sound s p box hp hb (hc c (by simp))
    exact mul_le_mul h1 (ih fun d hd => hc d (by simp [hd])) (norm_nonneg _)
      ((norm_nonneg _).trans h1)

lemma raw_amplitude_certificate (box : MomentBox) (p : AmplitudePlan) (hp : p.Valid box)
    (hb : BoxHolds s box) (c : RawCoord) (caps : List FrequencyCap)
    (hf : caps.map FrequencyCap.frequency = c.freeMarks) (hc : ∀ d ∈ caps, d.Valid p)
    (upper : ℚ) (hu : (caps.map fun d => d.bound p).prod ≤ upper) :
    |c.value s| ≤ (upper:ℝ) := by
  have hm := frequencyCaps_product s box p hp hb caps hc
  rw [hf] at hm
  have hq : (caps.map fun d => (d.bound p:ℝ)).prod ≤ (upper:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    simpa only [Rat.cast_list_prod,List.map_map,Function.comp_def] using hh
  have ha : |c.value s| ≤ ‖marks s c.freeMarks‖ := by
    cases c with
    | vertex ks => exact Complex.abs_re_le_norm _
    | edge a b ks =>
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (s.norm_N_le a b)
  exact ha.trans (hm.trans hq)

inductive PhysicalScalar where
  | base (a : ScalarRecipe)
  | diagonal (a : PhysicalGram) (i : Nat)
  | amplitude (c : RawCoord) (upper : ℚ) (plan : AmplitudePlan)
      (caps : List FrequencyCap) (upperSide : Bool)
  | quartic (secondNormCap : ℚ)
  | scale (c : ℚ) (a : PhysicalScalar)
  | add (a b : PhysicalScalar)
  | localLower (k : Int) (a : PhysicalScalar)
  | localUpper (k : Int) (a : PhysicalScalar)
  | collapse (a : PhysicalScalar)
  deriving DecidableEq, Repr

def quarticForm (B : ℚ) : RawForm :=
  formConst (16*(3071/10000)^2-1) ++ formScale (4-8*(1-B)) (formInvariant 1) ++
  formScale (-2) (formInvariant 2) ++ formScale (-4) (formLocalize 1 (formInvariant 1)) ++
  formScale 4 (formLocalize 1 (formInvariant 2)) ++ formScale (-1) (formLocalize 2 (formInvariant 2))

def PhysicalScalar.form (box : MomentBox) : PhysicalScalar → RawForm
  | .base a => a.form box
  | .diagonal a i => a.form box i i
  | .amplitude c upper _ _ side => formConst upper ++ [(if side then -1 else 1,c)]
  | .quartic B => quarticForm B
  | .scale c a => formScale c (a.form box)
  | .add a b => a.form box ++ b.form box
  | .localLower k a => formLocalize k (a.form box) ++ formScale (-(box k).1) (a.form box)
  | .localUpper k a => formScale (box k).2 (a.form box) ++ formScale (-1) (formLocalize k (a.form box))
  | .collapse a => collapseForm (a.form box)

def PhysicalScalar.Valid (box : MomentBox) : PhysicalScalar → Prop
  | .base a => a.Valid
  | .diagonal a _ => a.Valid box
  | .amplitude c upper p caps _ => p.Valid box ∧ caps.map FrequencyCap.frequency = c.freeMarks ∧
      (∀ d ∈ caps, d.Valid p) ∧ (caps.map fun d => d.bound p).prod ≤ upper
  | .quartic B => 0 ≤ B ∧ (box 2).2 ≤ B^2
  | .scale c a => 0 ≤ c ∧ a.Valid box
  | .add a b => a.Valid box ∧ b.Valid box
  | .localLower _ a | .localUpper _ a | .collapse a => a.Valid box
instance physicalScalarValidDecidable (box : MomentBox) : (a : PhysicalScalar) → Decidable (a.Valid box)
  | .base a => scalarValidDecidable a
  | .diagonal a _ => physicalGramValidDecidable box a
  | .amplitude c upper p caps _ => by
    change Decidable (p.Valid box ∧ caps.map FrequencyCap.frequency = c.freeMarks ∧
      (∀ d ∈ caps, d.Valid p) ∧ (caps.map fun d => d.bound p).prod ≤ upper)
    infer_instance
  | .quartic B => inferInstanceAs (Decidable (0 ≤ B ∧ (box 2).2 ≤ B^2))
  | .scale c a => by
    haveI := physicalScalarValidDecidable box a
    change Decidable (0 ≤ c ∧ a.Valid box)
    infer_instance
  | .add a b => by
    haveI := physicalScalarValidDecidable box a
    haveI := physicalScalarValidDecidable box b
    change Decidable (a.Valid box ∧ b.Valid box)
    infer_instance
  | .localLower _ a | .localUpper _ a | .collapse a => physicalScalarValidDecidable box a

lemma PhysicalScalar.nonneg (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) (a : PhysicalScalar)
    (ha : a.Valid box) : 0 ≤ formValue s (a.form box) := by
  induction a with
  | base a => exact a.nonneg s box hb hd hD ha
  | diagonal a i => exact psd_diagonal (a.psd s box hb hd hD ha) i
  | amplitude c upper p caps side =>
    have hp := raw_amplitude_certificate s box p ha.1 hb c caps ha.2.1 ha.2.2.1 upper ha.2.2.2
    rw [PhysicalScalar.form,formValue_append,formValue_const]
    cases side
    · simp only [Bool.false_eq_true,↓reduceIte,formValue,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Rat.cast_one,one_mul,add_zero]
      linarith only [(abs_le.mp hp).1]
    · simp only [↓reduceIte,formValue,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
      linarith only [(abs_le.mp hp).2]
  | quartic B =>
    have hB : (0:ℝ) ≤ (B:ℝ) := by exact_mod_cast ha.1
    have hu : ((box 2).2:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast ha.2
    have hq := analytic_quartic_row s hd hD (norm_le_of_invariant s hB ((hb 2).2.trans hu))
    simp only [PhysicalScalar.form,quarticForm,formValue_append,formValue_const,
      formValue_scale,formValue_invariant,formValue_localize,Rat.cast_add,Rat.cast_sub,
      Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div]
    dsimp [invariant]
    nlinarith only [hq]
  | scale c a ih =>
    rw [PhysicalScalar.form,formValue_scale]
    exact mul_nonneg (by exact_mod_cast ha.1) (ih ha.2)
  | add a b iha ihb =>
    rw [PhysicalScalar.form,formValue_append]
    exact add_nonneg (iha ha.1) (ihb ha.2)
  | localLower k a ih =>
    have hp := mul_nonneg (sub_nonneg.mpr (hb k).1) (ih ha)
    simp only [PhysicalScalar.form,formValue_append,formValue_localize,formValue_scale,Rat.cast_neg]
    nlinarith only [hp]
  | localUpper k a ih =>
    have hp := mul_nonneg (sub_nonneg.mpr (hb k).2) (ih ha)
    simp only [PhysicalScalar.form,formValue_append,formValue_localize,formValue_scale,Rat.cast_neg,Rat.cast_one]
    nlinarith only [hp]

  | collapse a ih =>
    simpa only [PhysicalScalar.form,collapseForm_value] using ih ha

#print axioms raw_amplitude_certificate
#print axioms PhysicalScalar.nonneg
end Kuramoto.Mu0.LeanFar
