import LeanFar.PhysicalKernels

/-! PROVED: a typed physical necessity language, with no raw-row necessity premise.
Numeric validity of recipes and exact archive coefficient bindings are separate checks. -/
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)
abbrev MomentBox := Int → ℚ × ℚ
def BoxHolds (box : MomentBox) : Prop :=
  ∀ k, (box k).1 ≤ invariant s k ∧ invariant s k ≤ (box k).2

inductive GramRecipe where
  | atom (a : GramAtom)
  | scale (c : ℚ) (a : GramRecipe)
  | add (a b : GramRecipe)
  | lower (k : Int) (a : GramRecipe)
  | upper (k : Int) (a : GramRecipe)
  | cut (n : Nat) (a : GramRecipe)
  deriving DecidableEq, Repr

def GramRecipe.form (box : MomentBox) : GramRecipe → Nat → Nat → RawForm
  | .atom a, i,j => a.form i j
  | .scale c a, i,j => formScale c (a.form box i j)
  | .add a b, i,j => a.form box i j ++ b.form box i j
  | .lower k a, i,j => formLocalize k (a.form box i j) ++
      formScale (-(box k).1) (a.form box i j)
  | .upper k a, i,j => formScale (box k).2 (a.form box i j) ++
      formScale (-1) (formLocalize k (a.form box i j))
  | .cut n a, i,j => cutForm n (a.form box) i j

def GramRecipe.Valid : GramRecipe → Prop
  | .atom _ => True
  | .scale c a => 0 ≤ c ∧ a.Valid
  | .add a b => a.Valid ∧ b.Valid
  | .lower _ a | .upper _ a | .cut _ a => a.Valid
instance gramValidDecidable : (a : GramRecipe) → Decidable a.Valid
  | .atom _ => isTrue trivial
  | .scale c a => by
    haveI := gramValidDecidable a
    change Decidable (0 ≤ c ∧ a.Valid)
    infer_instance
  | .add a b => by
    haveI := gramValidDecidable a
    haveI := gramValidDecidable b
    change Decidable (a.Valid ∧ b.Valid)
    infer_instance
  | .lower _ a | .upper _ a | .cut _ a => gramValidDecidable a

lemma qf_add {F : Type} (H K : F → F → ℝ) (l : List (F × ℝ)) :
    Far.qf (fun i j => H i j+K i j) l = Far.qf H l+Far.qf K l := by
  induction l with
  | nil => simp [Far.qf]
  | cons a l ih =>
    simp only [Far.qf,ih,mul_add,List.sum_map_add]
    ring
lemma psd_add {F : Type} {H K : F → F → ℝ} (hH : Far.PSDk H) (hK : Far.PSDk K) :
    Far.PSDk (fun i j => H i j+K i j) := by
  intro l
  rw [qf_add]
  exact add_nonneg (hH l) (hK l)

lemma GramRecipe.psd (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (a : GramRecipe) (ha : a.Valid) :
    Far.PSDk (fun i j => formValue s (a.form box i j)) := by
  induction a with
  | atom a => exact a.psd s hd
  | scale c a ih =>
    simp only [GramRecipe.form,formValue_scale]
    exact (ih ha.2).smul (by exact_mod_cast ha.1)
  | add a b iha ihb =>
    simp only [GramRecipe.form,formValue_append]
    exact psd_add (iha ha.1) (ihb ha.2)
  | lower k a ih =>
    have hp := (ih ha).smul (sub_nonneg.mpr (hb k).1)
    have he : (fun i j => formValue s ((GramRecipe.lower k a).form box i j)) =
        (fun i j => (invariant s k-(box k).1)*formValue s (a.form box i j)) := by
      funext i j
      simp only [GramRecipe.form,formValue_append,formValue_scale,formValue_localize,Rat.cast_neg]
      ring
    rw [he]
    exact hp
  | upper k a ih =>
    have hp := (ih ha).smul (sub_nonneg.mpr (hb k).2)
    have he : (fun i j => formValue s ((GramRecipe.upper k a).form box i j)) =
        (fun i j => ((box k).2-invariant s k)*formValue s (a.form box i j)) := by
      funext i j
      simp only [GramRecipe.form,formValue_append,formValue_scale,formValue_localize,
        Rat.cast_neg,Rat.cast_one]
      ring
    rw [he]
    exact hp
  | cut n a ih => exact cutForm_psd s n (a.form box) (ih ha)

inductive ScalarRecipe where
  | constant (c : ℚ)
  | lower (k : Int)
  | upper (k : Int)
  | rawLower (c : RawCoord)
  | rawUpper (c : RawCoord)
  | diagonal (a : GramRecipe) (i : Nat)
  | scale (c : ℚ) (a : ScalarRecipe)
  | add (a b : ScalarRecipe)
  | localLower (k : Int) (a : ScalarRecipe)
  | localUpper (k : Int) (a : ScalarRecipe)
  | secant (k : Int)
  | rectangle (j k : Int) (upperJ upperK : Bool)
  | firstCap
  | orderCap
  | covariance (a b : Int)
  | triple (a b : Int)
  deriving DecidableEq, Repr

def intervalForm (box : MomentBox) (k : Int) (upper : Bool) : RawForm :=
  if upper then formConst (box k).2 ++ formScale (-1) (formInvariant k)
  else formInvariant k ++ formConst (-(box k).1)
lemma intervalForm_value (box : MomentBox) (k : Int) (upper : Bool) :
    formValue s (intervalForm box k upper) =
      if upper then (box k).2-invariant s k else invariant s k-(box k).1 := by
  cases upper <;> simp [intervalForm,formValue_append,formValue_const,
    formValue_scale,formValue_invariant] <;> ring

def ScalarRecipe.form (box : MomentBox) : ScalarRecipe → RawForm
  | .constant c => formConst c
  | .lower k => intervalForm box k false
  | .upper k => intervalForm box k true
  | .rawLower c => formConst 1 ++ [(1,c)]
  | .rawUpper c => formConst 1 ++ [(-1,c)]
  | .diagonal a i => a.form box i i
  | .scale c a => formScale c (a.form box)
  | .add a b => a.form box ++ b.form box
  | .localLower k a => formLocalize k (a.form box) ++ formScale (-(box k).1) (a.form box)
  | .localUpper k a => formScale (box k).2 (a.form box) ++ formScale (-1) (formLocalize k (a.form box))
  | .secant k => formScale ((box k).1+(box k).2) (formInvariant k) ++
      formScale (-1) (formLocalize k (formInvariant k)) ++ formConst (-(box k).1*(box k).2)
  | .rectangle j k uj uk =>
      let f := intervalForm box k uk
      if uj then formScale (box j).2 f ++ formScale (-1) (formLocalize j f)
      else formLocalize j f ++ formScale (-(box j).1) f
  | .firstCap => formConst ((3071/10000)^2) ++ formScale (-1) (formInvariant 1)
  | .orderCap => formConst (16*(3071/10000)^2-1) ++ formScale (-2) (formInvariant 1) ++
      formScale (-(2-12*(3071/10000)^2)) (formInvariant 2)
  | .covariance a b => formInvariant (a+b) ++
      [(-2,.vertex [a,b,-(a+b)])] ++ formLocalize a (formInvariant b)
  | .triple a b => formConst 1 ++ formScale (-1) (formInvariant a) ++
      formScale (-1) (formInvariant b) ++ formScale (-1) (formInvariant (a+b)) ++
      [(2,.vertex [a,b,-(a+b)])]

def ScalarRecipe.Valid : ScalarRecipe → Prop
  | .constant c => 0 ≤ c
  | .diagonal a _ => a.Valid
  | .scale c a => 0 ≤ c ∧ a.Valid
  | .add a b => a.Valid ∧ b.Valid
  | .localLower _ a | .localUpper _ a => a.Valid
  | _ => True
instance scalarValidDecidable : (a : ScalarRecipe) → Decidable a.Valid
  | .constant c => inferInstanceAs (Decidable (0 ≤ c))
  | .diagonal a _ => gramValidDecidable a
  | .scale c a => by
    haveI := scalarValidDecidable a
    change Decidable (0 ≤ c ∧ a.Valid)
    infer_instance
  | .add a b => by
    haveI := scalarValidDecidable a
    haveI := scalarValidDecidable b
    change Decidable (a.Valid ∧ b.Valid)
    infer_instance
  | .localLower _ a | .localUpper _ a => scalarValidDecidable a
  | .lower _ | .upper _ | .rawLower _ | .rawUpper _ | .secant _ |
    .rectangle _ _ _ _ | .firstCap | .orderCap | .covariance _ _ | .triple _ _ => isTrue trivial

lemma tripleMark_value (a b : Int) : RawCoord.value s (.vertex [a,b,-(a+b)]) =
    (s.rho a*s.rho b*(starRingEnd ℂ (s.rho (a+b)))).re := by
  simp only [RawCoord.value,marks_cons,marks_nil,mul_one,← s.conj_rho,mul_assoc]

lemma ScalarRecipe.nonneg (box : MomentBox) (hb : BoxHolds s box)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ)
    (a : ScalarRecipe) (ha : a.Valid) : 0 ≤ formValue s (a.form box) := by
  induction a with
  | constant c => simpa [ScalarRecipe.form,formValue_const] using (show (0:ℝ) ≤ (c:ℝ) by exact_mod_cast ha)
  | lower k => simpa [ScalarRecipe.form,intervalForm_value] using sub_nonneg.mpr (hb k).1
  | upper k => simpa [ScalarRecipe.form,intervalForm_value] using sub_nonneg.mpr (hb k).2
  | rawLower c =>
    have h := (abs_le.mp (c.abs_value_le s)).1
    rw [ScalarRecipe.form,formValue_append,formValue_const]
    simp only [formValue,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_one,one_mul,add_zero]
    linarith only [h]
  | rawUpper c =>
    have h := (abs_le.mp (c.abs_value_le s)).2
    rw [ScalarRecipe.form,formValue_append,formValue_const]
    simp only [formValue,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_one,Rat.cast_neg,neg_one_mul,add_zero]
    linarith only [h]
  | diagonal a i => exact psd_diagonal (a.psd s box hb hd ha) i
  | scale c a ih =>
    rw [ScalarRecipe.form,formValue_scale]
    exact mul_nonneg (by exact_mod_cast ha.1) (ih ha.2)
  | add a b iha ihb =>
    rw [ScalarRecipe.form,formValue_append]
    exact add_nonneg (iha ha.1) (ihb ha.2)
  | localLower k a ih =>
    have hp := mul_nonneg (sub_nonneg.mpr (hb k).1) (ih ha)
    simp only [ScalarRecipe.form,formValue_append,formValue_scale,formValue_localize,Rat.cast_neg]
    nlinarith only [hp]
  | localUpper k a ih =>
    have hp := mul_nonneg (sub_nonneg.mpr (hb k).2) (ih ha)
    simp only [ScalarRecipe.form,formValue_append,formValue_scale,formValue_localize,Rat.cast_neg,Rat.cast_one]
    nlinarith only [hp]
  | secant k =>
    have hp := Kuramoto.Mu0.LeanFar.secant (hb k).1 (hb k).2
    simp only [ScalarRecipe.form,formValue_append,formValue_scale,formValue_localize,
      formValue_invariant,formValue_const,Rat.cast_add,Rat.cast_neg,Rat.cast_one,Rat.cast_mul]
    nlinarith only [hp]
  | rectangle j k uj uk =>
    have h1 : 0 ≤ formValue s (intervalForm box k uk) := by
      cases uk <;> simp only [intervalForm_value] <;>
        first | exact sub_nonneg.mpr (hb k).1 | exact sub_nonneg.mpr (hb k).2
    cases uj
    · have hp := mul_nonneg (sub_nonneg.mpr (hb j).1) h1
      simp only [ScalarRecipe.form,Bool.false_eq_true,↓reduceIte,formValue_append,
        formValue_scale,formValue_localize,Rat.cast_neg]
      nlinarith only [hp]
    · have hp := mul_nonneg (sub_nonneg.mpr (hb j).2) h1
      simp only [ScalarRecipe.form,↓reduceIte,formValue_append,
        formValue_scale,formValue_localize,Rat.cast_neg,Rat.cast_one]
      nlinarith only [hp]
  | firstCap =>
    have hp := analytic_first s hd hD
    simpa [ScalarRecipe.form,formValue_append,formValue_const,formValue_scale,
      formValue_invariant,invariant] using sub_nonneg.mpr hp
  | orderCap =>
    have hp := analytic_order s hd hD
    simp only [ScalarRecipe.form,formValue_append,formValue_const,formValue_scale,
      formValue_invariant,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
    dsimp [invariant]
    nlinarith only [hp]
  | covariance a b =>
    have hp := covariance_square_row s a b
    rw [ScalarRecipe.form,formValue_append,formValue_append,formValue_invariant,
      formValue_localize,formValue_invariant]
    simp only [formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Rat.cast_neg,Rat.cast_ofNat,tripleMark_value,add_zero]
    nlinarith only [hp]
  | triple a b =>
    have hp := triple_determinant s a b
    rw [ScalarRecipe.form]
    simp only [formValue_append,formValue_scale,formValue_const,formValue_invariant,
      Rat.cast_one,Rat.cast_neg]
    have he : formValue s [(2,.vertex [a,b,-(a+b)])] =
        2*(s.rho a*s.rho b*(starRingEnd ℂ (s.rho (a+b)))).re := by
      simp only [formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Rat.cast_ofNat,tripleMark_value,add_zero]
    rw [he]
    nlinarith only [hp]

#print axioms GramRecipe.psd
#print axioms ScalarRecipe.nonneg
end Kuramoto.Mu0.LeanFar
