import LeanFar.RawNecessity

/-! PROVED: rational Fourier forms and checked readers into archived raw tables.
Recipes may use coordinates absent from the archive, including torque twins;
a reader must prove their physical equivalence to an actual archived entry. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

abbrev RawForm := List (ℚ × RawCoord)
noncomputable def formValue (f : RawForm) : ℝ :=
  (f.map fun t => (t.1:ℝ)*t.2.value s).sum

def formScale (c : ℚ) (f : RawForm) : RawForm := f.map fun t => (c*t.1,t.2)
def formConst (c : ℚ) : RawForm := [(c,.vertex [])]
def formInvariant (k : Int) : RawForm := [(1,.vertex [-k,k])]
def formLocalize (k : Int) (f : RawForm) : RawForm := f.map fun t => (t.1,t.2.localize k)

lemma formValue_append (a b : RawForm) : formValue s (a++b) = formValue s a+formValue s b := by
  simp [formValue,List.map_append,List.sum_append]
lemma formValue_scale (c : ℚ) (f : RawForm) :
    formValue s (formScale c f) = (c:ℝ)*formValue s f := by
  simp only [formScale,formValue,List.map_map,Function.comp_def,Rat.cast_mul,mul_assoc]
  exact List.sum_map_mul_left ..
lemma formValue_const (c : ℚ) : formValue s (formConst c) = (c:ℝ) := by
  simp [formConst,formValue,RawCoord.value,marks]
lemma formValue_invariant (k : Int) : formValue s (formInvariant k) = invariant s k := by
  simp [formInvariant,formValue,RawCoord.value,marks_cons,marks_nil,neutral_pair]
lemma formValue_localize (k : Int) (f : RawForm) :
    formValue s (formLocalize k f) = invariant s k*formValue s f := by
  simp only [formLocalize,formValue,List.map_map,Function.comp_def,RawCoord.localize_value]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  ring

/-- Zero marks are removed before using the checked permutation/conjugation relation. -/
def RawCoord.strip : RawCoord → RawCoord
  | .vertex ks => .vertex (ks.filter (fun k => k != 0))
  | .edge a b ks => .edge a b (ks.filter (fun k => k != 0))
lemma RawCoord.strip_value (c : RawCoord) : c.strip.value s = c.value s := by
  cases c with
  | vertex ks => exact vertex_no_zero s ks
  | edge a b ks => exact edge_no_zero s a b ks

def RawCoord.Same (a b : RawCoord) : Prop := a.strip.Equivalent b.strip
instance (a b : RawCoord) : Decidable (a.Same b) := by
  unfold RawCoord.Same
  infer_instance
lemma RawCoord.Same.value_eq {a b : RawCoord} (h : a.Same b) : a.value s = b.value s :=
  (a.strip_value s).symm.trans ((RawCoord.Equivalent.value_eq s h).trans (b.strip_value s))

/-- Finite reader witnesses include actual table lookup and unrestricted torque rewrites. -/
inductive RawReads (table : List RawCoord) : Nat → RawCoord → Prop
  | one (c : RawCoord) (h : c.Same (.vertex [])) : RawReads table 2 c
  | entry (i : Nat) (c d : RawCoord) (h : table[i]? = some d) (he : c.Same d) :
      RawReads table (i+3) c
  | torque (key : Nat) (k : Int) (ks : List Int)
      (h : RawReads table key (.edge (k-1) 1 ks)) : RawReads table key (.edge (k+1) (-1) ks)
  | torqueRev (key : Nat) (k : Int) (ks : List Int)
      (h : RawReads table key (.edge (k+1) (-1) ks)) : RawReads table key (.edge (k-1) 1 ks)
  | same (key : Nat) (a b : RawCoord) (he : a.Same b) (h : RawReads table key b) :
      RawReads table key a

lemma RawReads.value {table : List RawCoord} {key : Nat} {c : RawCoord}
    (h : RawReads table key c) : rawTableValue s table key = c.value s := by
  induction h with
  | one c he => rw [rawTable_one,he.value_eq s]; simp [RawCoord.value,marks]
  | entry i c d ht he => rw [rawTable_entry s table i d ht,he.value_eq s]
  | torque key k ks _ ih => rw [ih]; simp only [RawCoord.value,s.torque_eq]
  | torqueRev key k ks _ ih => rw [ih]; simp only [RawCoord.value,s.torque_eq]
  | same key a b he _ ih => exact ih.trans (he.value_eq s).symm

def readForm (index : RawCoord → Nat) (f : RawForm) : QLin :=
  f.map fun t => (t.1,index t.2)

lemma readForm_value (table : List RawCoord) (index : RawCoord → Nat) (f : RawForm)
    (h : ∀ t ∈ f, RawReads table (index t.2) t.2) :
    qev (rawTableValue s table) (readForm index f) = formValue s f := by
  unfold qev readForm formValue
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [(h t ht).value s]

/-- Actual coefficient checks follow proved atom readers; labels are not proof inputs. -/
lemma checked_form_value (table : List RawCoord) (index : RawCoord → Nat)
    (f : RawForm) (L : QLin)
    (h : ∀ t ∈ f, RawReads table (index t.2) t.2)
    (hc : checkQEq L (readForm index f) = true) :
    qev (rawTableValue s table) L = formValue s f := by
  rw [checkQEq_sound _ _ hc,readForm_value s table index f h]

#print axioms RawReads.value
#print axioms checked_form_value
end Kuramoto.Mu0.LeanFar
