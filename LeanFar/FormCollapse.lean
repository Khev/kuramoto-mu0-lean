import LeanFar.PhysicalForms

/-! Exact syntax-level cancellation before requiring archive readers. -/
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

def insertFormTerm (t : ℚ × RawCoord) : RawForm → RawForm
  | [] => if t.1 = 0 then [] else [t]
  | u::rest => if t.2.Same u.2 then
      if t.1+u.1 = 0 then rest else (t.1+u.1,u.2)::rest
    else u::insertFormTerm t rest

def collapseForm : RawForm → RawForm
  | [] => []
  | t::rest => insertFormTerm t (collapseForm rest)

lemma insertFormTerm_value (t : ℚ × RawCoord) (f : RawForm) :
    formValue s (insertFormTerm t f) = (t.1:ℝ)*t.2.value s+formValue s f := by
  induction f with
  | nil =>
    simp only [insertFormTerm]
    split_ifs with h
    · simp [formValue,h]
    · simp [formValue]
  | cons u rest ih =>
    simp only [insertFormTerm]
    split_ifs with he hz
    · have heq := he.value_eq s
      have hzero : (t.1:ℝ)+(u.1:ℝ) = 0 := by exact_mod_cast hz
      simp only [formValue,List.map_cons,List.sum_cons]
      rw [heq]
      linear_combination -(u.2.value s)*hzero
    · have heq := he.value_eq s
      simp only [formValue,List.map_cons,List.sum_cons,Rat.cast_add]
      rw [heq]
      ring
    · simp only [formValue,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ring

lemma collapseForm_value (f : RawForm) : formValue s (collapseForm f) = formValue s f := by
  induction f with
  | nil => rfl
  | cons t rest ih =>
    rw [collapseForm,insertFormTerm_value,ih]
    rfl

#print axioms insertFormTerm_value
#print axioms collapseForm_value
end Kuramoto.Mu0.LeanFar
