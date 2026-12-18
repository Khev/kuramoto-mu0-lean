import LeanFar.PhysicalLift

/-! PROVED: a finite reader checker; its output only produces actual table/torque readers. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar

def checkRawRead (table : List RawCoord) (key : Nat) (c : RawCoord) : Bool :=
  if key = 2 then decide (c.Same (.vertex [])) else
  if 3 ≤ key then
    match table[key-3]? with
    | none => false
    | some d => decide (c.Same d) ||
      match c with
      | .vertex _ => false
      | .edge a b ms =>
        (if b = -1 then decide ((RawCoord.edge (a-2) 1 ms).Same d)
         else if b = 1 then decide ((RawCoord.edge (a+2) (-1) ms).Same d)
         else false)
  else false

lemma checkRawRead_sound (table : List RawCoord) (key : Nat) (c : RawCoord)
    (h : checkRawRead table key c = true) : RawReads table key c := by
  unfold checkRawRead at h
  split_ifs at h with h2 h3
  · subst key
    exact .one c (of_decide_eq_true h)
  · cases he : table[key-3]? with
    | none => simp [he] at h
    | some d =>
      simp only [he,Bool.or_eq_true] at h
      have hk : key-3+3 = key := by omega
      rcases h with h | h
      · rw [← hk]
        exact .entry (key-3) c d he (of_decide_eq_true h)
      · cases c with
        | vertex ms => simp at h
        | edge a b ms =>
          dsimp only at h
          split_ifs at h with hm hp
          · subst b
            have hr : RawReads table key (.edge (a-2) 1 ms) := by
              rw [← hk]
              exact .entry (key-3) _ d he (of_decide_eq_true h)
            have hh := RawReads.torque key (a-1) ms (by convert hr using 1 <;> congr 1 <;> omega)
            convert hh using 1 <;> congr 1 <;> omega
          · subst b
            have hr : RawReads table key (.edge (a+2) (-1) ms) := by
              rw [← hk]
              exact .entry (key-3) _ d he (of_decide_eq_true h)
            have hh := RawReads.torqueRev key (a+1) ms (by convert hr using 1 <;> congr 1 <;> omega)
            convert hh using 1 <;> congr 1 <;> omega

def checkFormReads (table : List RawCoord) (index : RawCoord → Nat) (form : RawForm) : Bool :=
  form.all fun t => checkRawRead table (index t.2) t.2

def FormBinding.of_check (table : List RawCoord) (index : RawCoord → Nat)
    (row : QLin) (form : RawForm) (reads : checkFormReads table index form = true)
    (coefficients : checkQEq row (readForm index form) = true) : FormBinding table row form where
  index := index
  reads t ht := checkRawRead_sound table (index t.2) t.2 (List.all_eq_true.mp reads t ht)
  coefficients := coefficients

#print axioms checkRawRead_sound
#print axioms FormBinding.of_check
end Kuramoto.Mu0.LeanFar
