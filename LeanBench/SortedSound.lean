import LeanBench.Sound
import LeanBench.Sorted
namespace LeanBench.Sound
variable (v : Nat → ℝ)

lemma entry_sound (k : Nat) (c : Int) (L : Lin) (K : Lin → Bool)
    (h : entry k c L K = true) :
    ∃ L', K L' = true ∧ ev v L = (c : ℝ)*v k + ev v L' := by
  by_cases hc : c = 0
  · simp [entry, forceI_eq, hc] at h
    exact ⟨L,h,by simp [hc]⟩
  · cases L with
    | nil => simp [entry, forceI_eq, hc] at h
    | cons x ds =>
      obtain ⟨d,j⟩ := x
      simp only [entry, forceI_eq, beq_iff_eq, hc, ↓reduceIte, Bool.and_eq_true] at h
      rcases h with ⟨⟨hkj,hcd⟩,hK⟩
      subst j; subst d
      exact ⟨ds,hK,rfl⟩

lemma addSorted_sound (n : Nat) (p q : Int) (a b L : Lin)
    (h : addSorted n p q a b L = true) :
    ev v L = (p : ℝ)*ev v a + (q : ℝ)*ev v b := by
  induction n generalizing a b L with
  | zero =>
    cases a <;> cases b <;> cases L <;> simp [addSorted] at h ⊢
  | succ n ih =>
    cases a with
    | nil =>
      cases b with
      | nil =>
        cases L <;> simp [addSorted] at h ⊢
      | cons b bs =>
        obtain ⟨d,j⟩ := b
        obtain ⟨L',hK,hL⟩ := entry_sound v j (q*d) L (fun L => addSorted n p q [] bs L) h
        have ht := ih [] bs L' hK
        rw [hL,ht]
        simp only [ev_cons,ev_nil]; push_cast; ring
    | cons a as =>
      obtain ⟨c,i⟩ := a
      cases b with
      | nil =>
        obtain ⟨L',hK,hL⟩ := entry_sound v i (p*c) L (fun L => addSorted n p q as [] L) h
        have ht := ih as [] L' hK
        rw [hL,ht]
        simp only [ev_cons,ev_nil]; push_cast; ring
      | cons b bs =>
        obtain ⟨d,j⟩ := b
        by_cases hij : i = j
        · subst j
          simp only [addSorted, beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨L',hK,hL⟩ := entry_sound v i (p*c+q*d) L (fun L => addSorted n p q as bs L) h
          have ht := ih as bs L' hK
          rw [hL,ht]
          simp only [ev_cons,ev_nil]; push_cast; ring
        · by_cases hij' : i < j
          · simp only [addSorted, beq_iff_eq, hij, hij', ↓reduceIte] at h
            obtain ⟨L',hK,hL⟩ := entry_sound v i (p*c) L (fun L => addSorted n p q as ((d,j)::bs) L) h
            have ht := ih as ((d,j)::bs) L' hK
            rw [hL,ht]
            simp only [ev_cons,ev_nil]; push_cast; ring
          · simp only [addSorted, beq_iff_eq, hij, hij', ↓reduceIte] at h
            obtain ⟨L',hK,hL⟩ := entry_sound v j (q*d) L (fun L => addSorted n p q ((c,i)::as) bs L) h
            have ht := ih ((c,i)::as) bs L' hK
            rw [hL,ht]
            simp only [ev_cons,ev_nil]; push_cast; ring

/-- PROVED: accepted weighted sorted merging is an exact identity over real coordinates. -/
theorem checkAdd_sound (p q : Int) (a b L : Lin)
    (h : checkAdd p q a b L = true) :
    ev v L = (p : ℝ)*ev v a + (q : ℝ)*ev v b :=
  addSorted_sound v _ p q a b L h

end LeanBench.Sound
