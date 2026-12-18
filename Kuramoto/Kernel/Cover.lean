import Mathlib

/-! Finite closed covers represented by complete split trees. Each split stores both children.
No volume equality or unverified vertex-list assumption is used. -/
namespace Kuramoto.Kernel
variable {D : Type} [DecidableEq D]

structure Box (D : Type) where
  lo : D → ℝ
  hi : D → ℝ

namespace Box
noncomputable def contains (b : Box D) (x : D → ℝ) : Prop :=
  ∀ d, x d ∈ Set.Icc (b.lo d) (b.hi d)
noncomputable def left (b : Box D) (d : D) (cut : ℝ) : Box D :=
  ⟨b.lo, Function.update b.hi d cut⟩
noncomputable def right (b : Box D) (d : D) (cut : ℝ) : Box D :=
  ⟨Function.update b.lo d cut, b.hi⟩

lemma split_cover (b : Box D) (d : D) (cut : ℝ) {x : D → ℝ} (hx : b.contains x) :
    (b.left d cut).contains x ∨ (b.right d cut).contains x := by
  by_cases h : x d ≤ cut
  · left; intro e; by_cases he : e = d
    · subst e; exact ⟨(hx d).1, by simpa [left] using h⟩
    · simpa [left, Function.update_of_ne he] using hx e
  · right; intro e; by_cases he : e = d
    · subst e; exact ⟨by simpa [right] using (le_of_lt (lt_of_not_ge h)), (hx d).2⟩
    · simpa [right, Function.update_of_ne he] using hx e

lemma left_subset (b : Box D) (d : D) {cut : ℝ} (hc : cut ≤ b.hi d)
    {x : D → ℝ} (hx : (b.left d cut).contains x) : b.contains x := by
  intro e; by_cases he : e = d
  · subst e; have h := hx d; simp [left] at h; exact ⟨h.1, h.2.trans hc⟩
  · have h := hx e; simpa [left, Function.update_of_ne he] using h

lemma right_subset (b : Box D) (d : D) {cut : ℝ} (hc : b.lo d ≤ cut)
    {x : D → ℝ} (hx : (b.right d cut).contains x) : b.contains x := by
  intro e; by_cases he : e = d
  · subst e; have h := hx d; simp [right] at h; exact ⟨hc.trans h.1, h.2⟩
  · have h := hx e; simpa [right, Function.update_of_ne he] using h

/-- A finite tree carries a proof for each terminal box; no child can be omitted. -/
inductive Certified (P : (D → ℝ) → Prop) : Box D → Prop
  | leaf (b : Box D) (valid : ∀ x, b.contains x → P x) : Certified P b
  | split (b : Box D) (d : D) (cut : ℝ)
      (inside : cut ∈ Set.Icc (b.lo d) (b.hi d))
      (left : Certified P (b.left d cut)) (right : Certified P (b.right d cut)) : Certified P b

theorem Certified.sound {P : (D → ℝ) → Prop} {b : Box D} (cert : Certified P b)
    {x : D → ℝ} (hx : b.contains x) : P x := by
  induction cert with
  | leaf b h => exact h x hx
  | split b d cut hc hl hr ihl ihr =>
    rcases split_cover b d cut hx with h | h
    · exact ihl h
    · exact ihr h
end Box

/-- Exact closed halfspace splits also cover lower dimensional polytope pieces. -/
theorem halfspace_cover {X : Type} (domain : Set X) (f : X → ℝ) (c : ℝ) :
    domain = (domain ∩ {x | f x ≤ c}) ∪ (domain ∩ {x | c ≤ f x}) := by
  ext x; constructor
  · intro hx; rcases le_total (f x) c with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (h | h) <;> exact h.1

/-- Composition of a supplied finite cover. Coverage is a theorem obligation, not a vertex list. -/
theorem finite_cover_sound {X I : Type} [Fintype I] (root : Set X) (piece : I → Set X)
    (hcover : ∀ x ∈ root, ∃ i, x ∈ piece i) (P : X → Prop)
    (hpiece : ∀ i x, x ∈ piece i → P x) {x : X} (hx : x ∈ root) : P x := by
  obtain ⟨i, hi⟩ := hcover x hx
  exact hpiece i x hi

/-- A complete closed parameter cover of contradiction certificates excludes the root domain. -/
theorem finite_exclusion {X I : Type} [Fintype I] (root : Set X) (piece : I → Set X)
    (hcover : ∀ x ∈ root, ∃ i, x ∈ piece i) (Candidate : X → Prop)
    (hexclude : ∀ i x, x ∈ piece i → Candidate x → False) {x : X}
    (hx : x ∈ root) (hc : Candidate x) : False :=
  finite_cover_sound root piece hcover (fun x => Candidate x → False) hexclude hx hc
end Kuramoto.Kernel
