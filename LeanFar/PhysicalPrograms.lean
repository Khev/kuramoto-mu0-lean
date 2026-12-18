import LeanFar.PhysicalCaps

/-! PROVED: branching cap programs for the frozen union-parent caps. Original
six-step chains may apply on subbands; their bounds are merged only after the
actual invariant split. Every weakening is a checked rational interval inclusion. -/
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

def raiseBox (box : MomentBox) (k : Int) (lower : ℚ) : MomentBox :=
  fun j => if j = k then (max (box j).1 lower,(box j).2) else box j
lemma BoxHolds.raise (box : MomentBox) (hb : BoxHolds s box) (k : Int) (lower : ℚ)
    (hl : (lower:ℝ) ≤ invariant s k) : BoxHolds s (raiseBox box k lower) := by
  intro j
  by_cases hj : j = k
  · subst j
    simp only [raiseBox,ite_true,Rat.cast_max]
    exact ⟨max_le (hb k).1 hl,(hb k).2⟩
  · simpa only [raiseBox,if_neg hj] using hb j

def BoxIncluded (a b : MomentBox) : Prop :=
  ∀ k, (b k).1 ≤ (a k).1 ∧ (a k).2 ≤ (b k).2
lemma BoxIncluded.sound (a b : MomentBox) (h : BoxIncluded a b) (ha : BoxHolds s a) :
    BoxHolds s b := by
  intro k
  have hl : ((b k).1:ℝ) ≤ ((a k).1:ℝ) := by exact_mod_cast (h k).1
  have hu : ((a k).2:ℝ) ≤ ((b k).2:ℝ) := by exact_mod_cast (h k).2
  exact ⟨hl.trans (ha k).1,(ha k).2.trans hu⟩

inductive CapProgram : MomentBox → MomentBox → Type
  | chain {a b : MomentBox} (p : ProjectionChain a b) : CapProgram a b
  | weaken {a b : MomentBox} (inclusion : BoxIncluded a b) : CapProgram a b
  | trans {a b c : MomentBox} (first : CapProgram a b) (second : CapProgram b c) : CapProgram a c
  | split {box final : MomentBox} (k : Int) (cut : ℚ)
      (left : CapProgram (tightenBox box k cut) final)
      (right : CapProgram (raiseBox box k cut) final) : CapProgram box final

lemma CapProgram.sound {a b : MomentBox} (p : CapProgram a b) (ha : BoxHolds s a)
    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) : BoxHolds s b := by
  induction p with
  | chain p => exact p.sound s ha hd hD
  | weaken inclusion => exact inclusion.sound s _ _ ha
  | trans first second ih1 ih2 => exact ih2 (ih1 ha)
  | @split box final k cut left right ihl ihr =>
    rcases le_total (invariant s k) (cut:ℝ) with h | h
    · exact ihl (ha.tighten s box k cut h)
    · exact ihr (ha.raise s box k cut h)

lemma CapProgram.from_initial (lo hi : ℚ) {final : MomentBox}
    (p : CapProgram (initialBox lo hi) final) (hd : DegreeGE s (6929/10000:ℝ))
    (hlo : (lo:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (hi:ℝ)) (hD : 0 < D4 s.θ) :
    BoxHolds s final := p.sound s (initialBox_sound s lo hi hd hlo hhi hD) hd hD

/-- Both component bounds embed in their lower-minimum/upper-maximum box. -/
lemma left_in_merge (a b : MomentBox) : BoxIncluded a (mergeBox a b) := by
  intro k
  exact ⟨min_le_left _ _,le_max_left _ _⟩
lemma right_in_merge (a b : MomentBox) : BoxIncluded b (mergeBox a b) := by
  intro k
  exact ⟨min_le_right _ _,le_max_right _ _⟩

#print axioms CapProgram.sound
#print axioms CapProgram.from_initial
end Kuramoto.Mu0.LeanFar
