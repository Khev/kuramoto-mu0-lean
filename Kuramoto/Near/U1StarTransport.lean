import Kuramoto.Near.U1Frame
import Kuramoto.Near.U1Near2
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def anchorWeight (U Z : ℝ) (i : Fin 4) : ℝ := ![Z,U,Z,U] i
def starIndex (i : Fin 4) (b : Bool) (j : Fin 4) : Fin 4 := if b then i-j else j-i
def rotateVector (i : Fin 4) (b : Bool) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![![-v 0,orient b*v 1],![orient b*v 1,v 0],![v 0,-orient b*v 1],![-orient b*v 1,-v 0]] i

lemma rotate_distance (i : Fin 4) (b : Bool) (v w : Fin 2 → ℝ) :
    (∑ k, (rotateVector i b v k-rotateVector i b w k)^2) = ∑ k, (v k-w k)^2 := by
  cases b <;> fin_cases i <;> norm_num [rotateVector,orient,Fin.sum_univ_two] <;> ring
lemma star_reference (U Z : ℝ) (h : U+Z=1) (i j : Fin 4) (b : Bool) :
    rotateVector i b (Star.ref (anchorWeight U Z i) (starIndex i b j)) = reference U Z j := by
  have hu : 1-Z=U := by linarith only [h]
  have hz : 1-U=Z := by linarith only [h]
  cases b <;> fin_cases i <;> fin_cases j <;>
    ext k <;> fin_cases k <;>
    norm_num [rotateVector,orient,Star.ref,anchorWeight,starIndex,reference,E,hu,hz]
lemma rotate_reference_distance (U Z : ℝ) (h : U+Z=1) (i j : Fin 4) (b : Bool)
    (v : Fin 2 → ℝ) :
    (∑ k, (rotateVector i b v k-reference U Z j k)^2) =
      Star.dist v (Star.ref (anchorWeight U Z i) (starIndex i b j)) := by
  rw [←star_reference U Z h i j b,rotate_distance]
  rfl

lemma relative_phase (i j : Fin 4) (b : Bool) (u v : ℝ) :
    phaseS i (orient b*u) j (orient b*v) = orient b*phaseS 0 u (starIndex i b j) v ∧
    phaseC i (orient b*u) j (orient b*v) = phaseC 0 u (starIndex i b j) v := by
  cases b
  · fin_cases i <;> fin_cases j
    · change phaseS 0 (orient false*u) 0 (orient false*v) = orient false*phaseS 0 u 0 v ∧ phaseC 0 (orient false*u) 0 (orient false*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient false*u) 1 (orient false*v) = orient false*phaseS 0 u 1 v ∧ phaseC 0 (orient false*u) 1 (orient false*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient false*u) 2 (orient false*v) = orient false*phaseS 0 u 2 v ∧ phaseC 0 (orient false*u) 2 (orient false*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient false*u) 3 (orient false*v) = orient false*phaseS 0 u 3 v ∧ phaseC 0 (orient false*u) 3 (orient false*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient false*u) 0 (orient false*v) = orient false*phaseS 0 u 3 v ∧ phaseC 1 (orient false*u) 0 (orient false*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient false*u) 1 (orient false*v) = orient false*phaseS 0 u 0 v ∧ phaseC 1 (orient false*u) 1 (orient false*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient false*u) 2 (orient false*v) = orient false*phaseS 0 u 1 v ∧ phaseC 1 (orient false*u) 2 (orient false*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient false*u) 3 (orient false*v) = orient false*phaseS 0 u 2 v ∧ phaseC 1 (orient false*u) 3 (orient false*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient false*u) 0 (orient false*v) = orient false*phaseS 0 u 2 v ∧ phaseC 2 (orient false*u) 0 (orient false*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient false*u) 1 (orient false*v) = orient false*phaseS 0 u 3 v ∧ phaseC 2 (orient false*u) 1 (orient false*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient false*u) 2 (orient false*v) = orient false*phaseS 0 u 0 v ∧ phaseC 2 (orient false*u) 2 (orient false*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient false*u) 3 (orient false*v) = orient false*phaseS 0 u 1 v ∧ phaseC 2 (orient false*u) 3 (orient false*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient false*u) 0 (orient false*v) = orient false*phaseS 0 u 1 v ∧ phaseC 3 (orient false*u) 0 (orient false*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient false*u) 1 (orient false*v) = orient false*phaseS 0 u 2 v ∧ phaseC 3 (orient false*u) 1 (orient false*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient false*u) 2 (orient false*v) = orient false*phaseS 0 u 3 v ∧ phaseC 3 (orient false*u) 2 (orient false*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient false*u) 3 (orient false*v) = orient false*phaseS 0 u 0 v ∧ phaseC 3 (orient false*u) 3 (orient false*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
  · fin_cases i <;> fin_cases j
    · change phaseS 0 (orient true*u) 0 (orient true*v) = orient true*phaseS 0 u 0 v ∧ phaseC 0 (orient true*u) 0 (orient true*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient true*u) 1 (orient true*v) = orient true*phaseS 0 u 3 v ∧ phaseC 0 (orient true*u) 1 (orient true*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient true*u) 2 (orient true*v) = orient true*phaseS 0 u 2 v ∧ phaseC 0 (orient true*u) 2 (orient true*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 0 (orient true*u) 3 (orient true*v) = orient true*phaseS 0 u 1 v ∧ phaseC 0 (orient true*u) 3 (orient true*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient true*u) 0 (orient true*v) = orient true*phaseS 0 u 1 v ∧ phaseC 1 (orient true*u) 0 (orient true*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient true*u) 1 (orient true*v) = orient true*phaseS 0 u 0 v ∧ phaseC 1 (orient true*u) 1 (orient true*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient true*u) 2 (orient true*v) = orient true*phaseS 0 u 3 v ∧ phaseC 1 (orient true*u) 2 (orient true*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 1 (orient true*u) 3 (orient true*v) = orient true*phaseS 0 u 2 v ∧ phaseC 1 (orient true*u) 3 (orient true*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient true*u) 0 (orient true*v) = orient true*phaseS 0 u 2 v ∧ phaseC 2 (orient true*u) 0 (orient true*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient true*u) 1 (orient true*v) = orient true*phaseS 0 u 1 v ∧ phaseC 2 (orient true*u) 1 (orient true*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient true*u) 2 (orient true*v) = orient true*phaseS 0 u 0 v ∧ phaseC 2 (orient true*u) 2 (orient true*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 2 (orient true*u) 3 (orient true*v) = orient true*phaseS 0 u 3 v ∧ phaseC 2 (orient true*u) 3 (orient true*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient true*u) 0 (orient true*v) = orient true*phaseS 0 u 3 v ∧ phaseC 3 (orient true*u) 0 (orient true*v) = phaseC 0 u 3 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient true*u) 1 (orient true*v) = orient true*phaseS 0 u 2 v ∧ phaseC 3 (orient true*u) 1 (orient true*v) = phaseC 0 u 2 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient true*u) 2 (orient true*v) = orient true*phaseS 0 u 1 v ∧ phaseC 3 (orient true*u) 2 (orient true*v) = phaseC 0 u 1 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
    · change phaseS 3 (orient true*u) 3 (orient true*v) = orient true*phaseS 0 u 0 v ∧ phaseC 3 (orient true*u) 3 (orient true*v) = phaseC 0 u 0 v
      constructor <;> norm_num [phaseS,phaseC,orient,turn] <;> ring
lemma relative_delta (j : Fin 4) (u v : ℝ) :
    phaseS 0 u j v=Real.sin (Star.delta j+v-u) ∧
    phaseC 0 u j v=Real.cos (Star.delta j+v-u) := by
  fin_cases j <;> constructor <;>
    norm_num [phaseS,phaseC,Star.delta,turn,Real.sin_add,Real.cos_add,
      Real.sin_sub,Real.cos_sub,neg_div] <;> ring

lemma signed_abs (u : ℝ) : orient (decide (u<0))*|u|=u := by
  by_cases h : u<0
  · simp [orient,h,abs_of_neg h]
  · simp [orient,h,abs_of_nonneg (le_of_not_gt h)]

/-- Concrete outer recipe in the same Euclidean coordinates as the inner cfg. -/
def outerRecipe (V : ℝ) (i : Fin 4) (u : ℝ) : Star.Recipe :=
  let r := Star.choose (anchorWeight (a+V) (b-V) i) |u|
  ⟨r.β,orient (decide (u<0))*r.τ,rotateVector i (decide (u<0)) r.v⟩

def referenceActual (V : ℝ) (i : Fin 4) (u : ℝ) (j : Fin 4) :=
  (outerRecipe V i u).β+(outerRecipe V i u).τ*phaseS i u j 0+
    (∑ k, ((outerRecipe V i u).v k-reference (a+V) (b-V) j k)^2)*phaseC i u j 0

lemma outer_reference_value (V : ℝ) (i j : Fin 4) (u : ℝ) :
    referenceActual V i u j =
      Star.referenceValue (anchorWeight (a+V) (b-V) i) |u|
        (Star.choose (anchorWeight (a+V) (b-V) i) |u|) (starIndex i (decide (u<0)) j) := by
  have he := relative_phase i j (decide (u<0)) |u| 0
  simp only [mul_zero,signed_abs] at he
  have hd := relative_delta (starIndex i (decide (u<0)) j) |u| 0
  simp only [add_zero] at hd
  unfold referenceActual outerRecipe
  dsimp only
  rw [rotate_reference_distance (a+V) (b-V) (by unfold a;ring),he.1,he.2,hd.1,hd.2]
  unfold Star.referenceValue Star.refKernel
  cases hu : (decide (u<0)) <;> simp [orient,hu] <;> ring

lemma starIndex_equiv (i : Fin 4) (b : Bool) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ j, e j=starIndex i b j := by
  cases b
  · exact ⟨Equiv.addRight (-i),fun j => by simp [starIndex,sub_eq_add_neg]⟩
  · refine ⟨Equiv.trans (Equiv.neg (Fin 4)) (Equiv.addRight i),?_⟩
    intro j
    simp [starIndex,sub_eq_add_neg,add_comm]

/-- The Q/D credit is now attached to the actual reference vectors on every sheet and sign. -/
theorem actual_reference_stars {V r t u : ℝ} (hh : Assumptions V r t)
    (hu : |u| ≤ Real.pi/4) (i : Fin 4) {X : Fin 4 → ℝ}
    (hX : ∀ j, 0 ≤ X j ∧ X j ≤ Star.cap) :
    0 ≤ (outerRecipe V i u).β ∧
    (∑ j, X j*max (referenceActual V i u j) 0)-mu0*(outerRecipe V i u).β ≤
      -credit u*u^2 := by
  obtain ⟨ha,hb⟩ := parameter_weights hh
  have hw : 12/25 ≤ anchorWeight (a+V) (b-V) i ∧ anchorWeight (a+V) (b-V) i ≤ 13/25 := by
    fin_cases i
    · simpa [anchorWeight,Span] using hb
    · simpa [anchorWeight,Span] using ha
    · simpa [anchorWeight,Span] using hb
    · simpa [anchorWeight,Span] using ha
  obtain ⟨e,he⟩ := starIndex_equiv i (decide (u<0))
  let Y : Fin 4 → ℝ := fun j => X (e.symm j)
  have hY : ∀ j, 0 ≤ Y j ∧ Y j ≤ Star.cap := fun j => hX _
  have hs := Star.reference_stars hw (abs_nonneg u) hu hY
  refine ⟨hs.1,?_⟩
  have hsum : (∑ j, X j*max (referenceActual V i u j) 0) =
      ∑ j, Y j*max (Star.referenceValue (anchorWeight (a+V) (b-V) i) |u|
        (Star.choose (anchorWeight (a+V) (b-V) i) |u|) j) 0 := by
    conv_rhs => rw [←Equiv.sum_comp e]
    apply sum_congr rfl
    intro j _
    rw [outer_reference_value,←he]
    simp [Y]
  rw [hsum]
  simpa [outerRecipe,credit,sq_abs] using hs.2
end
end Kuramoto.Near.Ultra.AngularData
