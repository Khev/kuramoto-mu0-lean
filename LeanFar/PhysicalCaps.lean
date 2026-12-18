import LeanFar.PhysicalLift
import LeanFar.FiniteModel
import LeanFar.CapChain

/-! PROVED: physical affine-objective projection and cap programs. Every step
contains its own exact dual and typed model lift at the preceding box. -/
namespace LeanFar
open LeanBench LeanBench.Sound
lemma GroupedPacket.expression_nonneg (p : GroupedPacket) (v : Nat → ℝ)
    (hf : Feasible p.finiteModel.toModel v) (E : Int) (hE : 0 ≤ E)
    (hw : ∀ fs ∈ p.scalarPieces, nonnegative (fs.map Prod.fst) = true) :
    0 ≤ (E:ℝ)*p.gramValue v+p.scalarValue v+p.equationValue v := by
  have hs : 0 ≤ p.scalarValue v := by
    unfold GroupedPacket.scalarValue
    rw [formsValue_flatten]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨fs,hfs,rfl⟩ := List.mem_map.mp hx
    apply forms_nonneg v fs (hw fs hfs)
    intro f hf'
    exact p.finiteModel.inequalities_hold v hf f.2
      (List.mem_map.mpr ⟨f,List.mem_flatten.mpr ⟨fs,hfs,hf'⟩,rfl⟩)
  have he : p.equationValue v = 0 := by
    apply forms_zero
    intro f hmem
    exact p.finiteModel.equations_hold v hf f.2 (List.mem_map.mpr ⟨f,hmem,rfl⟩)
  have hg : 0 ≤ p.gramValue v := by
    apply grouped_list_nonneg
    intro g hg
    exact p.finiteModel.grams_hold v hf g.1 (List.mem_map.mpr ⟨g,hg,rfl⟩)
  rw [he,add_zero]
  exact add_nonneg (mul_nonneg (by exact_mod_cast hE) hg) hs
end LeanFar

namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar LeanBench LeanBench.Sound
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure DualProjection (box : MomentBox) where
  harmonic : Int
  upper : ℚ
  packet : GroupedPacket
  lift : PhysicalLift box packet.finiteModel.toModel
  objectiveRaw : QLin
  objective : QLin
  objectiveBinding : FormBinding (lift.coordinates.bindings.map Prod.fst)
    objectiveRaw (formInvariant harmonic)
  objectiveCoefficients : checkQEq objective
    (substitute (forwardTable lift.coordinates.bindings) objectiveRaw) = true
  C : Int
  K : Int
  E : Int
  positiveK : 0 < K
  nonnegativeE : 0 ≤ E
  rounding : (C:ℚ)/(K:ℚ) ≤ upper
  weights : ∀ fs ∈ packet.scalarPieces, nonnegative (fs.map Prod.fst) = true
  identity : ∀ v, ev v [(C,2)]-(K:ℝ)*qev v objective =
    (E:ℝ)*packet.gramValue v+packet.scalarValue v+packet.equationValue v

lemma DualProjection.objective_value (box : MomentBox) (p : DualProjection box)
    (hb : BoxHolds s box) :
    qev (fiberTableValue s p.lift.coordinates.fibers) p.objective = invariant s p.harmonic := by
  rw [checkQEq_sound _ _ p.objectiveCoefficients]
  rw [qev_substitute]
  have he : (fun i => qev (fiberTableValue s p.lift.coordinates.fibers)
      (forwardTable p.lift.coordinates.bindings i)) =
      rawTableValue s (p.lift.coordinates.bindings.map Prod.fst) := by
    funext i
    exact p.lift.coordinates.binding s box hb i
  rw [he,p.objectiveBinding.value s,formValue_invariant]

lemma DualProjection.sound (box : MomentBox) (p : DualProjection box)
    (hb : BoxHolds s box) (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    invariant s p.harmonic ≤ (p.upper:ℝ) := by
  let v := fiberTableValue s p.lift.coordinates.fibers
  have hf : Feasible p.packet.finiteModel.toModel v := p.lift.feasible s box _ hb hd hD
  have hn := p.packet.expression_nonneg v hf p.E p.nonnegativeE p.weights
  have hid := p.identity v
  rw [← hid] at hn
  have ho : qev v p.objective = invariant s p.harmonic := p.objective_value s box hb
  rw [ho] at hn
  simp only [ev_cons,ev_nil,hf.one,mul_one,add_zero] at hn
  have hKr : (0:ℝ) < (p.K:ℝ) := by exact_mod_cast p.positiveK
  have hu : invariant s p.harmonic ≤ (p.C:ℝ)/(p.K:ℝ) := by
    apply (le_div_iff₀ hKr).mpr
    nlinarith only [hn]
  apply hu.trans
  exact_mod_cast p.rounding

def tightenBox (box : MomentBox) (k : Int) (upper : ℚ) : MomentBox :=
  fun j => if j = k then ((box j).1,min (box j).2 upper) else box j
lemma BoxHolds.tighten (box : MomentBox) (hb : BoxHolds s box) (k : Int) (upper : ℚ)
    (hu : invariant s k ≤ (upper:ℝ)) : BoxHolds s (tightenBox box k upper) := by
  intro j
  by_cases hj : j = k
  · subst j
    simp only [tightenBox,ite_true,Rat.cast_min]
    exact ⟨(hb k).1,le_min (hb k).2 hu⟩
  · simpa only [tightenBox,if_neg hj] using hb j

inductive ProjectionChain : MomentBox → MomentBox → Type
  | nil (box : MomentBox) : ProjectionChain box box
  | step {box final : MomentBox} (p : DualProjection box)
      (rest : ProjectionChain (tightenBox box p.harmonic p.upper) final) :
      ProjectionChain box final

lemma ProjectionChain.sound {box final : MomentBox} (p : ProjectionChain box final)
    (hb : BoxHolds s box) (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) :
    BoxHolds s final := by
  induction p with
  | nil box => exact hb
  | @step box final p rest ih =>
    exact ih (hb.tighten s box p.harmonic p.upper (p.sound s box hb hd hD))

/-- Closed unions use maximum upper caps and minimum lower caps. -/
def mergeBox (a b : MomentBox) : MomentBox :=
  fun k => (min (a k).1 (b k).1,max (a k).2 (b k).2)
lemma mergeBox_sound (a b : MomentBox) (h : BoxHolds s a ∨ BoxHolds s b) :
    BoxHolds s (mergeBox a b) := by
  intro k
  rcases h with h | h
  · have hl : ((min (a k).1 (b k).1):ℝ) ≤ ((a k).1:ℝ) := by
      exact_mod_cast min_le_left (a k).1 (b k).1
    have hu : ((a k).2:ℝ) ≤ ((max (a k).2 (b k).2):ℝ) := by
      exact_mod_cast le_max_left (a k).2 (b k).2
    exact ⟨hl.trans (h k).1,(h k).2.trans hu⟩
  · have hl : ((min (a k).1 (b k).1):ℝ) ≤ ((b k).1:ℝ) := by
      exact_mod_cast min_le_right (a k).1 (b k).1
    have hu : ((b k).2:ℝ) ≤ ((max (a k).2 (b k).2):ℝ) := by
      exact_mod_cast le_max_right (a k).2 (b k).2
    exact ⟨hl.trans (h k).1,(h k).2.trans hu⟩

/-- Actual analytic starting box, before any SDP projection. -/
def initialBox (lo hi : ℚ) : MomentBox := fun k =>
  if k = 1 then (0,(3071/10000)^2)
  else if k = 2 then (0,(16*(3071/10000)^2-1)/(2-12*(3071/10000)^2))
  else if k = 4 then (1-hi,1-lo) else (0,1)

lemma initialBox_sound (lo hi : ℚ) (hd : DegreeGE s (6929/10000:ℝ))
    (hlo : (lo:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (hi:ℝ)) (hD : 0 < D4 s.θ) :
    BoxHolds s (initialBox lo hi) := by
  intro k
  by_cases h1 : k = 1
  · subst k
    simp only [initialBox,ite_true]
    constructor
    · exact invariant_nonneg s 1
    · simpa [invariant] using analytic_first s hd hD
  by_cases h2 : k = 2
  · subst k
    simp only [initialBox,if_neg h1,ite_true]
    constructor
    · exact invariant_nonneg s 2
    · simpa [invariant] using analytic_second s hd hD
  by_cases h4 : k = 4
  · subst k
    simp only [initialBox,if_neg h1,if_neg h2,ite_true,Rat.cast_sub,Rat.cast_one]
    change 1-(hi:ℝ) ≤ invariant s 4 ∧ invariant s 4 ≤ 1-(lo:ℝ)
    change (lo:ℝ) ≤ 1-invariant s 4 at hlo
    change 1-invariant s 4 ≤ (hi:ℝ) at hhi
    constructor <;> linarith only [hlo,hhi]
  · simp only [initialBox,if_neg h1,if_neg h2,if_neg h4]
    exact ⟨invariant_nonneg s k,invariant_le_one s k⟩

/-- A complete checked cap program has no extra projection-validity premise. -/
theorem ProjectionChain.from_initial (lo hi : ℚ) {final : MomentBox}
    (p : ProjectionChain (initialBox lo hi) final) (hd : DegreeGE s (6929/10000:ℝ))
    (hlo : (lo:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (hi:ℝ)) (hD : 0 < D4 s.θ) :
    BoxHolds s final :=
  p.sound s (initialBox_sound s lo hi hd hlo hhi hD) hd hD

#print axioms DualProjection.sound
#print axioms ProjectionChain.from_initial
#print axioms mergeBox_sound
end Kuramoto.Mu0.LeanFar
