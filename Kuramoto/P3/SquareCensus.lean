import Kuramoto.P3.EdgeFrame
import Kuramoto.P3.RigidProfile

/-! PROVED. Recover the physical rigid energy, force and trace from the finite
multiset of oriented quarter-edge rows. This multiset is fixed at the square. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace EdgeFrame
noncomputable def signedRow (F : EdgeFrame ι X Z) (i : ι) := Real.sin (F.phase i) • F.rigid i

lemma rigid_row_identities (F : EdgeFrame ι X Z) (hf : F.squareRows) (x : X) :
    F.energy x 0=∑ i, Real.sin (inner ℝ (F.signedRow i) x) ∧
    F.gx x 0=∑ i, Real.cos (inner ℝ (F.signedRow i) x) • F.signedRow i ∧
    F.traceXX x 0=∑ i, -Real.sin (inner ℝ (F.signedRow i) x)*‖F.signedRow i‖^2 := by
  have hsin (i) (hi : Real.cos (F.phase i)=0) :
      Real.sin (F.phase i)=1 ∨ Real.sin (F.phase i)= -1 := by
    have h := Real.sin_sq_add_cos_sq (F.phase i)
    rw [hi] at h
    rcases le_total 0 (Real.sin (F.phase i)) with hn|hn
    · left; nlinarith
    · right; nlinarith
  refine ⟨sum_congr rfl fun i _ => ?_,sum_congr rfl fun i _ => ?_,sum_congr rfl fun i _ => ?_⟩ <;>
    rcases hf i with hi|hi
  all_goals first
    | (have a := hsin i hi; rcases a with hj|hj <;>
        simp [signedRow,angle,Real.cos_add,Real.sin_add,hi,hj])
    | simp [signedRow,angle,hi]

end EdgeFrame

structure SquarePieces (I X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  positive : I → Bool
  count : I → ℕ
  invSize : I → ℝ
  invB : ℝ
  invD : ℝ
  row : I → X
  rowB : X
  rowD : X

namespace SquarePieces
variable {I : Type*} [Fintype I] (A : SquarePieces I X)

def sign (i : I) : ℝ := if A.positive i then 1 else -1
noncomputable def axis := (2:ℝ)⁻¹ • (A.rowB-A.rowD)
noncomputable def offset (i : I) := A.row i-(2:ℝ)⁻¹ • (A.rowB+A.rowD)
noncomputable def plusRow (i : I) := -A.sign i • (A.axis+A.offset i)
noncomputable def minusRow (i : I) := -A.sign i • (A.axis-A.offset i)
noncomputable def profile : RigidProfile I X where
  sign := A.sign
  mass i := A.count i
  rate i := (A.count i : ℝ)*A.invSize i
  invB := A.invB
  invD := A.invD
  beta := innerSL ℝ A.axis
  rel i := innerSL ℝ (A.offset i)
noncomputable def rowBag : Multiset X := ∑ i,
  (Multiset.replicate (A.count i) (A.plusRow i)+Multiset.replicate (A.count i) (A.minusRow i))

/-- Finite multiset identity, allowing arbitrary internal and unused zero rows. -/
def Census (F : EdgeFrame ι X Z) : Prop :=
  ∃ n : ℕ, (univ : Finset ι).val.map F.signedRow=A.rowBag+Multiset.replicate n 0

lemma census_sum {Y : Type*} [AddCommMonoid Y] {F : EdgeFrame ι X Z}
    (hc : A.Census F) (f : X → Y) (hf : f 0=0) :
    ∑ i, f (F.signedRow i) = ∑ i, A.count i • (f (A.plusRow i)+f (A.minusRow i)) := by
  obtain ⟨n,h⟩ := hc
  let L : Multiset X →+ Y := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)
  have hh := congrArg L h
  change L _ = _ at hh
  rw [map_add] at hh
  have hrep (k : ℕ) (u : X) : L (Multiset.replicate k u)=k • f u := by
    simp [L]
  rw [hrep,hf,nsmul_zero,add_zero] at hh
  unfold rowBag at hh
  simp only [map_sum,map_add,hrep,← smul_add] at hh
  convert hh using 1
  change _ = ((univ.val.map F.signedRow).map f).sum
  rw [Multiset.map_map]; rfl

lemma pair_sin (i : I) (x : X) :
    Real.sin (inner ℝ (A.plusRow i) x)+Real.sin (inner ℝ (A.minusRow i) x)=
    -2*A.sign i*Real.sin (inner ℝ A.axis x)*Real.cos (inner ℝ (A.offset i) x) := by
  cases ht : A.positive i <;>
    simp [plusRow,minusRow,sign,ht,inner_add_left,inner_sub_left,Real.sin_add,Real.sin_sub] <;> ring

lemma pair_force (i : I) (x : X) :
    Real.cos (inner ℝ (A.plusRow i) x) • A.plusRow i+
    Real.cos (inner ℝ (A.minusRow i) x) • A.minusRow i=
    (-2*A.sign i*Real.cos (inner ℝ A.axis x)*Real.cos (inner ℝ (A.offset i) x)) • A.axis+
    (2*A.sign i*Real.sin (inner ℝ A.axis x)*Real.sin (inner ℝ (A.offset i) x)) • A.offset i := by
  cases ht : A.positive i <;>
    simp [plusRow,minusRow,sign,ht,inner_add_left,inner_sub_left,Real.cos_add,Real.cos_sub] <;> module

private lemma norm_rows (i : I) :
    ‖A.plusRow i‖=‖A.row i-A.rowD‖ ∧ ‖A.minusRow i‖=‖A.rowB-A.row i‖ := by
  have hp : A.axis+A.offset i=A.row i-A.rowD := by unfold axis offset; module
  have hm : A.axis-A.offset i=A.rowB-A.row i := by unfold axis offset; module
  cases ht : A.positive i <;> simp [plusRow,minusRow,hp,hm,sign,ht,norm_sub_rev]

lemma pair_trace (i : I) (x : X)
    (hd : ‖A.row i-A.rowD‖^2=A.invSize i+A.invD)
    (hb : ‖A.rowB-A.row i‖^2=A.invSize i+A.invB) :
    -Real.sin (inner ℝ (A.plusRow i) x)*‖A.plusRow i‖^2+
    -Real.sin (inner ℝ (A.minusRow i) x)*‖A.minusRow i‖^2 =
    A.sign i*(2*A.invSize i*Real.sin (inner ℝ A.axis x)*Real.cos (inner ℝ (A.offset i) x)+
      (A.invB+A.invD)*Real.sin (inner ℝ A.axis x)*Real.cos (inner ℝ (A.offset i) x)+
      (A.invD-A.invB)*Real.cos (inner ℝ A.axis x)*Real.sin (inner ℝ (A.offset i) x)) := by
  rw [(A.norm_rows i).1,(A.norm_rows i).2,hd,hb]
  cases ht : A.positive i <;>
    simp [plusRow,minusRow,sign,ht,inner_add_left,inner_sub_left,Real.sin_add,Real.sin_sub] <;> ring

end SquarePieces
end Kuramoto.P3
