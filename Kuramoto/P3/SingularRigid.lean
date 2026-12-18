import Kuramoto.P3.SingularCubic
import Kuramoto.P3.WeightTheorem

/-! PROVED. Rigid chart directions, absolute radial control and integrability
of the corrected-energy majorant at a nonsynchronous square. -/
open MeasureTheory Metric Filter Set Finset
open scoped RealInnerProductSpace ENNReal Topology
namespace Kuramoto.P3
namespace RigidProfile
variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  (P : RigidProfile I X)

lemma coordinate_bound [FiniteDimensional ℝ X] (hm : ∀ i, 1 ≤ P.mass i)
    (hinj : ∀ x, P.beta x=0 → (∀ i, P.rel i x=0) → x=0) :
    ∃ M ≥ (0 : ℝ), ∀ x : X, ‖x‖ ≤ M*(|P.beta x|+Real.sqrt (∑ i, P.mass i*(P.rel i x)^2)) := by
  let A : X →L[ℝ] ℝ × (I → ℝ) := P.beta.prod (ContinuousLinearMap.pi P.rel)
  have hin : A.toLinearMap.ker=⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact hinj x (congrArg Prod.fst hx) (fun i => congrArg (fun p => p.2 i) hx)
  obtain ⟨g,hg⟩ := A.toLinearMap.exists_leftInverse_of_injective hin
  let B := g.toContinuousLinearMap
  refine ⟨‖B‖,norm_nonneg _,fun x => ?_⟩
  have hBA : B (A x)=x := by
    change (g.comp A.toLinearMap) x=x
    rw [hg]; rfl
  have h := B.le_opNorm (A x)
  rw [hBA] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (norm_nonneg _))
  rw [Prod.norm_def]
  refine max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_add_of_nonneg_of_le (abs_nonneg _) ?_)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  change ‖P.rel i x‖ ≤ _
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h1 := single_le_sum (s := univ) (f := fun k => P.mass k*(P.rel k x)^2)
    (fun k _ => mul_nonneg (zero_le_one.trans (hm k)) (sq_nonneg _)) (mem_univ i)
  exact (le_mul_of_one_le_left (sq_nonneg _) (hm i)).trans h1

lemma reflected (x : X) : P.val (-x) = -P.val x ∧ P.sqGrad (-x)=P.sqGrad x := by
  have hq : P.Q (-x)=P.Q x := by simp [Q,y,neg_div]
  have hh : P.H (-x)= -P.H x := by simp [H,y,h,neg_div,sum_neg_distrib]
  simp [val,sqGrad,mid,hq,hh,b,c,y,h,neg_div]

end RigidProfile

namespace ComponentChart
variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] [DecidableEq I]
    (label : V → I ⊕ Bool) (surj : Function.Surjective label) (side : I → Bool) (count : I → ℕ)

noncomputable def directions : (pieces label surj side count).profile.Directions := by
  let u := fun k => size label k • crow label surj k
  have hu (j k) : inner ℝ (crow label surj j) (u k) =
      (if j=k then 1 else 0)-size label k*(Fintype.card V:ℝ)⁻¹ := by
    unfold u; rw [real_inner_smul_right (crow label surj j) (crow label surj k) (size label k),c_gram,mul_sub]
    by_cases hh : j=k
    · subst j; simp [mul_inv_cancel₀ (size_pos label surj k).ne']
    · simp [hh]
  refine ⟨u (.inr false)-u (.inr true),fun i => u (.inl i),?_,?_,?_,?_⟩
  · simp [pieces,SquarePieces.profile,SquarePieces.axis,
      inner_sub_right,hu]; ring
  · intro i
    simp [pieces,SquarePieces.profile,SquarePieces.offset,
      inner_sub_right,hu]; ring
  · intro i
    simp [pieces,SquarePieces.profile,SquarePieces.axis,hu]
  · intro i j _
    simp [pieces,SquarePieces.profile,SquarePieces.offset,
      hu]; ring

end ComponentChart
end Kuramoto.P3
