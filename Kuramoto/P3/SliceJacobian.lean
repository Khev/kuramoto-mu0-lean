import Kuramoto.P3.SquareWeight

/-! PROVED. Differential on a tangent graph and Jacobi's identity for actual
projected matrix volume. The determinant formula also holds at singular maps. -/
open Finset Matrix
open scoped RealInnerProductSpace
namespace Kuramoto.P3

lemma det_hasDerivAt_of_left_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t : ℝ} {H : Matrix n n ℝ}
    (hA : HasDerivAt A (H*A t) t) :
    HasDerivAt (fun u => (A u).det) ((A t).det*H.trace) t := by
  let f : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ :=
    { (detRowAlternating (n := n) (R := ℝ)).toMultilinearMap with cont := by change Continuous (Matrix.det : Matrix n n ℝ → ℝ); fun_prop }
  have hh := (f.hasFDerivAt (A t)).comp_hasDerivAt t hA
  change HasDerivAt (fun u => (A u).det) (f.linearDeriv (A t) (H*A t)) t at hh
  convert hh using 1
  rw [ContinuousMultilinearMap.linearDeriv_apply f (fun i => A t i) (fun i => (H*A t) i)]
  change (A t).det*H.trace = ∑ i, ((A t).updateRow i ((H*A t) i)).det
  have he (i : n) : (H*A t) i = ∑ j, H i j • A t j := by
    funext k; rw [Matrix.mul_apply]; simp
  simp only [he,det_updateRow_sum,smul_eq_mul,trace,diag_apply,mul_sum]
  apply sum_congr rfl
  intro i _; ring

namespace EdgeFrame
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (F : EdgeFrame ι X Z)

noncomputable def sliceDerivative (x : X) (z : Z) (S : X →L[ℝ] Z) : X →L[ℝ] X :=
  ∑ i, (-Real.cos (F.angle x z i)) •
    ((innerSL ℝ (F.rigid i)+(innerSL ℝ (F.stiff i)).comp S).smulRight (F.rigid i))

lemma sliceDerivative_trace (x : X) (z : Z) (S : X →L[ℝ] Z) :
    LinearMap.trace ℝ X (F.sliceDerivative x z S).toLinearMap=F.logJacRate x z S := by
  unfold sliceDerivative logJacRate traceXX traceXZ
  simp only [ContinuousLinearMap.toLinearMap_sum,ContinuousLinearMap.toLinearMap_smul,
    map_sum,map_smul,LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,real_inner_self_eq_norm_sq,smul_eq_mul,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h (l : X →L[ℝ] ℝ) (v : X) : LinearMap.trace ℝ X (l.smulRight v).toLinearMap=l v :=
    LinearMap.trace_smulRight l.toLinearMap v
  rw [h]
  simp only [add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  ring

/-- Directional derivative of the actual projected velocity along a tangent
graph. The time-varying slope contributes exactly the mixed trace. -/
lemma sliceDerivative_direction (x v : X) (z : Z) (S : X →L[ℝ] Z) :
    HasDerivAt (fun t : ℝ => -F.gx (x+t • v) (z+t • S v))
      (F.sliceDerivative x z S v) 0 := by
  simp only [sliceDerivative,sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,smul_smul]
  unfold gx
  simp only [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hx : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hz : HasDerivAt (fun t : ℝ => z+t • S v) (S v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (S v)).const_add z
  have hh := ((F.angle_hasDerivAt hx hz i).sin.smul_const (F.rigid i)).neg
  convert hh using 1 <;> simp [neg_mul, funext_iff]

/-- Projected determinant derivative in ANY fixed real basis for the rigid
space, along the variational equation on the current tangent graph. -/
lemma sliceJac_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n] (e : Module.Basis n ℝ X)
    {A : ℝ → Matrix n n ℝ} {t : ℝ} (x : X) (z : Z) (S : X →L[ℝ] Z)
    (hA : HasDerivAt A (LinearMap.toMatrix e e (F.sliceDerivative x z S).toLinearMap*A t) t) :
    HasDerivAt (fun u => (A u).det) ((A t).det*F.logJacRate x z S) t := by
  rw [← F.sliceDerivative_trace,LinearMap.trace_eq_matrix_trace ℝ e]
  exact det_hasDerivAt_of_left_mul hA

end EdgeFrame
/-- Time derivative of the actual determinant times the singular network
weight for a nonnegatively oriented projected variational map. -/
theorem square_network_weighted_determinant {I V X Z n : Type} [Fintype I] [Nonempty I]
    [Fintype V] [LinearOrder V] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [Fintype n] [DecidableEq n] (basis : Module.Basis n ℝ X)
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (C : V → X) (W : V → Z)
    (pieces : SquarePieces I X) (hf : IsFlat G p) (hsq : IsSquare p)
    (data : SquareWeightData G p C W pieces) :
    ∃ s > (0:ℝ), ∃ ρ > (0:ℝ), ∀ (θ : V → ℝ) (t : ℝ) (S : X →L[ℝ] Z) (A : ℝ → Matrix n n ℝ),
      let F := graphFrame G p C W
      let x := fun u => projectShift C p (flow G θ u)
      let z := fun u => projectShift W p (flow G θ u)
      let E := fun u => potential G (flow G θ u)-potential G p+s*F.reg (x u)
      ‖x t‖ ≤ ρ → ‖z t‖ ≤ ρ → ‖S‖ ≤ s → potential G p < potential G (flow G θ t) →
      0 ≤ (A t).det →
      HasDerivAt A (LinearMap.toMatrix basis basis (F.sliceDerivative (x t) (z t) S).toLinearMap*A t) t →
      0 ≤ deriv (fun u => (A u).det*(E u)^(-(3/4:ℝ))) t := by
  obtain ⟨s,hs,ρ,hρ,hm⟩ := square_network_weight G p C W pieces hf hsq data
  refine ⟨s,hs,ρ,hρ,?_⟩
  intro θ t S A
  dsimp only
  intro hx hz hS hp hj hA
  obtain ⟨D,hD,hgain⟩ := hm θ t S hx hz hS hp
  have hdet := (graphFrame G p C W).sliceJac_hasDerivAt basis _ _ S hA
  apply weighted_jacobian_deriv_nonneg hdet hD _ hj hgain
  dsimp only
  apply add_pos_of_pos_of_nonneg (sub_pos.mpr hp)
  apply mul_nonneg hs.le
  unfold EdgeFrame.reg
  positivity

#print axioms square_network_weighted_determinant
end Kuramoto.P3
