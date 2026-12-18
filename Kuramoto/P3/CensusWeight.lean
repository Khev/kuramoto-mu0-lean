import Kuramoto.P3.SquareCensus
import Kuramoto.P3.GraphWeight
/-! PROVED. The chart-level and actual SimpleGraph weight theorem with a
finite rigid edge census. All certificate tests concern the base graph and
linear coordinates. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3.SquarePieces
variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : SquarePieces I X)

lemma half_cos_sq (u : ℝ) : (2*Real.sin (u/2))^2=2-2*Real.cos u := by
  have hh := Real.cos_two_mul (u/2)
  rw [show 2*(u/2)=u by ring] at hh
  nlinarith [Real.sin_sq_add_cos_sq (u/2)]

lemma half_sin (u : ℝ) : 2*Real.sin (u/2)*Real.cos (u/2)=Real.sin u := by
  rw [← Real.sin_two_mul,show 2*(u/2)=u by ring]

lemma profile_Q (hbal : ∑ i, A.sign i*(A.count i : ℝ)=0) (x : X) :
    A.profile.Q x = -2*∑ i, A.sign i*(A.count i : ℝ)*Real.cos (inner ℝ (A.offset i) x) := by
  change (∑ i, A.sign i*(A.count i : ℝ)*(2*Real.sin (inner ℝ (A.offset i) x/2))^2) = _
  simp_rw [half_cos_sq]
  have h : (∑ i, A.sign i*(A.count i : ℝ)*(2-2*Real.cos (inner ℝ (A.offset i) x))) =
      2*(∑ i, A.sign i*(A.count i : ℝ))-2*∑ i, A.sign i*(A.count i : ℝ)*Real.cos (inner ℝ (A.offset i) x) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _; ring
  rw [h,hbal]; ring

lemma profile_H (x : X) :
    A.profile.H x=∑ i, A.sign i*(A.count i : ℝ)*Real.sin (inner ℝ (A.offset i) x) := by
  apply sum_congr rfl
  intro i _
  change A.sign i*(A.count i : ℝ)*(2*Real.sin (inner ℝ (A.offset i) x/2))*Real.cos (inner ℝ (A.offset i) x/2)=_
  rw [← half_sin (inner ℝ (A.offset i) x)]
  ring

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {F : EdgeFrame ι X Z}

lemma energy_profile (hc : A.Census F) (hf : F.squareRows)
    (hbal : ∑ i, A.sign i*(A.count i : ℝ)=0) (x : X) : F.energy x 0=A.profile.val x := by
  rw [(F.rigid_row_identities hf x).1,A.census_sum hc (fun u => Real.sin (inner ℝ u x)) (by simp)]
  simp only [A.pair_sin,nsmul_eq_mul]
  rw [RigidProfile.val,A.profile_Q hbal,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  change _ = Real.sin (inner ℝ A.axis x)*_
  ring

lemma force_profile (hc : A.Census F) (hf : F.squareRows)
    (hbal : ∑ i, A.sign i*(A.count i : ℝ)=0) (x : X) :
    let P := A.profile
    F.gx x 0 = (P.c x*P.Q x/2-P.b x*P.H x) • A.rowB+
      (-P.c x*P.Q x/2-P.b x*P.H x) • A.rowD+
      ∑ i, (2*P.b x*(A.sign i*(A.count i : ℝ)*Real.sin (inner ℝ (A.offset i) x))) • A.row i := by
  dsimp only
  rw [(F.rigid_row_identities hf x).2.1,A.census_sum hc (fun u => Real.cos (inner ℝ u x) • u) (by simp)]
  simp only [A.pair_force,← Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul,sum_add_distrib,← sum_smul]
  let P := A.profile
  let w := fun i => 2*P.b x*(A.sign i*(A.count i : ℝ)*Real.sin (inner ℝ (A.offset i) x))
  have hq : (∑ i, (A.count i : ℝ)*(-2*A.sign i*Real.cos (inner ℝ A.axis x)*Real.cos (inner ℝ (A.offset i) x))) =
      P.c x*P.Q x := by
    rw [show P.Q x=_ from A.profile_Q hbal x,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _; change _ = Real.cos (inner ℝ A.axis x)*_; ring
  have hw (i) : (A.count i : ℝ)*(2*A.sign i*Real.sin (inner ℝ A.axis x)*Real.sin (inner ℝ (A.offset i) x))=w i := by
    dsimp [w,P,RigidProfile.b,profile]; ring
  have hws : ∑ i, w i=2*P.b x*P.H x := by rw [show P.H x=_ from A.profile_H x,mul_sum]
  rw [hq]
  simp_rw [hw,offset,smul_sub,sum_sub_distrib,← sum_smul,hws]
  change _ = (P.c x*P.Q x/2-P.b x*P.H x) • A.rowB+
      (-P.c x*P.Q x/2-P.b x*P.H x) • A.rowD+∑ i, w i • A.row i
  unfold axis
  module

lemma trace_profile (hc : A.Census F) (hf : F.squareRows)
    (hbal : ∑ i, A.sign i*(A.count i : ℝ)=0)
    (hd : ∀ i, ‖A.row i-A.rowD‖^2=A.invSize i+A.invD)
    (hb : ∀ i, ‖A.rowB-A.row i‖^2=A.invSize i+A.invB) (x : X) :
    F.traceXX x 0=A.profile.tr x := by
  rw [(F.rigid_row_identities hf x).2.2,A.census_sum hc (fun u => -Real.sin (inner ℝ u x)*‖u‖^2) (by simp)]
  simp only [fun i => A.pair_trace i x (hd i) (hb i),nsmul_eq_mul]
  unfold RigidProfile.tr RigidProfile.val
  rw [A.profile_H,A.profile_Q hbal]
  change _ = 2*Real.sin (inner ℝ A.axis x)*
      (∑ i, A.sign i*((A.count i : ℝ)*A.invSize i)*Real.cos (inner ℝ (A.offset i) x))+
      Real.cos (inner ℝ A.axis x)*(∑ i, A.sign i*(A.count i : ℝ)*Real.sin (inner ℝ (A.offset i) x))*(A.invD-A.invB)-
      Real.sin (inner ℝ A.axis x)*(-2*(∑ i, A.sign i*(A.count i : ℝ)*Real.cos (inner ℝ (A.offset i) x)))*(A.invB+A.invD)/2
  simp only [mul_sum,sum_mul,sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _; ring

/-- Parseval on zero-total piece coefficients is an identity on a finite
linear chart. It does not involve any perturbed network state. -/
def massMetric : Prop := ∀ (u v : ℝ) (t : I → ℝ), u+v+∑ i, t i=0 →
    ‖u • A.rowB+v • A.rowD+∑ i, t i • A.row i‖^2 =
    A.invB*u^2+A.invD*v^2+∑ i, A.invSize i*(t i)^2

lemma sqGrad_profile (hc : A.Census F) (hf : F.squareRows)
    (hbal : ∑ i, A.sign i*(A.count i : ℝ)=0) (hmetric : A.massMetric) (x : X) :
    ‖F.gx x 0‖^2=A.profile.sqGrad x := by
  let P := A.profile
  let w := fun i => 2*P.b x*(A.sign i*(A.count i : ℝ)*Real.sin (inner ℝ (A.offset i) x))
  have hw : ∑ i, w i = 2*P.b x*P.H x := by rw [show P.H x=_ from A.profile_H x,mul_sum]
  rw [A.force_profile hc hf hbal x]
  change ‖(P.c x*P.Q x/2-P.b x*P.H x) • A.rowB+
      (-P.c x*P.Q x/2-P.b x*P.H x) • A.rowD+∑ i, w i • A.row i‖^2=_
  rw [hmetric _ _ _ (by rw [hw]; ring)]
  have hsum : (∑ i, A.invSize i*(w i)^2)=
      4*(P.b x)^2*∑ i, P.mass i*P.rate i*(P.y x i)^2*(P.h x i)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [w]
    rw [← half_sin (inner ℝ (A.offset i) x)]
    change _ = 4*(P.b x)^2*((A.count i : ℝ)*((A.count i : ℝ)*A.invSize i)*
      (2*Real.sin (inner ℝ (A.offset i) x/2))^2*(Real.cos (inner ℝ (A.offset i) x/2))^2)
    cases ht : A.positive i <;> simp [sign,ht] <;> ring
  rw [hsum]
  change _ = 4*(P.b x)^2*(∑ i, P.mass i*P.rate i*(P.y x i)^2*(P.h x i)^2)+
    (A.invB*(P.c x*P.Q x-2*P.b x*P.H x)^2+A.invD*(P.c x*P.Q x+2*P.b x*P.H x)^2)/4
  ring

end Kuramoto.P3.SquarePieces
