import Kuramoto.P3.EdgeFrame
import Kuramoto.P3.StiffBudget

/-! PROVED. Time differentiation of the exact network regularizer, including
a trajectory through zero rigid radius. -/
open Finset Filter Asymptotics
open scoped Topology RealInnerProductSpace
namespace Kuramoto.P3.EdgeFrame
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (F : EdgeFrame ι X Z)

lemma angle_hasDerivAt {x : ℝ → X} {z : ℝ → Z} {v w t}
    (hx : HasDerivAt x v t) (hz : HasDerivAt z w t) (i : ι) :
    HasDerivAt (fun u => F.angle (x u) (z u) i)
      (inner ℝ (F.rigid i) v+inner ℝ (F.stiff i) w) t := by
  exact (((innerSL ℝ (F.rigid i)).hasFDerivAt.comp_hasDerivAt t hx).const_add (F.phase i)).add
    ((innerSL ℝ (F.stiff i)).hasFDerivAt.comp_hasDerivAt t hz)

lemma energy_hasDerivAt {x : ℝ → X} {z : ℝ → Z} {v w t}
    (hx : HasDerivAt x v t) (hz : HasDerivAt z w t) :
    HasDerivAt (fun u => F.energy (x u) (z u))
      (inner ℝ (F.gx (x t) (z t)) v+inner ℝ (F.gz (x t) (z t)) w) t := by
  unfold gx gz energy
  simp only [sum_inner,real_inner_smul_left, ← sum_add_distrib, ← mul_add]
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((F.angle_hasDerivAt hx hz i).cos.const_sub (Real.cos (F.phase i)))

lemma rigid_grad_hasDerivAt {x : ℝ → X} {v t} (hx : HasDerivAt x v t) :
    HasDerivAt (fun u => F.gx (x u) 0) (F.actXX (x t) v) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have h := (F.angle_hasDerivAt hx (hasDerivAt_const t (0:Z)) i).sin.smul_const (F.rigid i)
  simpa using h

lemma rigid_force_quadratic (hb : F.rowsBounded) (hf : F.squareRows) (he : F.gx 0 0=0) (x : X) :
    ‖F.gx x 0‖ ≤ 8*(Fintype.card ι : ℝ)*‖x‖^2 := by
  have h (t : ℝ) : HasDerivAt (fun u : ℝ => F.gx (u • x) 0) (F.actXX (t • x) x) t := by
    apply F.rigid_grad_hasDerivAt
    simpa using (hasDerivAt_id t).smul_const x
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (h t).hasDerivWithinAt) (C := 8*(Fintype.card ι : ℝ)*‖x‖^2)
    (fun t ht => by
      have hx := F.act_bound hb hf (t • x) x
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hx
      have h1 := mul_le_mul_of_nonneg_right ht.2.le
        (show 0 ≤ 8*(Fintype.card ι : ℝ)*‖x‖^2 by positivity)
      nlinarith only [hx,h1])
  simpa [he] using hh

noncomputable def reg (x : X) : ℝ := ‖F.gx x 0‖^2/‖x‖

lemma reg_bound (hb : F.rowsBounded) (hf : F.squareRows) (he : F.gx 0 0=0) (x : X) :
    F.reg x ≤ (8*(Fintype.card ι : ℝ))^2*‖x‖^3 := by
  by_cases h : x=0
  · simp [reg,h]
  have hr := norm_pos_iff.mpr h
  apply (div_le_iff₀ hr).mpr
  have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (F.rigid_force_quadratic hb hf he x)
  nlinarith only [this]

lemma reg_derivative_zero (hb : F.rowsBounded) (hf : F.squareRows) (he : F.gx 0 0=0)
    {x : ℝ → X} {v t} (hx : HasDerivAt x v t) (h0 : x t=0) :
    HasDerivAt (fun u => F.reg (x u)) 0 t := by
  have hquad : HasDerivAt (fun u => ‖x u‖^2) 0 t := by simpa [h0] using hx.norm_sq
  have small : (fun u => ‖x u‖^2) =o[𝓝 t] (fun u => u-t) := by
    simpa [h0] using hquad.isLittleO
  have big : (fun u => F.reg (x u)) =O[𝓝 t] (fun u => ‖x u‖^2) := by
    apply IsBigO.of_bound ((8*(Fintype.card ι : ℝ))^2)
    have near : ∀ᶠ u in 𝓝 t, ‖x u‖ < 1 := hx.continuousAt.norm.eventually_lt
      (g := fun _ => (1:ℝ)) continuousAt_const (by simp [h0])
    filter_upwards [near] with u hu
    have hnon : 0 ≤ F.reg (x u) := by unfold reg; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hnon,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (F.reg_bound hb hf he _).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hu.le (sq_nonneg ‖x u‖)]
  apply HasDerivAt.of_isLittleO
  simpa [h0,reg] using big.trans_isLittleO small

/-- The derivative is computed on the trajectory, from its actual rigid velocity. -/
lemma reg_hasDerivAt_bound (hb : F.rowsBounded) (hf : F.squareRows) (he : F.gx 0 0=0)
    {x : ℝ → X} {v t} (hx : HasDerivAt x v t) :
    ∃ B', HasDerivAt (fun u => F.reg (x u)) B' t ∧
      |B'| ≤ 3*(8*(Fintype.card ι : ℝ))*‖F.gx (x t) 0‖*‖v‖ := by
  by_cases h : x t=0
  · exact ⟨0,F.reg_derivative_zero hb hf he hx h,by simp [h,he]⟩
  let r := ‖x t‖
  let a := ‖F.gx (x t) 0‖
  let K := 8*(Fintype.card ι : ℝ)
  have hr : 0 < r := norm_pos_iff.mpr h
  have ha : 0 ≤ a := norm_nonneg _
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hnr : HasDerivAt (fun u => ‖x u‖) (inner ℝ (x t) v / r) t := by
    have hh := hx.norm_sq.sqrt (by positivity : ‖x t‖^2 ≠ 0)
    simpa [Real.sqrt_sq (norm_nonneg _),r, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using hh
  have hB := ((F.rigid_grad_hasDerivAt hx).norm_sq).div hnr hr.ne'
  refine ⟨_,hB,?_⟩
  change |(2*inner ℝ (F.gx (x t) 0) (F.actXX (x t) v)*r-
    a^2*(inner ℝ (x t) v/r))/r^2| ≤ 3*K*a*‖v‖
  rw [abs_div,abs_of_nonneg (sq_nonneg r)]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg hr.le,abs_of_nonneg (sq_nonneg a)]
  norm_num
  have hip := abs_real_inner_le_norm (F.gx (x t) 0) (F.actXX (x t) v)
  have h0 := mul_le_mul_of_nonneg_left (F.act_bound hb hf (x t) v) ha
  have h1 : |inner ℝ (F.gx (x t) 0) (F.actXX (x t) v)| ≤ a*(K*r*‖v‖) := hip.trans h0
  have h2 : |inner ℝ (x t) v|/r ≤ ‖v‖ := (div_le_iff₀ hr).mpr
    (by simpa [r,mul_comm] using abs_real_inner_le_norm (x t) v)
  have hquad : a ≤ K*r^2 := F.rigid_force_quadratic hb hf he (x t)
  have h3 := mul_le_mul_of_nonneg_left hquad (mul_nonneg ha (norm_nonneg v))
  have h4 := mul_le_mul_of_nonneg_right h1 hr.le
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
  nlinarith only [h3,h4,h5]

end Kuramoto.P3.EdgeFrame
