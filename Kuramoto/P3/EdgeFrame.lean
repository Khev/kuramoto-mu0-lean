import Kuramoto.P3.EdgeTaylor
/-! PROVED. Exact finite-edge potential, forces and Hessian traces in a
rigid/stiff chart. Incidence rows in an orthonormal chart have norm at most two. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3

structure EdgeFrame (ι X Z : Type*) where
  phase : ι → ℝ
  rigid : ι → X
  stiff : ι → Z

namespace EdgeFrame
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (F : EdgeFrame ι X Z)

noncomputable def angle (x : X) (z : Z) (i : ι) : ℝ :=
  F.phase i + inner ℝ (F.rigid i) x + inner ℝ (F.stiff i) z
noncomputable def energy (x : X) (z : Z) : ℝ :=
  ∑ i, (Real.cos (F.phase i)-Real.cos (F.angle x z i))
noncomputable def gx (x : X) (z : Z) : X :=
  ∑ i, Real.sin (F.angle x z i) • F.rigid i
noncomputable def gz (x : X) (z : Z) : Z :=
  ∑ i, Real.sin (F.angle x z i) • F.stiff i
noncomputable def stiffForm (z : Z) : ℝ :=
  ∑ i, Real.cos (F.phase i)*(inner ℝ (F.stiff i) z)^2
noncomputable def traceXX (x : X) (z : Z) : ℝ :=
  ∑ i, Real.cos (F.angle x z i)*‖F.rigid i‖^2
noncomputable def traceXZ (x : X) (z : Z) (S : X →L[ℝ] Z) : ℝ :=
  ∑ i, Real.cos (F.angle x z i)*inner ℝ (F.stiff i) (S (F.rigid i))
noncomputable def actXX (x : X) (v : X) : X :=
  ∑ i, (Real.cos (F.angle x 0 i)*inner ℝ (F.rigid i) v) • F.rigid i

def rowsBounded : Prop := ∀ i, ‖F.rigid i‖ ≤ 2 ∧ ‖F.stiff i‖ ≤ 2
def squareRows : Prop := ∀ i, Real.cos (F.phase i)=0 ∨ F.rigid i=0

private lemma sum_bound {f : ι → ℝ} {B : ℝ} (hf : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ (Fintype.card ι : ℝ)*B := by
  simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => hf i)

private lemma rigid_inc (hb : F.rowsBounded) (x : X) (i : ι) :
    |inner ℝ (F.rigid i) x| ≤ 2*‖x‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb i).1 (norm_nonneg _))
private lemma stiff_inc (hb : F.rowsBounded) (z : Z) (i : ι) :
    |inner ℝ (F.stiff i) z| ≤ 2*‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb i).2 (norm_nonneg _))

private lemma cos_at (hb : F.rowsBounded) (x : X) (z : Z) (i : ι) :
    |Real.cos (F.angle x z i)-Real.cos (F.phase i)| ≤ 2*(‖x‖+‖z‖) := by
  have hh := edge_cos_variation (F.phase i) (inner ℝ (F.rigid i) x)
      (inner ℝ (F.stiff i) z) 1 (by simp)
  simp only [one_mul] at hh
  exact hh.trans (by linarith [F.rigid_inc hb x i,F.stiff_inc hb z i])

/-- Backward Taylor on every physical edge, before the spectral gap is used. -/
theorem fiber_upper (hb : F.rowsBounded) (x : X) (z : Z) :
    F.energy x z ≤ F.energy x 0+‖F.gz x z‖*‖z‖-F.stiffForm z/2+
      4*(Fintype.card ι : ℝ)*(‖x‖+‖z‖)*‖z‖^2 := by
  have hpoint (i : ι) :
      (Real.cos (F.phase i)-Real.cos (F.angle x z i)) ≤
      (Real.cos (F.phase i)-Real.cos (F.angle x 0 i))+
      Real.sin (F.angle x z i)*inner ℝ (F.stiff i) z-
      Real.cos (F.phase i)*(inner ℝ (F.stiff i) z)^2/2+
      4*(‖x‖+‖z‖)*‖z‖^2 := by
    have h0 := edge_energy_backward (F.phase i) (inner ℝ (F.rigid i) x) (inner ℝ (F.stiff i) z)
    have h1 := F.rigid_inc hb x i
    have h2 := F.stiff_inc hb z i
    have h3 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h2
    rw [sq_abs] at h3
    have h4 := mul_le_mul (add_le_add h1 h2) h3 (sq_nonneg _) (by positivity)
    simp only [angle,inner_zero_right,add_zero]
    nlinarith only [h0,h4]
  have hsum := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hpoint i)
  have hip : inner ℝ (F.gz x z) z = ∑ i, Real.sin (F.angle x z i)*inner ℝ (F.stiff i) z := by
    simp [gz,sum_inner,real_inner_smul_left]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [← hip] at hsum
  dsimp [energy,stiffForm]
  simp only [sum_sub_distrib]
  nlinarith only [hsum,real_inner_le_norm (F.gz x z) z]

theorem mixed_force (hb : F.rowsBounded) (hf : F.squareRows) (x : X) (z : Z) :
    |‖F.gx x z‖-‖F.gx x 0‖| ≤ 8*(Fintype.card ι : ℝ)*(‖x‖+‖z‖)*‖z‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  unfold gx
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hh (i : ι) : ‖Real.sin (F.angle x z i) • F.rigid i-
      Real.sin (F.angle x 0 i) • F.rigid i‖ ≤ 8*(‖x‖+‖z‖)*‖z‖ := by
    rcases hf i with h | h
    · have h0 := edge_sin_mixed (F.phase i) (inner ℝ (F.rigid i) x) (inner ℝ (F.stiff i) z)
      rw [h,zero_mul,sub_zero] at h0
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      simp only [angle,inner_zero_right,add_zero]
      have h1 := mul_le_mul_of_nonneg_right h0 (norm_nonneg (F.rigid i))
      have h2 := mul_le_mul (add_le_add (F.rigid_inc hb x i) (F.stiff_inc hb z i))
          (F.stiff_inc hb z i) (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul h2 (hb i).1 (norm_nonneg _) (by positivity)
      nlinarith only [h1,h3]
    · simp [h] <;> positivity
  convert sum_bound hh using 1 <;> ring

theorem trace_shift (hb : F.rowsBounded) (x : X) (z : Z) :
    |F.traceXX x z-F.traceXX x 0| ≤ 8*(Fintype.card ι : ℝ)*‖z‖ := by
  unfold traceXX
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i : ι) : |Real.cos (F.angle x z i)*‖F.rigid i‖^2-
      Real.cos (F.angle x 0 i)*‖F.rigid i‖^2| ≤ 8*‖z‖ := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖F.rigid i‖)]
    have h0 := Real.abs_cos_sub_cos_le (F.angle x z i) (F.angle x 0 i)
    simp only [angle,inner_zero_right,add_zero,add_sub_cancel_left] at h0 ⊢
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (hb i).1
    nlinarith only [mul_le_mul (h0.trans (F.stiff_inc hb z i)) h1 (sq_nonneg _) (by positivity)]
  convert sum_bound hh using 1 <;> ring

theorem trace_slope (hb : F.rowsBounded) (hf : F.squareRows)
    (x : X) (z : Z) (S : X →L[ℝ] Z) :
    |F.traceXZ x z S| ≤ 8*(Fintype.card ι : ℝ)*(‖x‖+‖z‖)*‖S‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i : ι) : |Real.cos (F.angle x z i)*inner ℝ (F.stiff i) (S (F.rigid i))| ≤
      8*(‖x‖+‖z‖)*‖S‖ := by
    rcases hf i with h | h
    · have h0 := F.cos_at hb x z i
      rw [h,sub_zero] at h0
      have h1 := (abs_real_inner_le_norm (F.stiff i) (S (F.rigid i))).trans
        (mul_le_mul (hb i).2 (S.le_opNorm _) (norm_nonneg _) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left (hb i).1 (norm_nonneg S)
      have h3 : |inner ℝ (F.stiff i) (S (F.rigid i))| ≤ 4*‖S‖ := by nlinarith
      rw [abs_mul]
      nlinarith only [mul_le_mul h0 h3 (abs_nonneg _) (by positivity)]
    · simp [h] <;> positivity
  convert sum_bound hh using 1 <;> ring

theorem act_bound (hb : F.rowsBounded) (hf : F.squareRows) (x v : X) :
    ‖F.actXX x v‖ ≤ 8*(Fintype.card ι : ℝ)*‖x‖*‖v‖ := by
  apply (norm_sum_le _ _).trans
  have hh (i : ι) : ‖(Real.cos (F.angle x 0 i)*inner ℝ (F.rigid i) v) • F.rigid i‖ ≤
      8*‖x‖*‖v‖ := by
    rcases hf i with h | h
    · have h0 := F.cos_at hb x 0 i
      simp only [h,sub_zero,norm_zero,add_zero] at h0
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
      have h1 := mul_le_mul h0 (F.rigid_inc hb v i) (abs_nonneg _) (by positivity)
      nlinarith only [mul_le_mul h1 (hb i).1 (norm_nonneg _) (by positivity)]
    · simp [h] <;> positivity
  convert sum_bound hh using 1 <;> ring

theorem rigid_trace_bound (hb : F.rowsBounded) (hf : F.squareRows) (x : X) :
    |F.traceXX x 0| ≤ 8*(Fintype.card ι : ℝ)*‖x‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i : ι) : |Real.cos (F.angle x 0 i)*‖F.rigid i‖^2| ≤ 8*‖x‖ := by
    rcases hf i with h | h
    · have h0 := F.cos_at hb x 0 i
      simp only [h,sub_zero,norm_zero,add_zero] at h0
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖F.rigid i‖)]
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (hb i).1
      nlinarith only [mul_le_mul h0 h1 (sq_nonneg _) (by positivity)]
    · simp [h] <;> positivity
  convert sum_bound hh using 1 <;> ring

#print axioms fiber_upper
#print axioms mixed_force
#print axioms trace_slope
end EdgeFrame
end Kuramoto.P3
