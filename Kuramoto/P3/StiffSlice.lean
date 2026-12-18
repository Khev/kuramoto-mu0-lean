import Kuramoto.P3.SliceJacobian

/-! PROVED. Trapped pairs preserve a thin rigid graph cone under the actual
edge-sum dynamics. This also makes projection injective on each trapped slice. -/
open Finset Set
open scoped RealInnerProductSpace
namespace Kuramoto.P3.EdgeFrame
variable {ι X Z : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (F : EdgeFrame ι X Z)

noncomputable def baseZ (z : Z) : Z := ∑ i, (Real.cos (F.phase i)*inner ℝ (F.stiff i) z) • F.stiff i

lemma baseZ_form (z : Z) : inner ℝ z (F.baseZ z)=F.stiffForm z := by
  simp only [baseZ,stiffForm,inner_sum,real_inner_smul_right]
  apply sum_congr rfl; intro i _
  rw [real_inner_comm z]; ring

private lemma sum_remainder {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : ι → ℝ) {r delta : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ delta)
    (herr : ∀ i, |R i| ≤ 24*r*delta) (A : ι → Y) (ha : ∀ i, ‖A i‖≤2) :
      ‖∑ i, R i • A i‖ ≤ 48*(Fintype.card ι : ℝ)*r*delta := by
    apply (norm_sum_le _ _).trans
    have hh (i) : ‖R i • A i‖ ≤ 48*r*delta := by
      rw [norm_smul,Real.norm_eq_abs]
      nlinarith only [mul_le_mul (herr i) (ha i) (norm_nonneg _) (by positivity)]
    have hsum := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hh i)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
    nlinarith only [hsum]

lemma two_point_field (hb : F.rowsBounded) (hf : F.squareRows) {x y : X} {z w : Z} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    let B := 48*(Fintype.card ι : ℝ)*r*(‖x-y‖+‖z-w‖)
    ‖F.gx x z-F.gx y w‖ ≤ B ∧ ‖(F.gz x z-F.gz y w)-F.baseZ (z-w)‖ ≤ B := by
  let e := fun i => inner ℝ (F.rigid i) (x-y)+inner ℝ (F.stiff i) (z-w)
  let d := fun i => inner ℝ (F.rigid i) y+inner ℝ (F.stiff i) w
  let R := fun i => Real.sin (F.angle x z i)-Real.sin (F.angle y w i)-Real.cos (F.phase i)*e i
  have hr := (norm_nonneg x).trans hx
  have he (i) : |e i| ≤ 2*(‖x-y‖+‖z-w‖) := by
    apply (abs_add_le _ _).trans
    have h0 := (abs_real_inner_le_norm (F.rigid i) (x-y)).trans
      (mul_le_mul_of_nonneg_right (hb i).1 (norm_nonneg _))
    have h1 := (abs_real_inner_le_norm (F.stiff i) (z-w)).trans
      (mul_le_mul_of_nonneg_right (hb i).2 (norm_nonneg _))
    linarith
  have herr (i) : |R i| ≤ 24*r*(‖x-y‖+‖z-w‖) := by
    have h0 := edge_sin_mixed (F.phase i) (d i) (e i)
    have hp : F.phase i+d i=F.angle y w i := by dsimp [d,angle]; ring
    have hq : F.phase i+d i+e i=F.angle x z i := by dsimp [d,e,angle]; simp [inner_sub_right]; ring
    rw [hq,hp] at h0
    have hd : |d i| ≤ 4*r := by
      apply (abs_add_le _ _).trans
      have h1 := (abs_real_inner_le_norm (F.rigid i) y).trans
        (mul_le_mul (hb i).1 hy (norm_nonneg _) (by norm_num))
      have h2 := (abs_real_inner_le_norm (F.stiff i) w).trans
        (mul_le_mul (hb i).2 hw (norm_nonneg _) (by norm_num))
      linarith
    have hmax : |d i|+|e i| ≤ 12*r := by linarith [he i,norm_sub_le x y,norm_sub_le z w]
    have h1 := mul_le_mul hmax (he i) (abs_nonneg _) (by positivity)
    exact h0.trans (by nlinarith only [h1])
  dsimp only
  constructor
  · convert sum_remainder R hr (add_nonneg (norm_nonneg _) (norm_nonneg _)) herr F.rigid (fun i => (hb i).1) using 2
    unfold gx
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases hf i with h|h <;> simp [R,h,sub_smul]
  · convert sum_remainder R hr (add_nonneg (norm_nonneg _) (norm_nonneg _)) herr F.stiff (fun i => (hb i).2) using 2
    unfold gz baseZ
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases hf i with h|h <;> simp [R,h,e,sub_smul]

/-- Horizontal starts have thin, injectively projected trapped images at
every finite positive time. This uses only the equation in time. -/
theorem trapped_slice_cone (hb : F.rowsBounded) (hf : F.squareRows)
    {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hs1 : s ≤ 1)
    (hform : ∀ z, lam*‖z‖^2 ≤ F.stiffForm z) :
    ∃ r > (0:ℝ), ∀ (x y : ℝ → X) (z w : ℝ → Z) (T : ℝ), 0 ≤ T →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ r ∧ ‖y t‖ ≤ r ∧ ‖z t‖ ≤ r ∧ ‖w t‖ ≤ r) →
      (∀ t ∈ Icc 0 T, HasDerivAt x (-F.gx (x t) (z t)) t ∧ HasDerivAt y (-F.gx (y t) (w t)) t ∧
        HasDerivAt z (-F.gz (x t) (z t)) t ∧ HasDerivAt w (-F.gz (y t) (w t)) t) →
      ‖z 0-w 0‖ ≤ s*‖x 0-y 0‖ → ‖z T-w T‖ ≤ s*‖x T-y T‖ := by
  let N : ℝ := 48*(Fintype.card ι : ℝ)
  have hn : 0 ≤ N := by dsimp [N]; positivity
  let r := lam*s^2/(4*(N+1))
  have hr : 0 < r := div_pos (by positivity) (by positivity)
  have hsmall : 4*N*r ≤ lam*s^2 := by
    have h0 : r*(4*(N+1))=lam*s^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h0,hr]
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs1 hs.le]
  refine ⟨r,hr,?_⟩
  intro x y z w T ht hball hode hinit
  let f := fun t => ‖z t-w t‖^2-s^2*‖x t-y t‖^2
  let J := fun t => Real.exp (lam*t)*f t
  have ode (t) (h : t ∈ Icc 0 T) : ∃ D, HasDerivAt J D t ∧ D ≤ 0 := by
    obtain ⟨hx,hy,hz,hw⟩ := hode t h
    let a := x t-y t
    let b := z t-w t
    let u := F.gx (x t) (z t)-F.gx (y t) (w t)
    let v := F.gz (x t) (z t)-F.gz (y t) (w t)
    have hdx : HasDerivAt (fun t => x t-y t) (-u) t := by convert hx.sub hy using 1; dsimp [u]; abel
    have hdz : HasDerivAt (fun t => z t-w t) (-v) t := by convert hz.sub hw using 1; dsimp [v]; abel
    obtain ⟨bx,by',bz,bw⟩ := hball t h
    obtain ⟨hU,hV⟩ := F.two_point_field hb hf bx by' bz bw
    change ‖u‖ ≤ N*r*(‖a‖+‖b‖) at hU
    change ‖v-F.baseZ b‖ ≤ N*r*(‖a‖+‖b‖) at hV
    have h1 := mul_le_mul_of_nonneg_left hU (norm_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hV (norm_nonneg b)
    have hU' := (real_inner_le_norm a u).trans h1
    have hV' := (abs_le.mp (abs_real_inner_le_norm b (v-F.baseZ b))).1
    rw [inner_sub_right,F.baseZ_form] at hV'
    have hV'' : lam*‖b‖^2-N*r*‖b‖*(‖a‖+‖b‖) ≤ inner ℝ b v := by nlinarith only [hV',h2,hform b]
    have hU'' := mul_le_mul_of_nonneg_left hU' (sq_nonneg s)
    have h3 := mul_le_mul_of_nonneg_right hs2 (show 0 ≤ N*r*‖a‖*(‖a‖+‖b‖) by positivity)
    have h4 := mul_nonneg (show 0 ≤ N*r by positivity) (sq_nonneg (‖a‖-‖b‖))
    have h5 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖a‖)
    have h6 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖b‖)
    have h7 := mul_le_mul_of_nonneg_right hs2 (show 0 ≤ lam*‖b‖^2 by positivity)
    have hfin : lam*(‖b‖^2-s^2*‖a‖^2)+(-2*inner ℝ b v+2*s^2*inner ℝ a u) ≤ 0 := by
      nlinarith only [hV'',hU'',h3,h4,h5,h6,h7]
    have hder := hdz.norm_sq.sub (hdx.norm_sq.const_mul (s^2))
    have hJ := (((hasDerivAt_id t).const_mul lam).exp.mul hder)
    refine ⟨_,hJ,?_⟩
    simp only [id_eq,mul_one,inner_neg_right,mul_neg]
    simp only [Pi.sub_apply]
    have h8 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (lam*t)).le hfin
    dsimp [a,b] at h8
    nlinarith only [h8]
  have hm : AntitoneOn J (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t h => ((ode t h).choose_spec.1).continuousAt.continuousWithinAt)
      (fun t h => ((ode t (interior_subset h)).choose_spec.1).differentiableAt.differentiableWithinAt)
    intro t h
    exact ((ode t (interior_subset h)).choose_spec.1).deriv ▸ (ode t (interior_subset h)).choose_spec.2
  have h0 := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hi := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hinit
  have hj : J 0 ≤ 0 := by dsimp [J,f]; simp; nlinarith only [hi]
  have hT : f T ≤ 0 := nonpos_of_mul_nonpos_right (h0.trans hj) (Real.exp_pos _)
  apply le_of_sq_le_sq _ (by positivity)
  dsimp [f] at hT; nlinarith only [hT]
#print axioms trapped_slice_cone
end Kuramoto.P3.EdgeFrame
