import Kuramoto.P3.EdgeTaylor
import Kuramoto.P3.Linearization

/-! Initial-state differentiation for the actual graph flow. The operator
variational equation is constructed by Picard--Lindelöf on a uniform time
window and the quadratic edge remainder identifies its solution. -/
open Finset Set Asymptotics Filter
open scoped Topology NNReal
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma network_field_remainder (x y : V → ℝ) :
    ‖field G y-field G x-fieldLinearization G x (y-x)‖ ≤ 4*(Fintype.card V:ℝ)*‖y-x‖^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2; intro i
  simp only [Pi.sub_apply,field,fieldLinearization_apply,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h (j : V) : ‖(if G.Adj i j then Real.sin (y j-y i) else 0)-
      (if G.Adj i j then Real.sin (x j-x i) else 0)-
      (if G.Adj i j then Real.cos (x j-x i)*((y j-x j)-(y i-x i)) else 0)‖ ≤ 4*‖y-x‖^2 := by
    split_ifs with ha
    · let b := (y j-x j)-(y i-x i)
      have hh := edge_sin_mixed (x j-x i) 0 b
      have he : x j-x i+0+b=y j-y i := by dsimp [b]; ring
      rw [he,add_zero,abs_zero,zero_add] at hh
      have hn (k : V) : |y k-x k| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) k
      have hb : |b| ≤ 2*‖y-x‖ := (abs_sub _ _).trans (by linarith [hn j,hn i])
      exact hh.trans (by nlinarith only [mul_le_mul hb hb (abs_nonneg _) (by positivity)])
    · simp
  have hh := sum_le_sum (s := (univ : Finset V)) (fun j _ => h j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  convert hh using 1 <;> ring

private lemma linear_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℝ → E →L[ℝ] E) (hc : Continuous B) (K : ℝ≥0) (hb : ∀ t, ‖B t‖ ≤ K)
    {r : ℝ} (hr : 0 < r) (hkr : (2*(K:ℝ))*r ≤ 1) :
    ∃ A : ℝ → E →L[ℝ] E, A 0=ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt A ((B t).comp (A t)) t := by
  let X := E →L[ℝ] E
  let idL := ContinuousLinearMap.id ℝ E
  let v := fun t (L : X) => (B t).comp L
  have hp : IsPicardLindelof v (tmin := -r) (tmax := r)
      ⟨0,by constructor <;> linarith⟩ idL 1 0 (2*K) K := by
    constructor
    · intro t _
      apply LipschitzWith.lipschitzOnWith
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro x y
      have he : v t x-v t y=(B t).comp (x-y) := by ext; simp [v]
      rw [he]
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
    · intro x _; exact ((ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ E E E) x).continuous.comp hc).continuousOn
    · intro t _ x hx
      have h1 : ‖x-idL‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
      have h2 : ‖idL‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h3 : ‖x‖ ≤ 2 := by linarith [norm_le_norm_add_norm_sub' x idL]
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans (by simpa [mul_comm] using mul_le_mul (hb t) h3 (norm_nonneg _) K.coe_nonneg)
    · simpa using hkr
  obtain ⟨A,h0,hA⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨A,h0,fun t ht => (hA t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma small_interval_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℝ → E) {K B R : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hsmall : K*R ≤ 1/2) (he : e 0=0)
    (hd : ∀ t ∈ Icc (-R) R, ∃ v, HasDerivAt e v t ∧ ‖v‖ ≤ K*‖e t‖+B) :
    ∀ t ∈ Icc (-R) R, ‖e t‖ ≤ (2*R)*B := by
  have h0 : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith,hR.le⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩
    (show ContinuousOn (fun t => ‖e t‖) _ from fun t ht => (hd t ht).choose_spec.1.continuousAt.norm.continuousWithinAt)
  have hlin : ‖e u‖ ≤ (K*‖e u‖+B)*R := by
    have hm := (convex_Icc (-R) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun t ht => (hd t ht).choose_spec.1.differentiableAt)
      (C := K*‖e u‖+B) (fun t ht => by
        rw [← norm_deriv_eq_norm_fderiv,(hd t ht).choose_spec.1.deriv]
        exact (hd t ht).choose_spec.2.trans (by linarith [mul_le_mul_of_nonneg_left (hmax ht) hK]))
      hu h0
    simp only [he,zero_sub,norm_neg,Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by positivity))
  intro t ht; apply (hmax ht).trans
  nlinarith only [hlin,mul_le_mul_of_nonneg_right hsmall (norm_nonneg (e u))]

noncomputable def variationRadius (V : Type) [Fintype V] : ℝ := (8*(2*(Fintype.card V:ℝ)+1))⁻¹

/-- This window is uniform in the base phase. The derivative in the initial
phase is the actual Fréchet derivative, including negative times. -/
theorem local_flow_variation (x : V → ℝ) :
    ∃ A : ℝ → (V → ℝ) →L[ℝ] (V → ℝ), A 0=ContinuousLinearMap.id ℝ _ ∧
      ∀ t ∈ Ioo (-(variationRadius V)) (variationRadius V),
      HasFDerivAt (fun y => flow G y t) (A t) x ∧
      HasDerivAt A ((fieldLinearization G (flow G x t)).comp (A t)) t := by
  let K : ℝ≥0 := 2*(Fintype.card V : ℝ≥0)
  let R := variationRadius V
  have hr : 0 < R := by dsimp [R,variationRadius]; positivity
  have hk : (K:ℝ)=2*(Fintype.card V:ℝ) := by simp [K]
  have hsmall : (2*(K:ℝ))*(2*R) ≤ 1 := by
    dsimp [R,variationRadius]; rw [hk]; field_simp; nlinarith only [(Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  let B := fun t => fieldLinearization G (flow G x t)
  have hB (t) : ‖B t‖ ≤ K := (field_hasFDerivAt G _).le_of_lipschitz (field_lipschitz G)
  have hc : Continuous B := by
    have hcf := (field_contDiff G (k := 1)).continuous_fderiv (by norm_num)
    simpa only [B,field_fderiv,Function.comp_def] using hcf.comp (continuous_iff_continuousAt.mpr (fun t => (flow_hasDerivAt G x t).continuousAt))
  obtain ⟨A,h0,hA⟩ := linear_window B hc K hB (by linarith : 0<2*R) hsmall
  have hv (t) (ht : t ∈ Icc (-R) R) := hA t (show t ∈ Ioo (-(2*R)) (2*R) from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  refine ⟨A,h0,fun t ht => ⟨?_,hv t (Ioo_subset_Icc_self ht)⟩⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (E' := V → ℝ) one_lt_two)
  apply IsBigO.of_bound (2*R*(4*(Fintype.card V:ℝ)*Real.exp ((K:ℝ)*R)^2))
  filter_upwards with h
  let d := fun u => flow G (x+h) u-flow G x u
  let e := fun u => d u-A u h
  let M := Real.exp ((K:ℝ)*R)
  have hzero : e 0=0 := by simp [e,d,h0,flow_zero]
  have hb (u) (hu : u ∈ Icc (-R) R) : ‖d u‖ ≤ ‖h‖*M := by
    have hh := flow_dist_le G (x+h) x u
    simp only [dist_eq_norm,add_sub_cancel_left] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [hk]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by positivity)
  let ε := 4*(Fintype.card V:ℝ)*M^2*‖h‖^2
  have he (u) (hu : u ∈ Icc (-R) R) : ∃ v, HasDerivAt e v u ∧ ‖v‖ ≤ K*‖e u‖+ε := by
    have hd := (flow_hasDerivAt G (x+h) u).sub (flow_hasDerivAt G x u)
    have hl := (ContinuousLinearMap.apply ℝ (V → ℝ) h).hasFDerivAt.comp_hasDerivAt u (hv u hu)
    refine ⟨_,hd.sub hl,?_⟩
    let w := field G (flow G (x+h) u)-field G (flow G x u)-B u (d u)
    have h1 : ‖w‖ ≤ ε := by
      apply (network_field_remainder G _ _).trans
      have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg h) (Real.exp_pos _).le)).2 (hb u hu)
      have hhh := mul_le_mul_of_nonneg_left hh (show 0≤4*(Fintype.card V:ℝ) by positivity)
      change _ ≤ 4*(Fintype.card V:ℝ)*M^2*‖h‖^2
      nlinarith only [hhh]
    have eq : field G (flow G (x+h) u)-field G (flow G x u)-(B u) (A u h)=B u (e u)+w := by dsimp [e,w]; rw [map_sub]; abel
    change ‖field G (flow G (x+h) u)-field G (flow G x u)-B u (A u h)‖ ≤ _
    rw [eq]; exact (norm_add_le ..).trans (add_le_add (((B u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB u) (norm_nonneg _))) h1)
  have hh := small_interval_error e hr K.coe_nonneg (show 0 ≤ ε by dsimp [ε]; positivity)
    (by nlinarith only [hsmall] : (K:ℝ)*R≤1/2) hzero he t (Ioo_subset_Icc_self ht)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖h‖)]
  convert hh using 1 <;> dsimp [ε,M] <;> ring

#print axioms local_flow_variation
end Kuramoto.P3
