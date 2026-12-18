import Kuramoto.Near.U1StarTransport
namespace Kuramoto.Near.Ultra.Star
open Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

lemma ratio_bounds : 0 ≤ ratio ∧ ratio ≤ 5/3 := by norm_num [ratio,floor,cap]
lemma cos_floor {t : ℝ} (h : |t| ≤ Real.pi/4) : 7/10 ≤ Real.cos t := by
  have he := Mu0.chart_cos_lower h
  linarith only [he]

lemma q_factor {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25) :
    |a+a*ratio^2*(Real.sin t)^2*(Real.cos t)^2+(1-a)*(Real.cos t)^4-1| ≤ 3*t^2 := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : 0 ≤ 1-a := by linarith only [ha.2]
  have hs : 0 ≤ (Real.sin t)^2 := sq_nonneg _
  have hd : 0 ≤ (Real.cos t)^2 := sq_nonneg _
  have hs1 := Real.sin_sq_le_one t
  have hd1 := Real.cos_sq_le_one t
  have hr0 := ratio_bounds.1
  have hr1 : ratio^2 ≤ (5/3:ℝ)^2 := pow_le_pow_left₀ hr0 ratio_bounds.2 2
  have h1 : 0 ≤ a*ratio^2*(Real.cos t)^2 := by positivity
  have h2 : a*ratio^2*(Real.cos t)^2 ≤ 13/9 := by
    calc
      _ ≤ (13/25)*((5/3:ℝ)^2)*1 := by gcongr <;> linarith only [ha.1,ha.2]
      _ = _ := by norm_num
  have h3 : 0 ≤ (1-a)*(1+(Real.cos t)^2) := by positivity
  have h4 : (1-a)*(1+(Real.cos t)^2) ≤ 26/25 := by
    calc
      _ ≤ (13/25:ℝ)*(1+1) := by gcongr <;> linarith only [ha.1,ha.2]
      _ = _ := by norm_num
  have hb : |a*ratio^2*(Real.cos t)^2-(1-a)*(1+(Real.cos t)^2)| ≤ 3 :=
    abs_le.mpr (by constructor <;> linarith only [h1,h2,h3,h4])
  have he : a+a*ratio^2*(Real.sin t)^2*(Real.cos t)^2+(1-a)*(Real.cos t)^4-1 =
      (Real.sin t)^2*(a*ratio^2*(Real.cos t)^2-(1-a)*(1+(Real.cos t)^2)) := by
    linear_combination ((1-a)*((Real.cos t)^2+1))*(Real.sin_sq_add_cos_sq t)
  rw [he,abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left hb hs).trans (by linarith only [(Real.sin_sq_le_sq (x:=t))])

lemma q_beta_bound {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) :
    0 ≤ (Q a t).β ∧ (Q a t).β ≤ 2*t^2 := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  obtain ⟨_,hd,_⟩ := angle_bounds ht0 ht
  refine ⟨q_nn ha0 hd.le,?_⟩
  change 2*ratio*a*(Real.sin t)^2*Real.cos t ≤ _
  calc
    _ ≤ 2*(5/3)*(13/25)*t^2*1 := by
      gcongr
      · exact ratio_bounds.2
      · exact ha.2
      · exact (le_abs_self _).trans (by simpa [abs_of_nonneg ht0] using (Real.abs_sin_le_abs (x:=t)))
      · exact Real.cos_le_one t
    _ ≤ _ := by nlinarith only [sq_nonneg t]

lemma q_deviation {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) :
    dist (Q a t).v (ref a 0) ≤ 9*t^2 := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : a ≤ 1 := by linarith only [ha.2]
  change dist (qVector a (Real.sin t) (Real.cos t)) (ref a 0) ≤ _
  rw [(q_geometry ha0 ha1).1]
  have hid : ((Real.cos t)^2-1)^2=(Real.sin t)^4 := by
    have hc : (Real.cos t)^2-1=-(Real.sin t)^2 := by linarith only [Real.sin_sq_add_cos_sq t]
    rw [hc]
    ring
  have h4 : (Real.sin t)^4 ≤ (Real.sin t)^2 := by
    nlinarith only [Real.sin_sq_le_one t,sq_nonneg (Real.sin t)]
  unfold qOwnDist
  rw [hid]
  have hn : 0 ≤ 1-a := by linarith only [ha.2]
  have hr0 := ratio_bounds.1
  have hs := sq_nonneg (Real.sin t)
  have hd := sq_nonneg (Real.cos t)
  calc
    _ ≤ (13/25)*(Real.sin t)^2+(13/25)*(5/3)^2*(Real.sin t)^2*1 := by
      gcongr
      · linarith only [ha.1]
      · exact ha.2
      · exact ratio_bounds.2
      · exact Real.cos_sq_le_one t
    _ ≤ 9*t^2 := by nlinarith only [(Real.sin_sq_le_sq (x:=t)),sq_nonneg t]

lemma q_torque_bounds {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) (hq : Real.sin t/Real.cos t ≤ 1/2) :
    |(Q a t).τ| ≤ 9 ∧ |(Q a t).τ+t| ≤ 100*t^2 ∧
      (t ≤ 1/10 → |(Q a t).τ| ≤ 4*t) := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : 0 ≤ 1-a := by linarith only [ha.2]
  have ht1 : t ≤ 1 := by linarith only [ht,Real.pi_lt_four]
  have hangle : |t| ≤ Real.pi/4 := by rwa [abs_of_nonneg ht0]
  obtain ⟨hs,hd,_⟩ := angle_bounds ht0 ht
  have hc := cos_floor hangle
  have hs' : Real.sin t ≤ t := (le_abs_self _).trans (by simpa [abs_of_nonneg ht0] using (Real.abs_sin_le_abs (x:=t)))
  have hratio : 0 ≤ Real.sin t/Real.cos t := div_nonneg hs hd.le
  have hr : Real.sin t/Real.cos t ≤ (10/7)*t := by
    rw [div_le_iff₀ hd]
    nlinarith only [hc,hs',ht0]
  let F := a+a*ratio^2*(Real.sin t)^2*(Real.cos t)^2+(1-a)*(Real.cos t)^4
  have hF : |F-1| ≤ 3*t^2 := q_factor ha
  have hF0 : 0 ≤ F := by dsimp [F];positivity
  have hF1 : F ≤ 4 := by
    have h := (abs_le.mp hF).2
    nlinarith only [h,ht0,ht1]
  have hτ : |(Q a t).τ| = (Real.sin t/Real.cos t)*F := by
    change |-(Real.sin t)/Real.cos t*F| = _
    rw [neg_div,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hratio hF0)]
  have hτu := mul_le_mul hq hF1 hF0 (by norm_num : (0:ℝ) ≤ 1/2)
  have htan : |Real.sin t/Real.cos t-t| ≤ t^3 := by
    rw [show Real.sin t/Real.cos t-t=(Real.sin t-t*Real.cos t)/Real.cos t by field_simp,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have he : |Real.sin t-t*Real.cos t| ≤ |Real.sin t-t|+|t*(1-Real.cos t)| := by
      calc
        _ = |(Real.sin t-t)+t*(1-Real.cos t)| := by congr 1;ring
        _ ≤ _ := abs_add_le _ _
    have hsin := Real.abs_sub_sin_le t
    have hcos := (Kuramoto.Near.Ultra.Star.cosine_defect t)
    rw [abs_sub_comm] at hsin
    rw [abs_sub_comm] at hcos
    rw [abs_of_nonneg ht0] at hsin
    have hproduct : |t*(1-Real.cos t)| ≤ t*(t^2/2) := by
      rw [abs_mul,abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hcos ht0
    have he' : |Real.sin t-t*Real.cos t| ≤ 2/3*t^3 := by nlinarith only [he,hsin,hproduct]
    have hp := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ t^3 by positivity)
    nlinarith only [he',hp,show (0:ℝ) ≤ t^3 by positivity]
  have herror : |(Q a t).τ+t| ≤ (Real.sin t/Real.cos t)*|F-1|+t^3 := by
    calc
      _ = |-(Real.sin t/Real.cos t)*(F-1)-(Real.sin t/Real.cos t-t)| := by
        change |-(Real.sin t)/Real.cos t*F+t| = _
        congr 1;ring
      _ ≤ |-(Real.sin t/Real.cos t)*(F-1)|+|Real.sin t/Real.cos t-t| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_neg,abs_of_nonneg hratio];gcongr
  refine ⟨by rw [hτ];linarith only [hτu],?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left hF hratio
    have hm' := mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ 3*t^2 by positivity)
    nlinarith only [herror,hm,hm',ht0,ht1,sq_nonneg t]
  · intro hsmall
    rw [hτ]
    have hFF : F ≤ 103/100 := by
      have he := (abs_le.mp hF).2
      nlinarith only [he,hsmall,ht0]
    have hm := mul_le_mul hr hFF hF0 (by positivity : (0:ℝ) ≤ (10/7)*t)
    nlinarith only [hm,ht0]
lemma d_angle_lower {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4)
    (hr : 1/2 < Real.sin t/Real.cos t) : 2/5 < t := by
  by_contra! h
  obtain ⟨hs,hd,_⟩ := angle_bounds ht0 ht
  have hc : 23/25 ≤ Real.cos t := by
    have he := (Kuramoto.P2.NearMain.cos_defect t).2
    nlinarith only [he,h,ht0]
  have hs' : Real.sin t ≤ t := (le_abs_self _).trans (by simpa [abs_of_nonneg ht0] using (Real.abs_sin_le_abs (x:=t)))
  have hh := (lt_div_iff₀ hd).mp hr
  nlinarith only [hc,hs',h,hh]

lemma d_uniform {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) (hr : 1/2 < Real.sin t/Real.cos t) :
    0 ≤ (D a t).β ∧ (D a t).β ≤ 100*t^2 ∧ |(D a t).τ| ≤ 9 ∧
      |(D a t).τ+t| ≤ 100*t^2 ∧ dist (D a t).v (ref a 0) ≤ 9*t^2 := by
  obtain ⟨hs,hd,_⟩ := angle_bounds ht0 ht
  obtain ⟨hda,hdb,hdj,hdn,ha9,hb9,_⟩ := central_d_distances ha
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : a ≤ 1 := by linarith only [ha.2]
  have htt := d_angle_lower ht0 ht hr
  have ht1 : t ≤ 1 := by linarith only [ht,Real.pi_lt_four]
  have hsum0 : 0 < Real.sin t+Real.cos t := by positivity
  have hsum : 1 ≤ Real.sin t+Real.cos t := by
    nlinarith only [Real.sin_sq_add_cos_sq t,mul_nonneg hs hd.le,hsum0]
  have hβ : (D a t).β ≤ 9 := by
    change ((Real.cos t)^2*db a+(Real.sin t)^2*da a)/(Real.sin t+Real.cos t) ≤ _
    rw [div_le_iff₀ hsum0]
    have h0 := mul_le_mul_of_nonneg_left ha9 (sq_nonneg (Real.sin t))
    have h1 := mul_le_mul_of_nonneg_left hb9 (sq_nonneg (Real.cos t))
    nlinarith only [h0,h1,Real.sin_sq_add_cos_sq t,hsum]
  have hτ : |(D a t).τ| ≤ 9 := by
    change |(Real.cos t*db a-Real.sin t*da a)/(Real.sin t+Real.cos t)| ≤ _
    rw [abs_div,abs_of_pos hsum0,div_le_iff₀ hsum0]
    have he := abs_sub (Real.cos t*db a) (Real.sin t*da a)
    rw [abs_of_nonneg (mul_nonneg hd.le hdb),abs_of_nonneg (mul_nonneg hs hda)] at he
    have h0 := mul_le_mul_of_nonneg_left ha9 hs
    have h1 := mul_le_mul_of_nonneg_left hb9 hd.le
    linarith only [he,h0,h1]
  have hdist : dist (D a t).v (ref a 0) ≤ 1 := by
    change dist (dVector a yD zD) (ref a 0) ≤ _
    rw [(d_geometry ha0 ha1).1]
    dsimp only [dDj,yD,zD]
    nlinarith only [ha.1,ha.2]
  refine ⟨d_nonneg hda hdb hs hd,?_,hτ,?_,?_⟩
  · nlinarith only [hβ,htt]
  · have he := (abs_add_le (D a t).τ t).trans (add_le_add hτ (le_of_eq (abs_of_nonneg ht0)))
    nlinarith only [he,htt,ht1]
  · nlinarith only [hdist,htt]

/-- Uniform partner estimates hold on the full angle interval, for both closed recipe pieces. -/
theorem choose_uniform {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) :
    0 ≤ (choose a t).β ∧ (choose a t).β ≤ 100*t^2 ∧ |(choose a t).τ| ≤ 9 ∧
      |(choose a t).τ+t| ≤ 100*t^2 ∧ dist (choose a t).v (ref a 0) ≤ 9*t^2 := by
  unfold choose
  split
  · rename_i hq
    obtain ⟨h0,h1⟩ := q_beta_bound ha ht0 ht
    obtain ⟨h2,h3,_⟩ := q_torque_bounds ha ht0 ht hq
    exact ⟨h0,by nlinarith only [h1,sq_nonneg t],h2,h3,q_deviation ha ht0 ht⟩
  · exact d_uniform ha ht0 ht (lt_of_not_ge ‹_›)

theorem choose_small {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) (hsmall : t ≤ 1/10) :
    choose a t=Q a t ∧ (choose a t).β ≤ 2*t^2 ∧ |(choose a t).τ| ≤ 4*t := by
  have habs : |t| ≤ 1/10 := by rwa [abs_of_nonneg ht0]
  have hq : Real.sin t/Real.cos t ≤ 1/2 :=
    ((le_abs_self _).trans (small_ratio habs)).trans (by norm_num)
  have he : choose a t=Q a t := by unfold choose; exact if_pos hq
  rw [he]
  exact ⟨rfl,(q_beta_bound ha ht0 ht).2,(q_torque_bounds ha ht0 ht hq).2.2 hsmall⟩
lemma choose_norm {a t : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4) : ∑ k, ((choose a t).v k)^2 ≤ 1 := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : 0 ≤ 1-a := by linarith only [ha.2]
  have hs := Real.sin_sq_le_one t
  have hd := Real.cos_sq_le_one t
  have hs0 := sq_nonneg (Real.sin t)
  have hd0 := sq_nonneg (Real.cos t)
  unfold choose
  split
  · change ∑ k, (qVector a (Real.sin t) (Real.cos t) k)^2 ≤ _
    simp only [qVector,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring_nf
    simp only [Real.sq_sqrt ha0,Real.sq_sqrt ha1]
    have hprod : (Real.sin t)^2*(Real.cos t)^2 ≤ 1/4 := by
      have he : ((Real.sin t)^2+(Real.cos t)^2)^2=1 := by rw [Real.sin_sq_add_cos_sq];norm_num
      nlinarith only [he,sq_nonneg ((Real.sin t)^2-(Real.cos t)^2)]
    have hd4 : (Real.cos t)^4 ≤ 1 := by nlinarith only [hd,hd0]
    have hr := pow_le_pow_left₀ ratio_bounds.1 ratio_bounds.2 2
    have hfirst : (1-a)*(Real.cos t)^4 ≤ 13/25 := by
      calc
        _ ≤ (13/25:ℝ)*1 := by gcongr <;> linarith only [ha.1]
        _ = _ := by norm_num
    have hsecond : a*ratio^2*((Real.sin t)^2*(Real.cos t)^2) ≤ 13/36 := by
      calc
        _ ≤ (13/25:ℝ)*((5/3)^2)*(1/4) := by gcongr <;> linarith only [ha.2]
        _ = _ := by norm_num
    nlinarith only [hfirst,hsecond]
  · change ∑ k, (dVector a yD zD k)^2 ≤ _
    simp only [dVector,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,
      Real.sq_sqrt ha0,Real.sq_sqrt ha1]
    dsimp only [yD,zD]
    nlinarith only [ha.1,ha.2]
end
end Kuramoto.Near.Ultra.Star
