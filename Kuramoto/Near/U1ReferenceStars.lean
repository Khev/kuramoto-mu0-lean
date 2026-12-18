import Kuramoto.Near.U1StarPhase
import Kuramoto.Near.StarJoin
namespace Kuramoto.Near.Ultra.Star
open Finset
noncomputable section
set_option maxHeartbeats 2000000

structure Recipe where
  β : ℝ
  τ : ℝ
  v : Fin 2 → ℝ

def Q (a t : ℝ) : Recipe :=
  ⟨qBeta a (Real.sin t) (Real.cos t),qTorque a (Real.sin t) (Real.cos t),
    qVector a (Real.sin t) (Real.cos t)⟩
def D (a t : ℝ) : Recipe :=
  ⟨dBeta (da a) (db a) (Real.sin t) (Real.cos t),
    dTorque (da a) (db a) (Real.sin t) (Real.cos t),dVector a yD zD⟩
def choose (a t : ℝ) : Recipe := if Real.sin t/Real.cos t ≤ 1/2 then Q a t else D a t

def referenceValue (a t : ℝ) (r : Recipe) (j : Fin 4) := refKernel a r.β r.τ r.v t j

lemma angle_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi/4) :
    0 ≤ Real.sin t ∧ 0 < Real.cos t ∧ Real.sin t/Real.cos t ≤ 1 := by
  have hp := Real.pi_pos
  have ha : |t| ≤ Real.pi/4 := by rwa [abs_of_nonneg h0]
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hd : 0 < Real.cos t := by linarith only [Mu0.chart_cos_lower ha]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=t) (y:=Real.pi/4)
    (by linarith) (by linarith) h1
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith : Real.pi/4 ≤ Real.pi) h1
  rw [Real.sin_pi_div_four] at hsin
  rw [Real.cos_pi_div_four] at hcos
  exact ⟨hs,hd,(div_le_one hd).mpr (hsin.trans hcos)⟩

lemma q_sum {a t C : ℝ} {X : Fin 4 → ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 0 < Real.cos t)
    (hX : X 0 ≤ cap)
    (hc : C ≤ cap*Real.cos t*(a*(ratio^2-(Real.sin t/Real.cos t)^2)-1))
    (ho : 2*ratio*a*(Real.sin t)^2 ≤ (1-a)*(1+(Real.cos t)^2)^2) :
    (∑ j, X j*max (referenceValue a t (Q a t) j) 0)-mu0*(Q a t).β ≤
      -C*(Real.sin t)^2 := by
  obtain ⟨_,hn,hf,hop,h⟩ := q_reference ha hb hd (Real.sin_sq_add_cos_sq t) hX hc ho
  have he := q_actual (t:=t) ha hb
  change _-mu0*qBeta a (Real.sin t) (Real.cos t) ≤ _
  unfold referenceValue
  change (∑ j, X j*max ((fun j => refKernel a (qBeta a (Real.sin t) (Real.cos t))
    (qTorque a (Real.sin t) (Real.cos t)) (qVector a (Real.sin t) (Real.cos t)) t j) j) 0)-_ ≤ _
  rw [he]
  simpa [Fin.sum_univ_four,hn,hf,max_eq_right hop] using h

lemma d_sum {a t : ℝ} {X : Fin 4 → ℝ}
    (ha : 12/25 ≤ a ∧ a ≤ 13/25) (hs : 0 ≤ Real.sin t) (hd : 0 < Real.cos t)
    (hr : 1/2 ≤ Real.sin t/Real.cos t ∧ Real.sin t/Real.cos t ≤ 1)
    (hX : X 0 ≤ cap) (hY : 0 ≤ X 1) (hY' : X 1 ≤ cap) :
    (∑ j, X j*max (referenceValue a t (D a t) j) 0)-mu0*(D a t).β ≤
      -(1/125)*(Real.sin t)^2 := by
  obtain ⟨_,hop,hf,h⟩ := central_d_reference ha hs hd (Real.sin_sq_add_cos_sq t) hr hX hY hY'
  have he := d_actual (t:=t) (y:=yD) (z:=zD)
    (show 0 ≤ a by linarith only [ha.1]) (show a ≤ 1 by linarith only [ha.2])
  change _-mu0*dBeta (da a) (db a) (Real.sin t) (Real.cos t) ≤ _
  unfold referenceValue
  change (∑ j, X j*max ((fun j => refKernel a
    (dBeta (dDa a yD zD) (dDb a yD zD) (Real.sin t) (Real.cos t))
    (dTorque (dDa a yD zD) (dDb a yD zD) (Real.sin t) (Real.cos t))
    (dVector a yD zD) t j) j) 0)-_ ≤ _
  rw [he]
  change (∑ j, X j*max (![dOwn (da a) (db a) (dj a) (Real.sin t) (Real.cos t),
    dNear (da a) (db a) (dn a) (Real.sin t) (Real.cos t),
    dOpp (da a) (db a) (Real.sin t) (Real.cos t),
    dFar (da a) (db a) (Real.sin t) (Real.cos t)] j) 0)-_ ≤ _
  simpa [Fin.sum_univ_four,hop,hf] using h

/-- The reference-star join is uniform in masses and angle, including both switch endpoints. -/
theorem reference_stars {a t : ℝ} {X : Fin 4 → ℝ}
    (ha : 12/25 ≤ a ∧ a ≤ 13/25) (ht0 : 0 ≤ t) (ht : t ≤ Real.pi/4)
    (hX : ∀ j, 0 ≤ X j ∧ X j ≤ cap) :
    0 ≤ (choose a t).β ∧
    (∑ j, X j*max (referenceValue a t (choose a t) j) 0)-mu0*(choose a t).β ≤
      -Ultra.credit t*t^2 := by
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have ha1 : a ≤ 1 := by linarith only [ha.2]
  obtain ⟨hs,hd,hr1⟩ := angle_bounds ht0 ht
  have hr0 : 0 ≤ Real.sin t/Real.cos t := div_nonneg hs hd.le
  have hangle : |t| ≤ Real.pi/4 := by rwa [abs_of_nonneg ht0]
  unfold choose
  split
  · rename_i hq
    refine ⟨q_nn ha0 hd.le,?_⟩
    by_cases hsmall : |t| ≤ 1/10
    · obtain ⟨hc,ho⟩ := central_q_small ha
      obtain ⟨hc',ho'⟩ := qworks_sound ha0 ha1 hd (Real.sin_sq_add_cos_sq t)
        (by norm_num : (0:ℝ) ≤ 101/1000) (small_ratio hsmall) (by norm_num) hc ho
      have h := q_sum ha0 ha1 hd (hX 0).2 hc' ho'
      have he := small_sine_credit hsmall
      simpa only [Ultra.credit,ite_eq_left hsmall] using h.trans (by simpa only [neg_mul] using neg_le_neg he)
    · obtain ⟨hc,ho⟩ := central_q_large ha
      obtain ⟨hc',ho'⟩ := qworks_sound ha0 ha1 hd (Real.sin_sq_add_cos_sq t)
        (by norm_num : (0:ℝ) ≤ 1/2) (by rwa [abs_of_nonneg hr0]) (by norm_num) hc ho
      have h := q_sum ha0 ha1 hd (hX 0).2 hc' ho'
      have he := full_sine_credit hangle
      simpa only [Ultra.credit,ite_eq_right hsmall] using h.trans (by simpa only [neg_mul] using neg_le_neg he)
  · rename_i hq
    have hr : 1/2 ≤ Real.sin t/Real.cos t := (lt_of_not_ge hq).le
    obtain ⟨hda,hdb,_⟩ := central_d_distances ha
    refine ⟨d_nonneg hda hdb hs hd,?_⟩
    have h := d_sum ha hs hd ⟨hr,hr1⟩ (hX 0).2 (hX 1).1 (hX 1).2
    have hsmall : ¬|t| ≤ 1/10 := by
      intro hh
      have e := (le_abs_self _).trans (small_ratio hh)
      linarith only [e,hr]
    have he := full_sine_credit hangle
    simpa only [Ultra.credit,ite_eq_right hsmall] using h.trans (by simpa only [neg_mul] using neg_le_neg he)
end
end Kuramoto.Near.Ultra.Star
