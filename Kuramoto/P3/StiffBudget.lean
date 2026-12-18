import Kuramoto.P3.NonlinearWeight

/-! PROVED. Explicit nonlinear error absorption for the complete weight, including
the stiff-dominated branch and the extension at zero rigid radius. -/
namespace Kuramoto.P3
set_option maxHeartbeats 1200000

theorem stiff_weight_budget_exists {K κ : ℝ} (hK : 1 ≤ K)
    (hκ : 0 ≤ κ) (hgap : κ < 3/4) :
    ∃ s > (0:ℝ), s ≤ 1 ∧ (24*K^2)*s ≤ 3/4-κ ∧ 12*K^2*s ≤ 3/8 ∧
      3*K*s ≤ 1 := by
  let s := (3/4-κ)/(100*K^2)
  have kpos : 0 < K := by linarith
  have hs : 0 < s := div_pos (sub_pos.mpr hgap) (by positivity)
  have he : s*(100*K^2) = 3/4-κ := div_mul_cancel₀ _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hK hs.le
  have h2 := mul_le_mul_of_nonneg_right hK (show 0 ≤ K*s by positivity)
  exact ⟨s, hs, by nlinarith, by nlinarith [mul_nonneg (sq_nonneg K) hs.le],
    by nlinarith [mul_nonneg (sq_nonneg K) hs.le], by nlinarith⟩

/-- All radii, forces and errors here are in the original orthonormal chart.
The backward fiber bound uses the force at the displaced point. -/
theorem stiff_weight_of_fiber_bounds {K κ s t d a q v P U T E L D : ℝ}
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : 24*K^2*s ≤ 3/4-κ) (hfast : 12*K^2*s ≤ 3/8)
    (hreg : 3*K*s ≤ 1)
    (ht : 0 ≤ t) (hts : 4*K^2*t ≤ s) (hr : t^2 ≤ s)
    (hd : 0 ≤ d) (hds : d ≤ s) (ha : 0 ≤ a) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (ha2 : a ≤ K*(t^2)^2) (hP : P*t^2 ≤ K*a^2)
    (hT : |T| ≤ K*t^2) (hPT : P*T ≤ κ*a^2)
    (hU : 0 ≤ U) (hfib : U ≤ P+K*q^2-d^2/K)
    (hvx : |v-a| ≤ K*(t^2+d)*d)
    (hL : |L+T| ≤ K*(d+s*(t^2+d)))
    (hE : E = U+s*(a^2/t^2)) (hD : D ≤ -(v^2+q^2)+s*(3*K*a*v))
    (hzero : t=0 → P=0) :
    0 ≤ E*L-(3/4:ℝ)*D := by
  have kpos : 0 < K := by linarith
  have k0 := kpos.le
  have hEr : E*t^2 = U*t^2+s*a^2 := by
    by_cases h : t=0
    · subst t
      simp at ha2
      have : a=0 := le_antisymm ha2 ha
      simp [this]
    · rw [hE, add_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h)]
  have hEpos : 0 ≤ E := hE ▸ add_nonneg hU (by positivity)
  have hf := (le_sub_iff_add_le.mp hfib)
  have hshift : U ≤ P+K*q^2 := le_trans hfib (sub_le_self _ (by positivity))
  have hsK : s ≤ K := hs1.trans hK
  have hsK2 : K*s ≤ K^2*s := by
    nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ K*s by positivity)]
  have hsKs : s ≤ K*s := by nlinarith [mul_le_mul_of_nonneg_right hK hs]
  by_cases hslow : 0 < t ∧ t^2*q^2 ≤ a^2
  · obtain ⟨htp, hqs⟩ := hslow
    have htdsq : (t*d)^2 ≤ 2*K^2*a^2 := by
      have hdK : d^2 ≤ (P+K*q^2)*K :=
        (div_le_iff₀ kpos).mp (by linarith)
      have h0 := mul_le_mul_of_nonneg_right hdK (sq_nonneg t)
      have h1 := mul_le_mul_of_nonneg_left hP k0
      have h2 := mul_le_mul_of_nonneg_left hqs (sq_nonneg K)
      nlinarith only [h0,h1,h2]
    have htd : t*d ≤ 2*K*a := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [htdsq, sq_nonneg (K*a)]
    have hdtr : d ≤ 2*K^2*t^3 := by
      apply le_of_mul_le_mul_left (a := t) _ htp
      nlinarith only [htd,mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 2*K)]
    have hdt : d ≤ s*t^2 := by
      nlinarith only [hdtr,mul_le_mul_of_nonneg_right hts (sq_nonneg t),
        mul_nonneg (sq_nonneg (K*t)) ht]
    have hdt' : d ≤ t^2 := by
      nlinarith only [hdt,mul_le_mul_of_nonneg_right hs1 (sq_nonneg t)]
    have hverr : |v-a| ≤ s*a := by
      calc |v-a| ≤ K*(t^2+d)*d := hvx
           _ ≤ K*(t^2+t^2)*d := by gcongr
           _ = (2*K*t)*(t*d) := by ring
           _ ≤ (2*K*t)*(2*K*a) := by gcongr
           _ = (4*K^2*t)*a := by ring
           _ ≤ s*a := by gcongr
    have hvlo := (abs_le.mp hverr).1
    have hvhi := (abs_le.mp hverr).2
    have hv2 : (1-2*s)*a^2 ≤ v^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hvlo ha, sq_nonneg (a-v)]
    have hsv := mul_le_mul_of_nonneg_right hs1 ha
    have hv2a : v ≤ 2*a := by nlinarith only [hvhi,hsv]
    have hdiss : D ≤ -(1-2*s-6*K*s)*a^2-q^2 := by
      have := mul_le_mul_of_nonneg_left hv2a (show 0 ≤ s*3*K*a by positivity)
      nlinarith only [this,hv2,hD]
    have heup : E*t^2 ≤ (3*K)*a^2 := by
      have hu := mul_le_mul_of_nonneg_right hshift (sq_nonneg t)
      have hqk := mul_le_mul_of_nonneg_left hqs k0
      have hsk := mul_le_mul_of_nonneg_right hsK (sq_nonneg a)
      nlinarith only [hEr,hu,hqk,hP,hsk]
    have hsl : -(3*K*s*t^2) ≤ L+T := by
      have hh := (abs_le.mp hL).1
      have hx := mul_le_mul_of_nonneg_left hdt k0
      have hy := mul_le_mul_of_nonneg_left hdt' (show 0 ≤ K*s by positivity)
      nlinarith only [hh,hx,hy]
    have hslice : -(9*K^2*s)*a^2 ≤ E*(L+T) := by
      have h0 := mul_le_mul_of_nonneg_left hsl hEpos
      have h1 := mul_le_mul_of_nonneg_left heup (show 0 ≤ 3*K*s by positivity)
      nlinarith only [h0,h1]
    have htr : E*T ≤ (κ+K*s)*a^2+K^2*t^2*q^2 := by
      by_cases htpos : 0 ≤ T
      · have hcorr : (E-P)*t^2 ≤ K*t^2*q^2+s*a^2 := by
          nlinarith only [hEr, mul_le_mul_of_nonneg_right hshift (sq_nonneg t)]
        by_cases hep : P ≤ E
        · have h0 := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 (sub_nonneg.mpr hep)
          have h1 := mul_le_mul_of_nonneg_left hcorr k0
          nlinarith only [h0,h1,hPT]
        · have h0 := mul_le_mul_of_nonneg_right (le_of_not_ge hep) htpos
          nlinarith only [h0,hPT,show 0 ≤ K*s*a^2 by positivity,
            show 0 ≤ K^2*t^2*q^2 by positivity]
      · exact (mul_nonpos_of_nonneg_of_nonpos hEpos (le_of_not_ge htpos)).trans (by positivity)
    have hbudget : κ+K*s+9*K^2*s+(3/4)*(2*s+6*K*s) ≤ 3/4 := by
      nlinarith only [hb,hsKs,hsK2,show 0 ≤ K^2*s by positivity]
    have hbudgetq : K^2*t^2 ≤ 3/4 := by
      nlinarith only [hfast,mul_le_mul_of_nonneg_left hr (sq_nonneg K), show 0 ≤ K^2*s by positivity]
    have hx := mul_le_mul_of_nonneg_right hbudget (sq_nonneg a)
    have hy := mul_le_mul_of_nonneg_right hbudgetq (sq_nonneg q)
    nlinarith only [hx,hy,hslice,htr,hdiss]
  · have hqf : a^2 ≤ t^2*q^2 := by
      by_cases hh : 0 < t
      · exact le_of_lt (lt_of_not_ge (fun h => hslow ⟨hh,h⟩))
      · have : t=0 := by linarith
        subst t
        simp at ha2
        simp [le_antisymm ha2 ha]
    have ha_le : a ≤ q := by
      apply le_of_sq_le_sq _ hq
      nlinarith only [hqf,mul_le_mul_of_nonneg_right (hr.trans hs1) (sq_nonneg q)]
    have hefast : E ≤ 3*K*q^2 := by
      by_cases ht0 : t=0
      · have hp0 := hzero ht0
        simpa [ht0,hp0,hE] using hshift.trans (show P+K*q^2 ≤ P+3*K*q^2 by
          nlinarith [show 0 ≤ K*q^2 by positivity])
      · apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_ne_zero ht0)
        have h0 := mul_le_mul_of_nonneg_right hshift (sq_nonneg t)
        have h1 := mul_le_mul_of_nonneg_left hqf k0
        have h2 := mul_le_mul_of_nonneg_left hqf hs
        have h3 := mul_le_mul_of_nonneg_right hsK (show 0 ≤ t^2*q^2 by positivity)
        nlinarith only [hEr,h0,h1,h2,h3,hP]
    have h1 := mul_le_mul_of_nonneg_right hreg (mul_nonneg ha hv)
    have h2 := mul_le_mul_of_nonneg_right ha_le hv
    have hdf : D ≤ -(v^2+q^2)/2 := by nlinarith only [h1,h2,hD,sq_nonneg (v-q)]
    have hlf : -(4*K*s) ≤ L := by
      have h0 := (abs_le.mp hL).1
      have h1 := (abs_le.mp hT).2
      have h2 := mul_le_mul_of_nonneg_left hr k0
      have h3 := mul_le_mul_of_nonneg_left hds k0
      have h4 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ K*(t^2+d) by positivity)
      nlinarith only [h0,h1,h2,h3,h4]
    have h0 := mul_le_mul_of_nonneg_left hlf hEpos
    have h3 := mul_le_mul_of_nonneg_left hefast (show 0 ≤ 4*K*s by positivity)
    have h4 := mul_le_mul_of_nonneg_right hfast (sq_nonneg q)
    nlinarith only [h0,h3,h4,hdf,sq_nonneg v]

#print axioms stiff_weight_of_fiber_bounds
end Kuramoto.P3
