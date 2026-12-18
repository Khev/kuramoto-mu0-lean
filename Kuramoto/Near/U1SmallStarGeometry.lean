import Kuramoto.Near.U1RecipeKernel
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

lemma adjacent_reference_distance {V r t : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hj : j=i+1 ∨ i=j+1) : norm2 (fun k => reference (a+V) (b-V) i k-reference (a+V) (b-V) j k)=1 := by
  obtain ⟨hU,hZ⟩ := parameter_weights hh
  have hu : 0 ≤ a+V := by linarith only [hU.1]
  have hz : 0 ≤ b-V := by linarith only [hZ.1]
  have he := reference_adjacent hu hz (show a+V+(b-V)=1 by unfold a;ring)
  rcases hj with hj|hj
  · subst j;exact he i
  · subst i
    unfold norm2
    simp_rw [sub_sq_comm (reference (a+V) (b-V) (j+1) _) (reference (a+V) (b-V) j _)]
    exact he j

lemma reference_perturbation (p ri rj : Fin 2 → ℝ) :
    norm2 (fun k => p k-rj k)=norm2 (fun k => ri k-rj k)+
      2*dot2 (fun k => ri k-rj k) (fun k => p k-ri k)+norm2 (fun k => p k-ri k) := by
  simp only [norm2,dot2,Fin.sum_univ_two]
  ring

lemma small_adjacent_distance {V r t u : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hs : |u| ≤ 1/10) (hj : j=i+1 ∨ i=j+1) :
    |1-norm2 (referenceDelta V i u j)| ≤ 7*|u| := by
  have hδ := (outer_uniform hh i hu).2.2.2.1
  have href := adjacent_reference_distance hh i j hj
  have hdot := dot2_bound (v:=fun k => reference (a+V) (b-V) i k-reference (a+V) (b-V) j k)
    (w:=fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k)
    (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ 3*|u|)
    (by rw [href];norm_num) (by simpa only [referenceDelta,partnerDelta,mul_pow,sq_abs,show (3:ℝ)^2=9 by norm_num] using hδ)
  have he := reference_perturbation (outerRecipe V i u).v (reference (a+V) (b-V) i) (reference (a+V) (b-V) j)
  rw [href] at he
  have herr : |1-norm2 (referenceDelta V i u j)| ≤
      2*|dot2 (fun k => reference (a+V) (b-V) i k-reference (a+V) (b-V) j k)
        (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k)|+
        norm2 (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k) := by
    unfold referenceDelta
    rw [he]
    have hb := abs_add_le
      (2*dot2 (fun k => reference (a+V) (b-V) i k-reference (a+V) (b-V) j k)
        (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k))
      (norm2 (fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) i k))
    rw [abs_mul,abs_of_nonneg (norm2_nonnegative _)] at hb
    have he' : ∀ d e : ℝ, |1-(1+2*d+e)|=|2*d+e| := by intro d e;rw [show 1-(1+2*d+e)=-(2*d+e) by ring,abs_neg]
    rw [he']
    norm_num at hb
    exact hb
  have hsq := mul_le_mul_of_nonneg_right hs (abs_nonneg u)
  rw [←pow_two,sq_abs] at hsq
  nlinarith only [herr,hdot,hδ,hsq,abs_nonneg u]

lemma adjacent_cos_bound (i j : Fin 4) (hj : j=i+1 ∨ i=j+1) (u : ℝ) :
    |Real.cos (Star.delta (j-i)-u)| ≤ |u| := by
  rcases hj with hj|hj
  · subst j
    fin_cases i <;> simpa [Star.delta,Real.cos_sub,neg_div] using (Real.abs_sin_le_abs (x:=u))
  · subst i
    fin_cases j <;> simpa [Star.delta,Real.cos_sub,neg_div] using (Real.abs_sin_le_abs (x:=u))

lemma small_linear_bound {V r t u : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hs : |u| ≤ 1/10) (hj : j=i ∨ j=i+1 ∨ i=j+1) :
    |(1-norm2 (referenceDelta V i u j))*Real.sin (Star.delta (j-i)-u)+
        (outerRecipe V i u).τ*Real.cos (Star.delta (j-i)-u)| ≤ 20*|u| := by
  have hτ := (outer_small hh i hu hs).2
  have ht : |(outerRecipe V i u).τ*Real.cos (Star.delta (j-i)-u)| ≤ 4*|u| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hτ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity : (0:ℝ) ≤ 4*|u|)
  have hb := abs_add_le ((1-norm2 (referenceDelta V i u j))*Real.sin (Star.delta (j-i)-u))
    ((outerRecipe V i u).τ*Real.cos (Star.delta (j-i)-u))
  rcases hj with hj|hj
  · subst j
    have h0 := norm2_nonnegative (referenceDelta V i u i)
    have h9 : norm2 (referenceDelta V i u i) ≤ 9 := by
      unfold referenceDelta
      exact outer_reference_distance_bound hh i i hu
    have he : |1-norm2 (referenceDelta V i u i)| ≤ 10 := abs_le.mpr (by constructor <;> linarith only [h0,h9])
    have hsin : |Real.sin (Star.delta (i-i)-u)| ≤ |u| := by simpa [Star.delta] using (Real.abs_sin_le_abs (x:=u))
    have hm := mul_le_mul he hsin (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 10)
    rw [←abs_mul] at hm
    linarith only [hb,ht,hm,abs_nonneg u]
  · have he := small_adjacent_distance hh i j hu hs hj
    have hm := mul_le_mul he (Real.abs_sin_le_one (Star.delta (j-i)-u)) (abs_nonneg _) (by positivity : (0:ℝ) ≤ 7*|u|)
    rw [←abs_mul,mul_one] at hm
    linarith only [hb,ht,hm,abs_nonneg u]

lemma small_cross_bound {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) (hj : j=i ∨ j=i+1 ∨ i=j+1) :
    |dot2 (referenceDelta V i u j) (partnerDelta V r t j v)*Real.cos (Star.delta (j-i)-u)| ≤
      20*(|u| *|v|) := by
  rcases hj with hj|hj
  · subst j
    have hδ := (outer_uniform hh i hu).2.2.2.1
    have hp := (completed_uniform hh i hv).2.2
    have he := dot2_bound (v:=referenceDelta V i u i) (w:=partnerDelta V r t i v)
      (by positivity : (0:ℝ) ≤ 3*|u|) (by positivity : (0:ℝ) ≤ 3*|v|)
      (by unfold referenceDelta; norm_num only [mul_pow,sq_abs]; exact hδ)
      (by unfold partnerDelta; norm_num only [mul_pow,sq_abs]; exact hp)
    have hm := mul_le_mul he (Real.abs_cos_le_one (Star.delta (i-i)-u)) (abs_nonneg _) (by positivity : (0:ℝ) ≤ (3*|u|)*(3*|v|))
    rw [←abs_mul,mul_one] at hm
    nlinarith only [hm,mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  · have he := partner_cross_uniform hh i j hu hv
    have hm := mul_le_mul he (adjacent_cos_bound i j hj u) (abs_nonneg _) (by positivity : (0:ℝ) ≤ 9*|v|)
    rw [←abs_mul] at hm
    nlinarith only [hm,mul_nonneg (abs_nonneg u) (abs_nonneg v)]

lemma small_opposite_recipe {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) (hs : |u| ≤ 1/10) (hv' : |v| ≤ |u|) :
    recipeKernel V r t i u (i+2) v ≤ 0 := by
  have hvsmall := hv'.trans hs
  obtain ⟨hβu,hτu⟩ := completed_small hh i hu hs
  obtain ⟨hβv,hτv⟩ := completed_small hh (i+2) hv hvsmall
  have hδu := (completed_uniform hh i hu).2.2
  have hδv := (completed_uniform hh (i+2) hv).2.2
  obtain ⟨hU,hZ⟩ := parameter_weights hh
  have hdist := reference_opposite hU.1 hZ.1 i
  change 19/10 ≤ norm2 (fun k => reference (a+V) (b-V) i k-reference (a+V) (b-V) (i+2) k) at hdist
  have hlow := distance_lower_general (completedRecipe V r t i u).v (completedRecipe V r t (i+2) v).v
    (reference (a+V) (b-V) i) (reference (a+V) (b-V) (i+2))
  have hu2 : u^2 ≤ (1/10:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hv2 : v^2 ≤ u^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv' 2
  have hD : 9/20 ≤ norm2 (fun k => (completedRecipe V r t i u).v k-(completedRecipe V r t (i+2) v).v k) := by
    nlinarith only [hlow,hdist,hδu,hδv,hu2,hv2]
  have hτdiff : |(completedRecipe V r t i u).τ-(completedRecipe V r t (i+2) v).τ| ≤ 8*|u| :=
    (abs_sub _ _).trans (by linarith only [hτu,hτv,hv'])
  have hdiff : |v-u| ≤ 2*|u| := (abs_sub _ _).trans (by linarith only [hv'])
  have hsin : |Real.sin (Real.pi+(v-u))| ≤ 2*|u| := by
    simpa [Real.sin_add] using (Real.abs_sin_le_abs (x:=v-u)).trans hdiff
  have hτ := mul_le_mul hτdiff hsin (abs_nonneg _) (by positivity : (0:ℝ) ≤ 8*|u|)
  have hτ' : ((completedRecipe V r t i u).τ-(completedRecipe V r t (i+2) v).τ)*Real.sin (Real.pi+(v-u)) ≤ 16*u^2 := by
    have he : ((completedRecipe V r t i u).τ-(completedRecipe V r t (i+2) v).τ)*Real.sin (Real.pi+(v-u)) ≤
        (8*|u|)*(2*|u|) := by
      calc
        _ ≤ |((completedRecipe V r t i u).τ-(completedRecipe V r t (i+2) v).τ)*Real.sin (Real.pi+(v-u))| := le_abs_self _
        _ = |(completedRecipe V r t i u).τ-(completedRecipe V r t (i+2) v).τ| *|Real.sin (Real.pi+(v-u))| := abs_mul _ _
        _ ≤ _ := hτ
    nlinarith only [he,sq_abs u]
  have hdiff2 : (v-u)^2 ≤ (1/5:ℝ)^2 := by
    have he : |v-u| ≤ 1/5 := hdiff.trans (by linarith only [hs])
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hc : Real.cos (Real.pi+(v-u)) ≤ -98/100 := by
    simp only [Real.cos_add,Real.cos_pi,Real.sin_pi,mul_zero,sub_zero,neg_mul,one_mul]
    nlinarith only [(Kuramoto.P2.NearMain.cos_defect (v-u)).2,hdiff2]
  have hcost := mul_le_mul_of_nonneg_left hc
    (norm2_nonnegative (fun k => (completedRecipe V r t i u).v k-(completedRecipe V r t (i+2) v).v k))
  unfold recipeKernel
  dsimp only
  rw [(phase_opposite i u v).1,(phase_opposite i u v).2]
  nlinarith only [hβu,hβv,hτ',hcost,hD,hu2,hv2]
end
end Kuramoto.Near.Ultra.AngularData
