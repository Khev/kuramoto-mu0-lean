import Kuramoto.P3.ExactWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quantitative nonlinear weighted-growth estimates

PROVED: absorption of trace, energy, dissipation, and slice-divergence errors;
the complementary fast-dissipation estimate; and the stiff-displacement lower
bound in F305's large-force branch. These are quantitative implications, not a
claim that the network satisfies their analytic hypotheses. In particular the
stiff equilibrium, its estimates, and the evolving slice must still be built.
-/
open Matrix
namespace Kuramoto.P3

/-- The multiplied logarithmic derivative of `j * E^(-α)`. No division by the
rigid energy `P` is used, so this estimate also covers its zero set. -/
lemma corrected_weight_spare {P T A E L D C δ κ α : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hα : 0 ≤ α) (hlead : P*T ≤ κ*A)
    (htrace : |(E-P)*T| ≤ C*δ*A)
    (hslice : |E*(L+T)| ≤ δ*(C+δ)*A)
    (hdiss : D ≤ -(1-δ)*A) :
    (α-κ-δ*(α+2*C+δ))*A ≤ E*L-α*D := by
  have ht := (abs_le.mp htrace).2
  have hs := (abs_le.mp hslice).1
  have hd := mul_le_mul_of_nonneg_left hdiss hα
  nlinarith

/-- A concrete error budget retaining half the leading spare. -/
lemma corrected_weight_spare_positive {P T A E L D C δ κ α : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hα : 0 ≤ α) (hlead : P*T ≤ κ*A)
    (htrace : |(E-P)*T| ≤ C*δ*A)
    (hslice : |E*(L+T)| ≤ δ*(C+δ)*A)
    (hdiss : D ≤ -(1-δ)*A)
    (hbudget : δ*(α+2*C+δ) ≤ (α-κ)/2) :
    ((α-κ)/2)*A ≤ E*L-α*D := by
  have h := corrected_weight_spare hA hC hδ hα hlead htrace hslice hdiss
  have hb := mul_le_mul_of_nonneg_right hbudget hA
  nlinarith

/-- The error budget is satisfiable for every finite correction constant.
This quantifies the 'shrink the neighborhood' step; it does not assert that
shrinking actually supplies the network estimates. -/
lemma exists_positive_weight_budget {C κ α : ℝ}
    (hC : 0 ≤ C) (hα : 0 ≤ α) (hgap : κ < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*(α+2*C+δ) ≤ (α-κ)/2 := by
  have hden : 0 < 2*(α+2*C+1) := by linarith
  let δ := min 1 ((α-κ)/(2*(α+2*C+1)))
  have hdpos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) hden)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hdb : δ*(2*(α+2*C+1)) ≤ α-κ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨δ, hdpos, hd1, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hd1 hdpos.le
  nlinarith

/-- A negative stiff-equilibrium energy shift need not be small in absolute
value. Positivity of the corrected energy controls the negative-trace branch;
only an upper energy error is needed in the positive-trace branch. -/
theorem one_sided_corrected_weight_growth {P T A E L D C δ r κ α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (hlead : P*T ≤ κ*A) (hP : P*r ≤ C*A) (hT : |T| ≤ C*r)
    (hupper : (E-P)*r ≤ δ*A) (hL : |L+T| ≤ δ*r)
    (hD : D ≤ -(1-δ)*A) :
    (α-κ-δ*(α+2*C+δ))*A ≤ E*L-α*D := by
  have hEn : E*r ≤ (C+δ)*A := by nlinarith
  have ht : E*T ≤ κ*A+C*δ*A := by
    by_cases hTpos : 0 ≤ T
    · have hcorr : (E-P)*T ≤ C*δ*A := by
        by_cases hEP : 0 ≤ E-P
        · have hh := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 hEP
          have hb := mul_le_mul_of_nonneg_left hupper hC
          nlinarith
        · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hEP) hTpos
          have hn : 0 ≤ C*δ*A := by positivity
          nlinarith
      nlinarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos hE (le_of_not_ge hTpos)
      have hn : 0 ≤ κ*A+C*δ*A := by positivity
      linarith
  have hs : -δ*(C+δ)*A ≤ E*(L+T) := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hL).1 hE
    have h2 := mul_le_mul_of_nonneg_left hEn hδ
    nlinarith
  have hd := mul_le_mul_of_nonneg_left hD hα
  nlinarith

/-- In the slow branch, the favorable negative stiff-equilibrium energy
shift can be discarded before error absorption. No bound on `G²/A` is needed
for this energy estimate, including at critical rigid directions. -/
lemma stiff_energy_upper_error {U W P E A r z2 G2 C c η τ : ℝ}
    (hr : 0 < r) (hG : 0 ≤ G2) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hW : W ≤ P-c*G2) (hU : U ≤ W+C*z2)
    (hz : r*z2 ≤ η^2*A) (hE : E = U+τ*A/r) :
    (E-P)*r ≤ (C*η^2+τ)*A := by
  have hshift := mul_nonneg hc hG
  have hCr := mul_le_mul_of_nonneg_left hz hC
  have hUr := mul_le_mul_of_nonneg_right (show U-P ≤ C*z2 by linarith) hr.le
  have hdiv : τ*A/r*r = τ*A := div_mul_cancel₀ _ hr.ne'
  rw [hE]
  nlinarith

/-- Convert the usual radius-normalized bounds into the two product errors
used above. Unlike division by `P`, division by the positive radius is harmless. -/
lemma weight_product_errors {P T A E L C δ r : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hP : |P| *r ≤ C*A) (hT : |T| ≤ C*r)
    (hE : |E-P| *r ≤ δ*A) (hL : |L+T| ≤ δ*r) :
    |(E-P)*T| ≤ C*δ*A ∧ |E*(L+T)| ≤ δ*(C+δ)*A := by
  have hEn : |E| *r ≤ (C+δ)*A := by
    have ht : |E| ≤ |P|+|E-P| := by
      calc |E| = |P+(E-P)| := by congr 1; ring
           _ ≤ |P|+|E-P| := abs_add_le _ _
    have hm := mul_le_mul_of_nonneg_right ht hr.le
    nlinarith
  constructor
  · rw [abs_mul]
    calc |E-P| *|T| ≤ |E-P| *(C*r) :=
           mul_le_mul_of_nonneg_left hT (abs_nonneg _)
         _ = C*(|E-P| *r) := by ring
         _ ≤ C*(δ*A) := mul_le_mul_of_nonneg_left hE hC
         _ = C*δ*A := by ring
  · rw [abs_mul]
    calc |E| *|L+T| ≤ |E| *(δ*r) :=
           mul_le_mul_of_nonneg_left hL (abs_nonneg _)
         _ = δ*(|E| *r) := by ring
         _ ≤ δ*((C+δ)*A) := mul_le_mul_of_nonneg_left hEn hδ
         _ = δ*(C+δ)*A := by ring

/-- Nonlinear slow-branch theorem specialized to the exact unsplit sine
energy. The correction bounds concern the actual corrected energy and slice
divergence, rather than a replacement cubic. -/
theorem sine_corrected_weight_growth
    (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef) (x : Fin 3 → ℝ)
    {E L D C δ r : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hP : |sineProduct x| *r ≤ C*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hT : |(S*sineHessian x).trace| ≤ C*r)
    (hE : |E-sineProduct x| *r ≤ δ*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hL : |L+(S*sineHessian x).trace| ≤ δ*r)
    (hD : D ≤ -(1-δ)*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hbudget : δ*((3/4 : ℝ)+2*C+δ) ≤ 1/24) :
    (sineGradient x ⬝ᵥ (S *ᵥ sineGradient x))/24 ≤ E*L-(3/4 : ℝ)*D := by
  have hA : 0 ≤ sineGradient x ⬝ᵥ (S *ᵥ sineGradient x) := by
    simpa using hS.dotProduct_mulVec_nonneg (sineGradient x)
  obtain ⟨he, hl⟩ := weight_product_errors hr hA hC hδ hP hT hE hL
  have ht : sineProduct x*(S*sineHessian x).trace ≤
      (2/3 : ℝ)*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)) := by
    have := sine_trace_inequality S hS x
    linarith
  have hh := corrected_weight_spare_positive hA hC hδ (by norm_num : (0:ℝ) ≤ 3/4)
    ht he hl hD (by norm_num at *; linarith : δ*((3/4 : ℝ)+2*C+δ) ≤ ((3/4:ℝ)-2/3)/2)
  linarith

/-- The exact sine theorem with the one-sided stiff-energy correction. -/
theorem sine_one_sided_corrected_weight_growth
    (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosSemidef) (x : Fin 3 → ℝ)
    {E L D C δ r : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hP : sineProduct x*r ≤ C*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hT : |(S*sineHessian x).trace| ≤ C*r)
    (hupper : (E-sineProduct x)*r ≤ δ*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hL : |L+(S*sineHessian x).trace| ≤ δ*r)
    (hD : D ≤ -(1-δ)*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)))
    (hbudget : δ*((3/4 : ℝ)+2*C+δ) ≤ 1/24) :
    (sineGradient x ⬝ᵥ (S *ᵥ sineGradient x))/24 ≤ E*L-(3/4 : ℝ)*D := by
  have hA : 0 ≤ sineGradient x ⬝ᵥ (S *ᵥ sineGradient x) := by
    simpa using hS.dotProduct_mulVec_nonneg (sineGradient x)
  have ht : sineProduct x*(S*sineHessian x).trace ≤
      (2/3 : ℝ)*(sineGradient x ⬝ᵥ (S *ᵥ sineGradient x)) := by
    have := sine_trace_inequality S hS x
    linarith
  have hh := one_sided_corrected_weight_growth hr hA hE hC hδ
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 3/4)
    ht hP hT hupper hL hD
  have hb := mul_le_mul_of_nonneg_right hbudget hA
  nlinarith

/-- Fast stiff relaxation beats every sufficiently small slice divergence. -/
lemma fast_weight_growth {E L D c ε α : ℝ}
    (hE : 0 ≤ E) (hα : 0 ≤ α) (hL : -ε ≤ L) (hD : D ≤ -c*E) :
    (α*c-ε)*E ≤ E*L-α*D := by
  have h1 := mul_le_mul_of_nonneg_left hL hE
  have h2 := mul_le_mul_of_nonneg_left hD hα
  nlinarith

/-- Convert quadratic stiff-coordinate energy errors into the normalized
energy error used in the nonlinear trace estimate. `z` and `G` are norms.
No comparison of a stiff force with the cubic gradient is silently assumed. -/
lemma stiff_energy_error {U P E A r z G C η τ : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hz : 0 ≤ z) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hU : |U-P| ≤ C*(z^2+G*z)) (hzsmall : r*z^2 ≤ η^2*A)
    (hGsmall : r*G^2 ≤ η^2*A) (hE : E = U+τ*A/r) :
    |E-P| *r ≤ (2*C*η^2+τ)*A := by
  have hcross : r*(G*z) ≤ η^2*A := by
    have hh := mul_nonneg hr.le (sq_nonneg (G-z))
    nlinarith
  have hUr := mul_le_mul_of_nonneg_right hU hr.le
  have hCr : C*(z^2+G*z)*r ≤ 2*C*η^2*A := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hzsmall hcross) hC
    nlinarith
  have hreg : |τ*A/r| = τ*A/r := abs_of_nonneg (by positivity)
  have htri : |E-P| ≤ |U-P|+τ*A/r := by
    rw [hE]
    have hh := abs_add_le (U-P) (τ*A/r)
    rw [hreg] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right htri hr.le
  have hdiv : τ*A/r*r = τ*A := div_mul_cancel₀ _ hr.ne'
  nlinarith

/-- The regularizer's time derivative may couple to stiff directions. Its
contribution is absorbed before discarding the negative stiff dissipation. -/
lemma stiff_corrected_dissipation {A z2 Udot Bdot D η τ C c δ : ℝ}
    (hA : 0 ≤ A) (hz : 0 ≤ z2) (hτ : 0 ≤ τ)
    (hU : Udot ≤ -(1-η)*A-c*z2) (hB : Bdot ≤ C*(A+z2))
    (hD : D = Udot+τ*Bdot) (hbudget : η+τ*C ≤ δ) (hstiff : τ*C ≤ c) :
    D ≤ -(1-δ)*A := by
  have hb := mul_le_mul_of_nonneg_left hB hτ
  have ha := mul_le_mul_of_nonneg_right hbudget hA
  have hs := mul_le_mul_of_nonneg_right hstiff hz
  nlinarith

/-- Fast relaxation in squared stiff distance implies a fixed exponential
weighted gain even when energy and regularizer nearly cancel separately. -/
lemma stiff_fast_weight_growth {E z2 L D C c α ε : ℝ}
    (hC : 0 < C) (hE : 0 ≤ E) (hα : 0 ≤ α) (hc : 0 ≤ c)
    (henergy : E ≤ C*z2) (hdiss : D ≤ -c*z2) (hL : -ε ≤ L) :
    (α*(c/C)-ε)*E ≤ E*L-α*D := by
  have hde : D ≤ -(c/C)*E := by
    have he := mul_le_mul_of_nonneg_left henergy (div_nonneg hc hC.le)
    have hid : (c/C)*(C*z2) = c*z2 := by field_simp
    rw [hid] at he
    linarith
  exact fast_weight_growth hE hα hL hde

/-- F305's large-force repair: positivity of the full energy forces a stiff
displacement. `G2` and `z2` denote squared norms, not signed forces. -/
lemma stiff_displacement_of_large_force {P U W A G2 z2 r η c C : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hC : 0 ≤ C) (hG : 0 ≤ G2)
    (hP : r*P ≤ C*A) (hlarge : η^2*A ≤ r^2*G2)
    (hsmall : 2*C*r ≤ c*η^2)
    (hW : W ≤ P-c*G2) (hU : U ≤ W+C*z2) (hpos : 0 < U) :
    (c/2)*G2 < C*z2 := by
  have h1 := mul_le_mul_of_nonneg_left hP (sq_nonneg η)
  have h2 := mul_le_mul_of_nonneg_left hlarge hC
  have h3 := mul_le_mul_of_nonneg_right hsmall hG
  have hη2 : 0 < η^2 := sq_pos_of_pos hη
  have hpr : r*(η^2*P-C*r*G2) ≤ 0 := by nlinarith
  have hp' : η^2*P ≤ C*r*G2 := by
    by_contra hn
    have hh : 0 < η^2*P-C*r*G2 := by linarith
    have := mul_pos hr hh
    linarith
  have hp : P ≤ (c/2)*G2 := by nlinarith
  linarith

/-- The large-force branch also controls the regularized energy by squared
stiff distance. Together with stiff dissipation this supplies the fast branch
of the weighted-growth estimate, including the regularizer itself. -/
lemma large_force_regularized_energy_le {P U W E A G2 z2 r η c C τ : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hc : 0 ≤ c) (hG : 0 ≤ G2)
    (hP : r*P ≤ C*A) (hlarge : η^2*A ≤ r^2*G2)
    (hsmall : 2*(C+τ)*r ≤ c*η^2)
    (hW : W ≤ P-c*G2) (hU : U ≤ W+C*z2) (hE : E = U+τ*A/r) :
    E ≤ C*z2 := by
  have hdiv : r*(τ*A/r) = τ*A := mul_div_cancel₀ _ hr.ne'
  have h1 : r*(P+τ*A/r) ≤ (C+τ)*A := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
  have h3 := mul_le_mul_of_nonneg_left hlarge (add_nonneg hC hτ)
  have h4 := mul_le_mul_of_nonneg_right hsmall hG
  have hη2 : 0 < η^2 := sq_pos_of_pos hη
  have hp : P+τ*A/r ≤ (c/2)*G2 := by
    have hh : r*(η^2*(P+τ*A/r)-(C+τ)*r*G2) ≤ 0 := by nlinarith
    have hinner : η^2*(P+τ*A/r) ≤ (C+τ)*r*G2 := by
      by_contra hn
      have hp' : 0 < η^2*(P+τ*A/r)-(C+τ)*r*G2 := by linarith
      have := mul_pos hr hp'
      linarith
    nlinarith
  have hshift := mul_nonneg hc hG
  rw [hE]
  linarith

/-- Actual differentiation of the weighted Jacobian. This uses derivatives
along time only; it does not assume C1 dependence on the initial point. -/
lemma weighted_jacobian_hasDerivAt {j E : ℝ → ℝ} {t j' E' α : ℝ}
    (hj : HasDerivAt j j' t) (hE : HasDerivAt E E' t) (hpos : 0 < E t) :
    HasDerivAt (fun s => j s*(E s)^(-α))
      ((E t)^(-α-1)*(E t*j'-α*j t*E')) t := by
  have hp := hE.rpow_const (p := -α) (Or.inl (ne_of_gt hpos))
  convert hj.mul hp using 1
  have he : (E t)^(-α) = (E t)^(-α-1)*(E t) := by
    calc (E t)^(-α) = (E t)^((-α-1)+1) := by congr 1; ring
         _ = (E t)^(-α-1)*(E t)^((1:ℝ)) := Real.rpow_add hpos _ _
         _ = (E t)^(-α-1)*(E t) := by rw [Real.rpow_one]
  rw [he]
  ring

/-- A positive multiplied logarithmic spare gives actual growth of the
weighted Jacobian along time. The singular weight is used only at `E>0`. -/
lemma weighted_jacobian_deriv_nonneg {j E : ℝ → ℝ} {t L D α : ℝ}
    (hj : HasDerivAt j (j t*L) t) (hE : HasDerivAt E D t)
    (hpos : 0 < E t) (hjpos : 0 ≤ j t) (hspare : 0 ≤ E t*L-α*D) :
    0 ≤ deriv (fun s => j s*(E s)^(-α)) t := by
  rw [(weighted_jacobian_hasDerivAt hj hE hpos).deriv]
  have hprod : 0 ≤ j t*(E t*L-α*D) := mul_nonneg hjpos hspare
  have hrpow : 0 ≤ (E t)^(-α-1) := Real.rpow_nonneg hpos.le _
  nlinarith

end Kuramoto.P3
