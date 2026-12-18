import Kuramoto.P2.NearMainPartition
import Kuramoto.P2.NearMainConcentration

/-! PROVED: exact order-parameter, sine-budget and centered-moment identities
for the global graph-phase partition. -/
namespace Kuramoto.P2.NearMain
open Finset
variable {V : Type} [Fintype V]

lemma exp_winding (s : ℝ) (m : ℤ) :
    Complex.exp (((s+2*Real.pi*m:ℝ):ℂ)*Complex.I) = Complex.exp ((s:ℂ)*Complex.I) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨m, ?_⟩
  push_cast
  ring

lemma exp_corner (j : Fin 4) :
    Complex.exp ((((j:ℕ):ℝ)*Real.pi/2:ℝ)*Complex.I) = Complex.I^(j:ℕ) := by
  have he : ((((j:ℕ):ℝ)*Real.pi/2:ℝ):ℂ)*Complex.I =
      (j:ℕ)*((Real.pi:ℂ)/2*Complex.I) := by push_cast; ring
  rw [he, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

namespace PhasePartition
variable {θ : V → ℝ} {h : ℝ} (P : PhasePartition θ h)

lemma order_weighted (φ : V → ℝ) (k : ℤ) :
    orderParam φ k = ∑ a, (P.x a:ℂ)*Complex.exp (((k:ℝ)*φ a:ℝ)*Complex.I) := by
  unfold orderParam x
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum]
  ring

lemma order_re (φ : V → ℝ) (k : ℤ) :
    (orderParam φ k).re = ∑ a, P.x a*Real.cos ((k:ℝ)*φ a) := by
  rw [P.order_weighted, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_ofReal_mul_I_re]

lemma order_im (φ : V → ℝ) (k : ℤ) :
    (orderParam φ k).im = ∑ a, P.x a*Real.sin ((k:ℝ)*φ a) := by
  rw [P.order_weighted, Complex.im_sum]
  apply sum_congr rfl
  intro a _
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [Complex.exp_ofReal_mul_I_im]

/-- Original graph phases and centered trial phases differ only by a common
rotation and the explicitly recorded integer windings. -/
lemma exp_phase (a : V) (p : ℝ) :
    Complex.exp (((θ a-P.shift-p:ℝ):ℂ)*Complex.I) =
      Complex.I^(P.corner a:ℕ)*Complex.exp (((P.u a-p:ℝ):ℂ)*Complex.I) := by
  rw [P.phase_eq a]
  have he : P.shift+(P.corner a:ℕ)*Real.pi/2+P.u a+2*Real.pi*P.winding a-P.shift-p =
      ((P.corner a:ℕ)*Real.pi/2+(P.u a-p))+2*Real.pi*P.winding a := by ring
  rw [he, exp_winding]
  have he' : (((P.corner a:ℕ)*Real.pi/2+(P.u a-p):ℝ):ℂ)*Complex.I =
      (((P.corner a:ℕ)*Real.pi/2:ℝ):ℂ)*Complex.I+((P.u a-p:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he', Complex.exp_add, exp_corner]

lemma exp_centered (a : V) :
    Complex.exp (((θ a-P.shift-P.mean:ℝ):ℂ)*Complex.I) =
      Complex.I^(P.corner a:ℕ)*Complex.exp ((P.t a:ℂ)*Complex.I) := P.exp_phase a P.mean

lemma exp_fourth (a : V) (p : ℝ) :
    Complex.exp (((4*(θ a-P.shift-p):ℝ):ℂ)*Complex.I) =
      Complex.exp (((4*(P.u a-p):ℝ):ℂ)*Complex.I) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(P.corner a:ℕ)+4*P.winding a, ?_⟩
  rw [P.phase_eq a]
  push_cast
  ring

lemma fourth_re (p : ℝ) :
    (orderParam (fun a => θ a-P.shift-p) 4).re =
      ∑ a, P.x a*Real.cos (4*(P.u a-p)) := by
  rw [P.order_re]
  apply sum_congr rfl
  intro a _
  have he := congrArg Complex.re (P.exp_fourth a p)
  simpa only [Complex.exp_ofReal_mul_I_re, Int.cast_ofNat] using congrArg (P.x a * ·) he

lemma fourth_im (p : ℝ) :
    (orderParam (fun a => θ a-P.shift-p) 4).im =
      ∑ a, P.x a*Real.sin (4*(P.u a-p)) := by
  rw [P.order_im]
  apply sum_congr rfl
  intro a _
  have he := congrArg Complex.im (P.exp_fourth a p)
  simpa only [Complex.exp_ofReal_mul_I_im, Int.cast_ofNat] using congrArg (P.x a * ·) he

lemma fourth_norm (p : ℝ) :
    ‖orderParam (fun a => θ a-P.shift-p) 4‖ = ‖orderParam θ 4‖ := by
  rw [norm_shift_order (fun a => θ a-P.shift) p, norm_shift_order]

lemma fourth_cosine : ∑ a, P.x a*Real.cos (4*P.u a) = ‖orderParam θ 4‖ := by
  have he := P.fourth_re 0
  simp only [sub_zero] at he
  rw [P.fourth, Complex.ofReal_re] at he
  exact he.symm

lemma fourth_sine : ∑ a, P.x a*Real.sin (4*P.u a) = 0 := by
  have he := P.fourth_im 0
  simp only [sub_zero] at he
  rw [P.fourth, Complex.ofReal_im] at he
  exact he.symm

lemma sine_budget [Nonempty V] :
    (∑ a, P.x a*(Real.sin (2*P.u a))^2) = (1-‖orderParam θ 4‖)/2 := by
  have hp (a : V) : (Real.sin (2*P.u a))^2 = (1-Real.cos (4*P.u a))/2 := by
    have hc := Real.cos_two_mul (2*P.u a)
    have hs := Real.sin_sq_add_cos_sq (2*P.u a)
    rw [show 2*(2*P.u a)=4*P.u a by ring] at hc
    nlinarith only [hc, hs]
  simp_rw [hp, ← mul_div_assoc]
  rw [← sum_div]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, P.mass, P.fourth_cosine]

lemma main_mass_le_one [Nonempty V] : (∑ a ∈ P.main, P.x a) ≤ 1 := by
  have hs := P.mass_split
  linarith only [hs, P.b_nonneg]

lemma mean_identity (hmass : 0 < ∑ a ∈ P.main, P.x a) :
    (∑ a ∈ P.main, P.x a*P.u a) = P.mean*(∑ a ∈ P.main, P.x a) := by
  rw [mean, div_mul_cancel₀ _ hmass.ne']

lemma centered (hmass : 0 < ∑ a ∈ P.main, P.x a) :
    ∑ a ∈ P.main, P.x a*P.t a = 0 := centered_first _ _ _ (P.mean_identity hmass)

lemma variance_eq (hmass : 0 < ∑ a ∈ P.main, P.x a) :
    P.variance = (∑ a ∈ P.main, P.x a*(P.u a)^2)-P.mean^2*(∑ a ∈ P.main, P.x a) :=
  centered_second _ _ _ (P.mean_identity hmass)

lemma variance_le (hmass : 0 < ∑ a ∈ P.main, P.x a) :
    P.variance ≤ ∑ a ∈ P.main, P.x a*(P.u a)^2 :=
  centered_second_le _ _ _ (fun a _ => P.x_nonneg a) (P.mean_identity hmass)

/-- The D4 comparison consumed by both numeric final_absorption theorems.
The second rotation by the main mean is essential for the centered variance. -/
lemma D4_le [Nonempty V] : D4 θ ≤ 16*P.variance+4*P.b := by
  have hre : (orderParam (fun a => θ a-P.shift-P.mean) 4).re =
      (∑ a ∈ P.main, P.x a*Real.cos (4*P.t a))+
      ∑ a ∈ P.stray, P.x a*Real.cos (4*(P.u a-P.mean)) := by
    rw [P.fourth_re, ← P.sum_split]
    rfl
  have hd := fourth_defect_moments P.main P.stray P.x P.t P.x
    (fun a => 4*(P.u a-P.mean)) (orderParam (fun a => θ a-P.shift-P.mean) 4)
    (fun a _ => P.x_nonneg a) (fun a _ => P.x_nonneg a) P.mass_split hre
  rw [P.fourth_norm] at hd
  exact hd

lemma group_second_sum :
    (∑ j : Fin 4, ∑ a ∈ P.group j, P.x a*(P.t a)^2) = P.variance := P.sum_groups _
lemma group_first_sum (hmass : 0 < ∑ a ∈ P.main, P.x a) :
    (∑ j : Fin 4, ∑ a ∈ P.group j, P.x a*P.t a) = 0 := by rw [P.sum_groups, P.centered hmass]

end PhasePartition
end Kuramoto.P2.NearMain
