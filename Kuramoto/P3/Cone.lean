import Kuramoto.P3.NullSets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Dynamical cone separation without differentiating the initial point
PROVED: a bounded difference satisfying the expanding quadratic cone estimate
cannot start in the positive cone. The hypotheses are on the vector field and
time derivatives, never on derivatives of the time map in its initial point.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Kuramoto.P3

/-- A bounded scalar function cannot have a strictly positive value while
its derivative is at least a positive constant times itself. -/
lemma nonpos_of_bounded_expansion {q q' : ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hd : ∀ t, HasDerivAt q (q' t) t)
    (hg : ∀ t, 0 ≤ t → lam*q t ≤ q' t)
    (hb : ∀ t, 0 ≤ t → q t ≤ M) : ∀ t, 0 ≤ t → q t ≤ 0 := by
  let w := fun t => q t * Real.exp (-lam*t)
  have hw (t : ℝ) : HasDerivAt w
      ((q' t-lam*q t)*Real.exp (-lam*t)) t := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-lam*s))
        ((-lam)*Real.exp (-lam*t)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-lam)).exp)
    exact ((hd t).mul he).congr_deriv (by ring)
  have hm : MonotoneOn w (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hw t).hasDerivWithinAt
    · intro t ht
      have ht' : 0 ≤ t := (interior_subset ht)
      exact mul_nonneg (sub_nonneg.mpr (hg t ht')) (Real.exp_pos _).le
  have hlim : Tendsto (fun t : ℝ => M*Real.exp (-lam*t)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlam)
    simpa [Function.comp_def, neg_mul] using he.const_mul M
  intro t ht
  have hle : w t ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop t, eventually_ge_atTop (0 : ℝ)] with s hst hs
    exact (hm ht hs hst).trans
      (mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le)
  have hp := Real.exp_pos (-lam*t)
  dsimp [w] at hle
  nlinarith

/-- One-sided maximum principle, including the boundary time zero. -/
lemma deriv_nonpos_of_forward_max {q : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt q d 0) (hq : ∀ t : ℝ, 0 ≤ t → q t ≤ q 0) : d ≤ 0 := by
  have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq t ht.le)) (by simpa using ht.le)

section InnerProduct
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The entire difference curve is bounded because both trajectories are
trapped. The strict spare `σ` rules out a nonzero boundary-cone difference. -/
theorem bounded_difference_cone_separation
    {u u' : ℝ → A} {v v' : ℝ → B} {lam σ M : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hcone : ∀ t, 0 ≤ t →
      lam*(‖u t‖^2-‖v t‖^2)+σ*(‖u t‖^2+‖v t‖^2) ≤
        2*inner ℝ (u t) (u' t)-2*inner ℝ (v t) (v' t))
    (hb : ∀ t, 0 ≤ t → ‖u t‖^2-‖v t‖^2 ≤ M)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) : ‖u 0‖ < ‖v 0‖ := by
  let q := fun t => ‖u t‖^2-‖v t‖^2
  let q' := fun t => 2*inner ℝ (u t) (u' t)-2*inner ℝ (v t) (v' t)
  have hd (t : ℝ) : HasDerivAt q (q' t) t := (hu t).norm_sq.sub (hv t).norm_sq
  have hn : ∀ t, 0 ≤ t → q t ≤ 0 := by
    apply nonpos_of_bounded_expansion hlam hd ?_ hb
    intro t ht
    have := hcone t ht
    have hp : 0 ≤ σ*(‖u t‖^2+‖v t‖^2) := mul_nonneg hσ.le (by positivity)
    dsimp [q, q']
    linarith
  have hstrict : q 0 < 0 := by
    by_contra hh
    have hz : q 0 = 0 := le_antisymm (hn 0 le_rfl) (le_of_not_gt hh)
    have hd0 : q' 0 ≤ 0 := deriv_nonpos_of_forward_max (hd 0) (by simpa [hz] using hn)
    have hh := hcone 0 le_rfl
    have hpos : 0 < ‖u 0‖^2+‖v 0‖^2 := by
      rcases hne with h | h
      · have := norm_pos_iff.mpr h
        nlinarith [sq_nonneg ‖v 0‖]
      · have := norm_pos_iff.mpr h
        nlinarith [sq_nonneg ‖u 0‖]
    have hp := mul_pos hσ hpos
    change ‖u 0‖^2-‖v 0‖^2 = 0 at hz
    dsimp [q'] at hd0
    nlinarith
  dsimp [q] at hstrict
  nlinarith [norm_nonneg (u 0), norm_nonneg (v 0)]

/-- The standard expanding/nonexpanding spectral estimates give a robust
quadratic cone inequality, with an explicit strict error budget. -/
lemma spectral_cone_spare {a b U V lam ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hu : lam*a-ε*(a+b) ≤ U) (hv : V ≤ ε*(a+b)) :
    lam*(a-b)+(lam-4*ε)*(a+b) ≤ 2*U-2*V := by nlinarith

end InnerProduct
end Kuramoto.P3
