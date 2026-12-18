import Kuramoto.P3.SplitRigid
/-! PROVED. The exact component formula implies the two rigid estimates,
locally and uniformly in direction. The inputs are static masses, a linear
coordinate bound, and a finite degree coefficient test. -/
open Finset Filter
open scoped Topology
namespace Kuramoto.P3

structure RigidProfile (ι X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  sign : ι → ℝ
  mass : ι → ℝ
  rate : ι → ℝ
  invB : ℝ
  invD : ℝ
  beta : X →L[ℝ] ℝ
  rel : ι → X →L[ℝ] ℝ

namespace RigidProfile
variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : RigidProfile ι X)

noncomputable def b (x : X) := Real.sin (P.beta x)
noncomputable def c (x : X) := Real.cos (P.beta x)
noncomputable def y (x : X) (i : ι) := 2*Real.sin (P.rel i x/2)
noncomputable def h (x : X) (i : ι) := Real.cos (P.rel i x/2)
noncomputable def Q (x : X) := ∑ i, P.sign i*P.mass i*(P.y x i)^2
noncomputable def H (x : X) := ∑ i, P.sign i*P.mass i*P.y x i*P.h x i
noncomputable def imbalance (x : X) := ∑ i, P.sign i*P.rate i*Real.cos (P.rel i x)
noncomputable def val (x : X) := P.b x*P.Q x
noncomputable def tr (x : X) := 2*P.b x*P.imbalance x+
  P.c x*P.H x*(P.invD-P.invB)-P.val x*(P.invB+P.invD)/2
noncomputable def mid (x : X) := (P.invB*(P.c x*P.Q x-2*P.b x*P.H x)^2+
  P.invD*(P.c x*P.Q x+2*P.b x*P.H x)^2)/4
noncomputable def sqGrad (x : X) :=
  4*(P.b x)^2*(∑ i, P.mass i*P.rate i*(P.y x i)^2*(P.h x i)^2)+P.mid x

private lemma angle_le_twice_sin {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ 2*|Real.sin x| := by
  have hh := Real.mul_abs_le_abs_sin (x := x)
  have hp : 1/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hpi : |x| ≤ Real.pi/2 := by linarith [Real.two_le_pi]
  have h1 := mul_le_mul_of_nonneg_right hp (abs_nonneg x)
  linarith [hh hpi]

/-- The explicit coefficient test is on the cubic jet, at x=0 only. -/
theorem local_rigid_bounds {kmin M : ℝ} (hkmin : 0 < kmin)
    (hK : ∀ i, kmin ≤ P.rate i) (hM : 0 ≤ M)
    (hchart : ∀ x, ‖x‖ ≤ M*(|P.beta x|+Real.sqrt (∑ i, P.mass i*(P.rel i x)^2)))
    (hsign : ∀ i, |P.sign i| ≤ 1) (hm : ∀ i, 0 ≤ P.mass i)
    (hu : 0 < P.invB) (hv : 0 < P.invD)
    (hcoeff : ∀ i, P.sign i*P.imbalance 0 ≤ (13/9)*P.rate i) :
    ∃ C : ℝ, ∃ R > (0 : ℝ), ∀ x : X, ‖x‖ ≤ R →
      P.val x*‖x‖ ≤ C*P.sqGrad x ∧
      P.val x*P.tr x ≤ (53/72)*P.sqGrad x := by
  have hb0 : ∀ᶠ x in 𝓝 (0:X), |P.beta x| < 1 ∧ 1/2 < P.c x := by
    apply Filter.Eventually.and
    · exact P.beta.continuous.continuousAt.abs.eventually_lt continuousAt_const (by simp)
    · have hc : Continuous P.c := by unfold c; fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by norm_num [c])
  have hi0 : ∀ᶠ x in 𝓝 (0:X), ∀ i, |P.rel i x| < 1 ∧ (255/256:ℝ) < (P.h x i)^2 := by
    apply eventually_all.mpr
    intro i
    apply Filter.Eventually.and
    · exact (P.rel i).continuous.continuousAt.abs.eventually_lt continuousAt_const (by simp)
    · have hc : Continuous (fun x => (P.h x i)^2) := by unfold h; fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by norm_num [h])
  have hc : Continuous (fun x => |P.imbalance x-P.imbalance 0|) := by unfold imbalance; fun_prop
  have him := hc.continuousAt (x := (0:X)) |>.eventually_lt (g := fun _ => kmin/144)
      continuousAt_const (by simp; positivity)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp ((hb0.and hi0).and him)
  let μ := min P.invB P.invD
  have hμ : 0 < μ := lt_min hu hv
  let K := max (8/μ) (1/kmin)
  refine ⟨2*(2*M)*K,R/2,half_pos hR,?_⟩
  intro x hx
  have hx' : x ∈ Metric.ball (0:X) R := by simpa using (lt_of_le_of_lt hx (half_lt_self hR))
  obtain ⟨⟨⟨hbx,hcx⟩,hix⟩,himx⟩ := hsub hx'
  have hq (i) : P.sign i*P.imbalance x ≤ 2*(53/72)*P.rate i*(P.h x i)^2 :=
    exact_split_coefficient (hkmin.le.trans (hK i)) (hsign i) (hcoeff i)
      (himx.le.trans (by linarith [hK i])) (hix i).2.le
  refine ⟨?_,exact_split_trace P.sign P.mass P.rate (P.y x) (P.h x) (P.b x) (P.c x)
    (P.Q x) (P.H x) (P.imbalance x) P.invB P.invD _ hu.le hv.le (by norm_num) hm rfl hq⟩
  let n := Real.sqrt (∑ i, P.mass i*(P.y x i)^2)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hn2 : n^2 = ∑ i, P.mass i*(P.y x i)^2 := Real.sq_sqrt
    (sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _))
  have hy (i) : |P.rel i x| ≤ 2*|P.y x i| := by
    have hi := (hix i).1.le
    have ha := angle_le_twice_sin (x := P.rel i x/2) (by rw [abs_div]; norm_num; linarith)
    rw [abs_div] at ha
    simp only [y,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at *
    linarith only [ha]
  have hsum : (∑ i, P.mass i*(P.rel i x)^2) ≤ (2*n)^2 := by
    rw [mul_pow,hn2,mul_sum]
    apply sum_le_sum
    intro i _
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hy i)
    rw [sq_abs,mul_pow,sq_abs] at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (hm i)]
  have hrad := hchart x
  have hroot := (Real.sqrt_le_iff).mpr ⟨(by positivity : 0 ≤ 2*n),hsum⟩
  have hbeta : |P.beta x| ≤ 2*|P.b x| := angle_le_twice_sin hbx.le
  have hrad' : ‖x‖ ≤ (2*M)*(|P.b x|+n) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hbeta hroot) hM
    nlinarith only [hrad,this]
  have hQ : |P.Q x| ≤ n^2 := by
    rw [hn2]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_mul,abs_of_nonneg (hm i),abs_of_nonneg (sq_nonneg ((P.y x) i))]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsign i) (hm i)) (sq_nonneg _)
  let I := 4*(P.b x)^2*(∑ i, P.mass i*P.rate i*(P.y x i)^2*(P.h x i)^2)
  have hIb : kmin*(P.b x*n)^2 ≤ I := by
    have hsum' : kmin*n^2 ≤ 4*∑ i, P.mass i*P.rate i*(P.y x i)^2*(P.h x i)^2 := by
      rw [hn2,mul_sum,mul_sum]
      apply sum_le_sum
      intro i _
      have h0 : 1 ≤ 4*(P.h x i)^2 := by linarith [(hix i).2]
      have h1 := mul_le_mul (hK i) h0 (by norm_num : (0:ℝ)≤1) (hkmin.le.trans (hK i))
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hm i) (sq_nonneg (P.y x i)))
      nlinarith only [h2]
    dsimp [I]
    nlinarith only [mul_le_mul_of_nonneg_left hsum' (sq_nonneg (P.b x))]
  have hIn : 0 ≤ I := (mul_nonneg hkmin.le (sq_nonneg _)).trans hIb
  have hmn : 0 ≤ P.mid x := by dsimp [mid]; positivity
  have hA : 0 ≤ P.sqGrad x := add_nonneg hIn hmn
  have hK1 : 1/kmin ≤ K := le_max_right .. 
  have hK2 : 8/μ ≤ K := le_max_left .. 
  have hbn : (P.b x*n)^2 ≤ K*P.sqGrad x := by
    have h0 : kmin*(P.b x*n)^2 ≤ P.sqGrad x := hIb.trans (le_add_of_nonneg_right hmn)
    have h1 : (P.b x*n)^2 ≤ (P.sqGrad x)/kmin := (le_div_iff₀ hkmin).mpr (by linarith)
    nlinarith only [h1,mul_le_mul_of_nonneg_right hK1 hA,
      show (P.sqGrad x)/kmin=(1/kmin)*P.sqGrad x by ring]
  have hmid : μ*(P.Q x)^2 ≤ 8*P.mid x := by
    have h1 := mul_le_mul_of_nonneg_right (show μ ≤ P.invB from min_le_left ..)
      (sq_nonneg (P.c x*P.Q x-2*P.b x*P.H x))
    have h2 := mul_le_mul_of_nonneg_right (show μ ≤ P.invD from min_le_right ..)
      (sq_nonneg (P.c x*P.Q x+2*P.b x*P.H x))
    have h3 := (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ P.c x)).2 hcx.le
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hμ.le (sq_nonneg (P.Q x)))
    dsimp [mid]
    nlinarith only [h1,h2,h4,mul_nonneg hμ.le (sq_nonneg (P.b x*P.H x))]
  have hQ2 : (P.Q x)^2 ≤ K*P.sqGrad x := by
    have h0 : μ*(P.Q x)^2 ≤ 8*P.sqGrad x := by change _ ≤ 8*(I+_); linarith
    have h1 : (P.Q x)^2 ≤ (8*P.sqGrad x)/μ := (le_div_iff₀ hμ).mpr (by linarith)
    nlinarith only [h1,mul_le_mul_of_nonneg_right hK2 hA,
      show (8*P.sqGrad x)/μ=(8/μ)*P.sqGrad x by ring]
  apply (mul_le_mul_of_nonneg_right (le_abs_self (P.val x)) (norm_nonneg _)).trans
  exact exact_split_radial (norm_nonneg _) hn (by positivity) hrad' hQ hQ2 hbn

#print axioms local_rigid_bounds
end RigidProfile
end Kuramoto.P3
