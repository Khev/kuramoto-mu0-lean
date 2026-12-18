import Kuramoto.Mu0.Threshold
import Kuramoto.P2.NearMainPartition

/-! PROVED: marked finite probability law. All ordered pairs, including loops,
are sampled independently with replacement. `Far.St` retains torque and PSD;
it does not redefine local minimality. -/
open Finset
namespace Kuramoto.Mu0
variable {V : Type} [Fintype V]

noncomputable def avg (f : V → ℝ) : ℝ := (∑ i, f i) / Fintype.card V
noncomputable def pairAvg (f : V → V → ℝ) : ℝ := avg (fun i => avg (f i))
noncomputable def degree (s : Far.St V) (i : V) : ℝ := avg (s.A i)
noncomputable def torque (s : Far.St V) (i : V) : ℝ :=
  avg (fun j => s.A i j * Real.sin (s.θ j - s.θ i))
noncomputable def hessian (s : Far.St V) (f : V → ℝ) : ℝ :=
  (1/2) * pairAvg (fun i j => s.A i j * Real.cos (s.θ j - s.θ i) * (f i-f j)^2)

def DegreeGE (s : Far.St V) (m : ℝ) : Prop := ∀ i, m ≤ degree s i

lemma avg_nonneg {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)
lemma avg_mono {f g : V → ℝ} (hf : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hf i) (Nat.cast_nonneg _)
lemma avg_const [Nonempty V] (c : ℝ) : avg (fun _ : V => c) = c := by
  simp [avg, Fintype.card_ne_zero]
lemma avg_add (f g : V → ℝ) : avg (fun i => f i+g i) = avg f+avg g := by
  simp [avg, sum_add_distrib, add_div]
lemma avg_mul (c : ℝ) (f : V → ℝ) : avg (fun i => c*f i) = c*avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]
lemma pairAvg_eq (f : V → V → ℝ) :
    pairAvg f = (∑ i, ∑ j, f i j)/(Fintype.card V : ℝ)^2 := by
  simp only [pairAvg, avg, ← sum_div]
  ring
lemma law_torque (s : Far.St V) (i : V) : torque s i = 0 := by
  simp [torque, avg, s.torque i]
lemma law_hessian (s : Far.St V) (f : V → ℝ) : 0 ≤ hessian s f := by
  rw [hessian, pairAvg_eq]
  have h := s.hess f
  simp_rw [Real.cos_sub (s.θ _) (s.θ _)] at h ⊢
  have he : (∑ i, ∑ j, s.A i j *
      (Real.cos (s.θ j)*Real.cos (s.θ i)+Real.sin (s.θ j)*Real.sin (s.θ i)) * (f i-f j)^2) =
      ∑ i, ∑ j, s.A i j *
      (Real.cos (s.θ i)*Real.cos (s.θ j)+Real.sin (s.θ i)*Real.sin (s.θ j)) * (f i-f j)^2 := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  rw [he]
  exact mul_nonneg (by norm_num) (div_nonneg h (sq_nonneg _))

lemma graph_degree (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (hθ : IsLocalMin (potential G) θ) (i : V) :
    degree (Far.stOf G θ hθ) i = ((G.degree i : ℝ)+1)/Fintype.card V := by
  classical
  unfold degree avg
  congr 1
  have he : ∀ j, (Far.stOf G θ hθ).A i j =
      (if i = j then (1:ℝ) else 0)+(if G.Adj i j then 1 else 0) := by
    intro j
    by_cases hij : i = j
    · subst j; simp [Far.stOf]
    · simp [Far.stOf, hij]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq]
  simp only [mem_univ, ite_true, sum_boole]
  rw [← G.card_neighborFinset_eq_degree i, G.neighborFinset_eq_filter]
  ring

/-- Exact finite-n surplus, including the loop of weight 1/n. -/
lemma graph_degree_surplus [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (i : V) :
    mu0 + (1-mu0)/(Fintype.card V : ℝ) ≤ degree (Far.stOf G θ hθ) i := by
  rw [graph_degree]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : (G.minDegree : ℝ) ≤ G.degree i := by exact_mod_cast G.minDegree_le_degree i
  unfold ConnectivityGE at hG
  apply (le_div_iff₀ hn).mpr
  field_simp
  nlinarith

lemma graph_degree_gt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (i : V) :
    mu0 < degree (Far.stOf G θ hθ) i := by
  have hs := graph_degree_surplus G hG θ hθ i
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : 0 < (1-mu0)/(Fintype.card V : ℝ) := div_pos (by linarith [mu0_lt_one]) hn
  linarith

/-- The singleton indicator retains the diagonal link contribution. -/
lemma cosine_field_bound (s : Far.St V) (u : V) :
    s.A u u ≤ ∑ v, s.A u v*Real.cos (s.θ v-s.θ u) := by
  classical
  let H (i j : V) := s.A i j*Real.cos (s.θ i-s.θ j)
  have hsym (i j : V) : H i j = H j i := by
    dsimp [H]
    rw [s.symm i j, ← Real.cos_neg (s.θ i-s.θ j)]
    congr 2; ring
  let f : V → ℝ := Pi.single u 1
  have he : (∑ i, ∑ j, H i j*(f i-f j)^2) =
      2*(∑ j, H u j)-2*H u u := by
    have hp (i j : V) : H i j*(f i-f j)^2 =
        (if i=u then H u j else 0)+(if j=u then H i u else 0)-
        (if i=u then if j=u then 2*H u u else 0 else 0) := by
      by_cases hi : i=u <;> by_cases hj : j=u <;> simp [f, hi, hj, eq_comm]
      ring
    simp_rw [hp, sum_sub_distrib, sum_add_distrib, sum_ite_irrel]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_const_zero, hsym]
    ring
  have hh := s.hess f
  change 0 ≤ ∑ i, ∑ j, H i j*(f i-f j)^2 at hh
  rw [he] at hh
  have hdiag : H u u = s.A u u := by simp [H]
  have hs : (∑ v, s.A u v*Real.cos (s.θ v-s.θ u)) = ∑ v, H u v := by
    apply sum_congr rfl; intro v _
    dsimp [H]
    rw [show s.θ v-s.θ u = -(s.θ u-s.θ v) by ring, Real.cos_neg]
  rw [hs]
  linarith

lemma graph_cosine_field [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) (u : V) :
    (Fintype.card V:ℝ)⁻¹ ≤ avg (fun v =>
      (Far.stOf G θ hθ).A u v*Real.cos (θ v-θ u)) := by
  have h := cosine_field_bound (Far.stOf G θ hθ) u
  have hphase : (Far.stOf G θ hθ).θ = θ := rfl
  rw [hphase] at h
  have he : (Far.stOf G θ hθ).A u u = 1 := by simp [Far.stOf]
  rw [he] at h
  unfold avg
  simpa only [one_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card V))

noncomputable def complexHessian (s : Far.St V) (f : V → ℂ) : ℝ :=
  (1/2)*pairAvg (fun i j => s.A i j*Real.cos (s.θ j-s.θ i)*‖f i-f j‖^2)

lemma complexHessian_eq (s : Far.St V) (f : V → ℂ) :
    complexHessian s f = hessian s (fun i => (f i).re)+hessian s (fun i => (f i).im) := by
  have he (i j : V) : ‖f i-f j‖^2 = ((f i).re-(f j).re)^2+((f i).im-(f j).im)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  unfold complexHessian hessian
  rw [pairAvg_eq, pairAvg_eq, pairAvg_eq]
  simp_rw [he, mul_add, sum_add_distrib]
  ring
lemma complexHessian_nonneg (s : Far.St V) (f : V → ℂ) : 0 ≤ complexHessian s f := by
  rw [complexHessian_eq]
  exact add_nonneg (law_hessian s _) (law_hessian s _)

end Kuramoto.Mu0
