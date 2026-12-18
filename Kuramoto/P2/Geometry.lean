import Kuramoto.P2.Square

open Finset
namespace Kuramoto.P2
variable {V : Type} [Fintype V]

lemma norm_phase (θ : V → ℝ) (k : ℤ) (u : V) :
    ‖Complex.exp (((k : ℝ) * θ u : ℝ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

/-- The order parameter is bounded for nonempty vertex sets. -/
lemma norm_orderParam_le [Nonempty V] (θ : V → ℝ) (k : ℤ) :
    ‖orderParam θ k‖ ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold orderParam
  rw [norm_div]
  simp only [Complex.norm_natCast]
  apply (div_le_iff₀ hn).mpr
  simpa only [norm_phase, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] using (norm_sum_le (s := (univ : Finset V))
    (f := fun u => Complex.exp (((k : ℝ) * θ u : ℝ) * Complex.I)))

lemma D4_bounds [Nonempty V] (θ : V → ℝ) : 0 ≤ D4 θ ∧ D4 θ ≤ 1 := by
  have h := norm_orderParam_le θ 4
  have h0 := norm_nonneg (orderParam θ 4)
  unfold D4
  constructor <;> nlinarith [sq_nonneg ‖orderParam θ 4‖]

/-- Equality in the triangle inequality pins every fourth-harmonic phase. -/
lemma exp_four_eq_of_D4_zero [Nonempty V] {θ : V → ℝ} (h : D4 θ = 0) (u v : V) :
    Complex.exp (((4 : ℝ) * θ u : ℝ) * Complex.I) =
      Complex.exp (((4 : ℝ) * θ v : ℝ) * Complex.I) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hp : ‖orderParam θ 4‖ = 1 := by
    unfold D4 at h
    nlinarith [norm_nonneg (orderParam θ 4)]
  have he : ‖∑ w, Complex.exp (((4 : ℝ) * θ w : ℝ) * Complex.I)‖ =
      ∑ w, ‖Complex.exp (((4 : ℝ) * θ w : ℝ) * Complex.I)‖ := by
    unfold orderParam at hp
    rw [norm_div] at hp
    simp only [Complex.norm_natCast] at hp
    have hh := (div_eq_iff (ne_of_gt hn)).mp hp
    simpa only [Complex.norm_exp_ofReal_mul_I, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul, Int.cast_ofNat] using hh
  obtain ⟨c, hc⟩ := norm_sum_eq_iff_exists_smul.mp he
  rw [hc u (mem_univ u), hc v (mem_univ v)]
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

/-- The exact square criterion required by Lemma quarter follows from D4=0. -/
lemma square_of_D4_zero {θ : V → ℝ} (h : D4 θ = 0) :
    ∀ u v, Real.sin (θ u - θ v) * Real.cos (θ u - θ v) = 0 := by
  intro u v
  letI : Nonempty V := ⟨u⟩
  have he := exp_four_eq_of_D4_zero h u v
  have he' : Complex.exp (((4 * (θ u - θ v) : ℝ) : ℂ) * Complex.I) = 1 := by
    have := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he
    convert this using 2 <;> push_cast <;> ring
  have hc : Real.cos (4 * (θ u - θ v)) = 1 := by
    have hh := congrArg Complex.re he'
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using hh
  have hs := Real.sin_sq_add_cos_sq (2 * (θ u - θ v))
  rw [show 4 * (θ u - θ v) = 2 * (2 * (θ u - θ v)) by ring,
    Real.cos_two_mul] at hc
  have hz : Real.sin (2 * (θ u - θ v)) = 0 := by nlinarith
  rw [Real.sin_two_mul] at hz
  linarith

/-- Density above one half gives an edge or a common neighbor for distinct vertices. -/
lemma dense_short_path (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : 1 / 2 < μ) (hG : ConnectivityGE G μ) (u v : V) :
    u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  classical
  by_cases huv : u = v
  · exact Or.inl huv
  by_cases he : G.Adj u v
  · exact Or.inr (Or.inl he)
  by_contra hh
  have hno : ¬ ∃ w, G.Adj u w ∧ G.Adj w v := by
    intro hw
    exact hh (Or.inr (Or.inr hw))
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact hno ⟨w, ((G.mem_neighborFinset u w).mp hw), ((G.mem_neighborFinset v w).mp hw').symm⟩
  have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ univ.erase u := by
    intro w hw
    simp only [mem_erase, mem_univ, and_true]
    intro hwu
    subst w
    rcases mem_union.mp hw with hw | hw
    · exact G.irrefl ((G.mem_neighborFinset u u).mp hw)
    · exact he ((G.mem_neighborFinset v u).mp hw).symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u), card_univ] at hc
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hn' : (1 : ℝ) < Fintype.card V := by
    have : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    exact_mod_cast this
  have hc' : (G.degree u : ℝ) + G.degree v ≤ (Fintype.card V : ℝ) - 1 := by
    exact_mod_cast hc
  have hu : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
  have hv : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
  unfold ConnectivityGE at hG
  nlinarith

/-- Synchrony propagates along edges and the two-edge paths supplied by density. -/
lemma sync_of_dense_links (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : 1 / 2 < μ) (hG : ConnectivityGE G μ) {θ : V → ℝ}
    (hedge : ∀ u v, G.Adj u v → Real.cos (θ u - θ v) = 1) : IsSync θ := by
  intro u v
  rcases dense_short_path G hμ hG u v with rfl | he | ⟨w, huw, hwv⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (hedge u v he)
    exact ⟨k, hk.symm⟩
  · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (hedge u w huw)
    obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).mp (hedge w v hwv)
    refine ⟨k + l, ?_⟩
    push_cast
    linarith

/-- The D4=0 branch of paper 2, end to end, for every density above one half. -/
theorem sync_of_D4_zero (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : 1 / 2 < μ) (hG : ConnectivityGE G μ) (θ : V → ℝ)
    (hθ : IsLocalMin (potential G) θ) (hD : D4 θ = 0) : IsSync θ := by
  apply sync_of_dense_links G hμ hG
  intro u v huv
  exact square_links G hθ (square_of_D4_zero hD) huv

end Kuramoto.P2
