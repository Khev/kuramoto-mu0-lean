import Kuramoto.P3.Square

/-! # Density, torque balance and occupied square corners
These results apply to augmented connectivity, including its finite-n correction.
-/
open Finset
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma augmented_dense_short_path {μ : ℝ} (hμ : 1/2 < μ)
    (hG : AugmentedConnectivityGE G μ) (u v : V) :
    u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  classical
  by_cases huv : u = v
  · exact Or.inl huv
  by_cases he : G.Adj u v
  · exact Or.inr (Or.inl he)
  by_contra hh
  have hno : ¬∃ w, G.Adj u w ∧ G.Adj w v := fun hw => hh (Or.inr (Or.inr hw))
  have hd : Disjoint (insert u (G.neighborFinset u)) (insert v (G.neighborFinset v)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rcases mem_insert.mp hw with hwu | hw
    · subst w
      rcases mem_insert.mp hw' with huv' | hw'
      · exact huv huv'
      · exact he ((G.mem_neighborFinset v u).mp hw').symm
    · rcases mem_insert.mp hw' with hwv | hw'
      · subst w
        exact he ((G.mem_neighborFinset u v).mp hw)
      · exact hno ⟨w, (G.mem_neighborFinset u w).mp hw,
          ((G.mem_neighborFinset v w).mp hw').symm⟩
  have hc := Finset.card_le_card (subset_univ
    (insert u (G.neighborFinset u) ∪ insert v (G.neighborFinset v)))
  rw [card_union_of_disjoint hd, card_insert_of_notMem (by simp),
    card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree, card_univ] at hc
  have hc' : ((G.degree u : ℝ)+1)+((G.degree v : ℝ)+1) ≤ Fintype.card V := by
    exact_mod_cast hc
  have hu : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
  have hv : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨u⟩)
  unfold AugmentedConnectivityGE at hG
  nlinarith

lemma sync_of_augmented_dense_links {μ : ℝ} (hμ : 1/2 < μ)
    (hG : AugmentedConnectivityGE G μ) {θ : V → ℝ}
    (he : ∀ u v, G.Adj u v → Real.cos (θ u-θ v) = 1) : IsSync θ := by
  intro u v
  rcases augmented_dense_short_path G hμ hG u v with rfl | h | ⟨w, hu, hv⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (he u v h)
    exact ⟨k, hk.symm⟩
  · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (he u w hu)
    obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).mp (he w v hv)
    refine ⟨k+l, ?_⟩
    push_cast
    linarith

/-- A positive quarter-turn torque at equilibrium requires a negative one. -/
lemma opposite_quarter_neighbor {θ : V → ℝ} (heq : IsEquilibrium G θ)
    (hs : IsSquare θ) {u v : V} (ha : G.Adj u v)
    (hv : Real.sin (θ v-θ u) = 1) :
    ∃ w, G.Adj u w ∧ Real.sin (θ w-θ u) = -1 := by
  classical
  have hsq := P2.square_of_D4_zero hs
  by_contra hn
  have hn' (w : V) (ha : G.Adj u w) : Real.sin (θ w-θ u) ≠ -1 := by
    intro hw
    exact hn ⟨w, ha, hw⟩
  have hterm (w : V) : 0 ≤ if G.Adj u w then Real.sin (θ w-θ u) else 0 := by
    split_ifs with haw
    · rcases P2.cs_cases (hsq w u) with h | h | h | h
      · rw [h.2]
      · rw [h.2]
      · rw [h.2]; norm_num
      · exact (hn' w haw h.2).elim
    · rfl
  have hp : 0 < field G θ u := by
    unfold field
    apply sum_pos' (fun w _ => hterm w)
    exact ⟨v, mem_univ v, by simp [ha, hv]⟩
  rw [heq u] at hp
  exact lt_irrefl 0 hp

/-- An unsynchronized dense flat square state has a quarter-turn edge. -/
lemma exists_quarter_edge {μ : ℝ} (hμ : 1/2 < μ)
    (hG : AugmentedConnectivityGE G μ) {θ : V → ℝ}
    (hf : IsFlat G θ) (hs : IsSquare θ) (hns : ¬IsSync θ) :
    ∃ u v, G.Adj u v ∧ Real.sin (θ v-θ u) = 1 := by
  classical
  by_contra hn
  apply hns
  apply sync_of_augmented_dense_links G hμ hG
  intro u v ha
  rcases P2.cs_cases (P2.square_of_D4_zero hs v u) with h | h | h | h
  · simpa only [← neg_sub (θ v) (θ u), Real.cos_neg] using h.1
  · exact (no_opposite_of_hess_nonneg G hf.2 (P2.square_of_D4_zero hs) ha h.1).elim
  · exact (hn ⟨u, v, ha, h.2⟩).elim
  · have hh : Real.sin (θ u-θ v) = 1 := by
      rw [← neg_sub (θ v) (θ u), Real.sin_neg, h.2]; norm_num
    exact (hn ⟨v, u, G.adj_symm ha, hh⟩).elim

lemma positive_quarter_neighbor {θ : V → ℝ} (heq : IsEquilibrium G θ)
    (hs : IsSquare θ) {u v : V} (ha : G.Adj u v)
    (hv : Real.sin (θ v-θ u) = -1) :
    ∃ w, G.Adj u w ∧ Real.sin (θ w-θ u) = 1 := by
  classical
  have hsq := P2.square_of_D4_zero hs
  by_contra hn
  have hn' (w : V) (ha : G.Adj u w) : Real.sin (θ w-θ u) ≠ 1 := by
    intro hw
    exact hn ⟨w, ha, hw⟩
  have hterm (w : V) : (if G.Adj u w then Real.sin (θ w-θ u) else 0) ≤ 0 := by
    split_ifs with haw
    · rcases P2.cs_cases (hsq w u) with h | h | h | h
      · rw [h.2]
      · rw [h.2]
      · exact (hn' w haw h.2).elim
      · rw [h.2]; norm_num
    · rfl
  have hp : field G θ u < 0 := by
    unfold field
    apply sum_neg' (fun w _ => hterm w)
    exact ⟨v, mem_univ v, by simp [ha, hv]⟩
  rw [heq u] at hp
  exact lt_irrefl 0 hp

/-- All four trigonometric corner values occur, including the opposite corner. -/
lemma four_corners_occupied {μ : ℝ} (hμ : 1/2 < μ)
    (hG : AugmentedConnectivityGE G μ) {θ : V → ℝ}
    (hf : IsFlat G θ) (hs : IsSquare θ) (hns : ¬IsSync θ) :
    ∃ a b c d : V,
      (Real.cos (θ b-θ a) = 0 ∧ Real.sin (θ b-θ a) = 1) ∧
      (Real.cos (θ c-θ a) = -1 ∧ Real.sin (θ c-θ a) = 0) ∧
      (Real.cos (θ d-θ a) = 0 ∧ Real.sin (θ d-θ a) = -1) := by
  obtain ⟨a, b, hab, hb⟩ := exists_quarter_edge G hμ hG hf hs hns
  obtain ⟨d, had, hd⟩ := opposite_quarter_neighbor G hf.1 hs hab hb
  have hba : Real.sin (θ a-θ b) = -1 := by
    rw [← neg_sub (θ b) (θ a), Real.sin_neg, hb]
  obtain ⟨c, hbc, hc⟩ := positive_quarter_neighbor G hf.1 hs (G.adj_symm hab) hba
  have hcb : Real.cos (θ c-θ b) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ c-θ b), sq_nonneg (Real.cos (θ c-θ b))]
  have hb0 : Real.cos (θ b-θ a) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ b-θ a), sq_nonneg (Real.cos (θ b-θ a))]
  have hd0 : Real.cos (θ d-θ a) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ d-θ a), sq_nonneg (Real.cos (θ d-θ a))]
  refine ⟨a,b,c,d, ⟨hb0,hb⟩, ?_, ⟨hd0,hd⟩⟩
  rw [show θ c-θ a = (θ c-θ b)+(θ b-θ a) by ring]
  rw [Real.cos_add, Real.sin_add, hcb, hb0, hc, hb]
  norm_num
end Kuramoto.P3
