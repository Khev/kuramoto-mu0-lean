import Kuramoto.P3.SquareStructure

/-! # Occupied groups and augmented-degree upper bounds -/
open Finset
namespace Kuramoto.P3
variable {V : Type} [Fintype V]

noncomputable def cornerGroup (θ : V → ℝ) (a : V) : Finset V := by
  classical
  exact univ.filter (fun v => Real.cos (θ v-θ a) = 1)

@[simp] lemma mem_cornerGroup (θ : V → ℝ) (a v : V) :
    v ∈ cornerGroup θ a ↔ Real.cos (θ v-θ a) = 1 := by
  classical
  simp [cornerGroup]

lemma cornerGroup_nonempty (θ : V → ℝ) (a : V) : (cornerGroup θ a).Nonempty :=
  ⟨a, by simp⟩

lemma sin_zero_of_cos_one {t : ℝ} (h : Real.cos t = 1) : Real.sin t = 0 := by
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]

lemma sin_zero_of_cos_neg_one {t : ℝ} (h : Real.cos t = -1) : Real.sin t = 0 := by
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma every_group_has_opposite {μ : ℝ} (hμ : 1/2 < μ)
    (hG : AugmentedConnectivityGE G μ) {θ : V → ℝ}
    (hf : IsFlat G θ) (hs : IsSquare θ) (hns : ¬IsSync θ) (u : V) :
    ∃ v, Real.cos (θ v-θ u) = -1 := by
  obtain ⟨a,b,c,d,hb,hc,hd⟩ := four_corners_occupied G hμ hG hf hs hns
  rcases P2.cs_cases (P2.square_of_D4_zero hs u a) with hu | hu | hu | hu
  · refine ⟨c, ?_⟩
    rw [P2.cos_diff (θ c) (θ u) (θ a), hc.1, hc.2, hu.1, hu.2]
    norm_num
  · refine ⟨a, ?_⟩
    rw [← neg_sub (θ u) (θ a), Real.cos_neg, hu.1]
  · refine ⟨d, ?_⟩
    rw [P2.cos_diff (θ d) (θ u) (θ a), hd.1, hd.2, hu.1, hu.2]
    norm_num
  · refine ⟨b, ?_⟩
    rw [P2.cos_diff (θ b) (θ u) (θ a), hb.1, hb.2, hu.1, hu.2]
    norm_num

/-- A corner group is disjoint from the opposite vertex and its neighbors. -/
lemma cornerGroup_card_add_degree_le {θ : V → ℝ} (hf : IsFlat G θ)
    (hs : IsSquare θ) {a b : V} (hb : Real.cos (θ b-θ a) = -1) :
    (cornerGroup θ a).card + (G.degree b+1) ≤ Fintype.card V := by
  classical
  have hb0 := sin_zero_of_cos_neg_one hb
  have hd : Disjoint (cornerGroup θ a) (insert b (G.neighborFinset b)) := by
    rw [Finset.disjoint_left]
    intro v hv hnb
    have hv1 := (mem_cornerGroup θ a v).mp hv
    have hv0 := sin_zero_of_cos_one hv1
    have hvb : Real.cos (θ v-θ b) = -1 := by
      rw [P2.cos_diff (θ v) (θ b) (θ a), hv1, hv0, hb, hb0]
      norm_num
    rcases mem_insert.mp hnb with rfl | hnb
    · norm_num at hvb
    · exact no_opposite_of_hess_nonneg G hf.2 (P2.square_of_D4_zero hs)
        ((G.mem_neighborFinset b v).mp hnb) hvb
  have hc := Finset.card_le_card (subset_univ (cornerGroup θ a ∪ insert b (G.neighborFinset b)))
  rw [card_union_of_disjoint hd, card_insert_of_notMem (by simp),
    G.card_neighborFinset_eq_degree, card_univ] at hc
  exact hc

lemma cornerGroup_upper_of_opposite {μ : ℝ} (hG : AugmentedConnectivityGE G μ)
    {θ : V → ℝ} (hf : IsFlat G θ) (hs : IsSquare θ) {a b : V}
    (hb : Real.cos (θ b-θ a) = -1) :
    ((cornerGroup θ a).card : ℝ) ≤ (1-μ)*Fintype.card V := by
  have hc := cornerGroup_card_add_degree_le G hf hs hb
  have hc' : ((cornerGroup θ a).card : ℝ)+(G.degree b+1) ≤ Fintype.card V := by
    exact_mod_cast hc
  have hdeg : (G.minDegree : ℝ) ≤ G.degree b := by exact_mod_cast G.minDegree_le_degree b
  unfold AugmentedConnectivityGE at hG
  nlinarith

lemma cornerGroup_upper {μ : ℝ} (hμ : 1/2 < μ) (hG : AugmentedConnectivityGE G μ)
    {θ : V → ℝ} (hf : IsFlat G θ) (hs : IsSquare θ) (hns : ¬IsSync θ) (a : V) :
    ((cornerGroup θ a).card : ℝ) ≤ (1-μ)*Fintype.card V := by
  obtain ⟨b,hb⟩ := every_group_has_opposite G hμ hG hf hs hns a
  exact cornerGroup_upper_of_opposite G hG hf hs hb
end Kuramoto.P3
