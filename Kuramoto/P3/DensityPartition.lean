import Kuramoto.P3.PieceCounts
open Finset
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]

instance : Nonempty (D.EvenPiece G) := by
  obtain ⟨c,h⟩ := D.loc_onto G (false,false); exact ⟨⟨c,congrArg Prod.fst h⟩⟩

lemma side_mass (b : Bool) :
    (∑ i ∈ univ.filter (fun i => D.side G i=b), D.mass G i.val)=D.frac (false,b) :=
  (D.sum_sides G b (D.mass G)).trans (D.sum_member_mass G _)

lemma side_number (b : Bool) :
    (univ.filter (fun i => D.side G i=b)).card=(D.members G (false,b)).card := by
  simpa using D.sum_sides G b (fun _ => (1:ℕ))

lemma even_mass_total : (∑ i : D.EvenPiece G,D.mass G i.val)=D.frac (false,false)+D.frac (false,true) := by
  rw [← D.side_mass G false,← D.side_mass G true]
  conv_rhs => simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  cases h : D.side G i <;> simp

lemma normalized_coeff {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) :
    ∀ i, (if D.side G i then (1:ℝ) else -1)*
        (∑ j, (if D.side G j then (1:ℝ) else -1)*D.rate G j) ≤ (13/9)*D.rate G i := by
  apply degree_controls_signed_rates (D.side G) (fun i => D.mass G i.val) (D.rate G) hμ.le
    ((min_le_left ..).trans (D.upper_frac G (by linarith) hG hf hs hn (true,false)))
  · intro i; unfold mass; positivity
  · intro i; unfold rate; positivity
  · exact D.rate_degree G hG hf hs
  · exact D.rate_cap G hf.1
  · rw [D.even_mass_total]
    have hh := D.total_any false false false
    simp only [Bool.not_false] at hh
    have h1 : D.little true ≤ D.frac (true,false) := min_le_left ..
    have h2 : D.little true ≤ D.frac (true,true) := min_le_right ..
    change D.frac (false,false)+D.frac (false,true)+2*D.little true ≤ 1
    linarith
  · intro b; rw [D.side_number]; exact D.at_most_two G hμ hG hf hs hn false b
  · intro b; rw [← card_pos,D.side_number]; exact card_pos.mpr (D.member_nonempty G _)
  · intro b; rw [D.side_mass]
    have h0 := D.group_degree G hG hf hs (true,false)
    have h1 := D.group_degree G hG hf hs (true,true)
    change μ ≤ D.frac (true,false)+2*D.little false at h0
    change μ ≤ D.frac (true,true)+2*D.little false at h1
    have he : D.little false ≤ D.frac (false,b) := by cases b <;> first | exact min_le_left .. | exact min_le_right ..
    rcases le_total (D.frac (true,false)) (D.frac (true,true)) with h|h
    · change μ ≤ min _ _+_; rw [min_eq_left h]; linarith
    · change μ ≤ min _ _+_; rw [min_eq_right h]; linarith

lemma count_pos_of_degree {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) (i : D.EvenPiece G) : 0 < D.edgeCount G i := by
  by_contra! hh
  have hz := D.rate_degree G hG hf hs i
  have h0 : D.rate G i=0 := by simp [rate,Nat.eq_zero_of_le_zero hh]
  have hk : i.val ∈ D.members G (D.loc G i.val) := by simp [members]
  have hh' := single_le_sum (f := D.mass G) (fun _ _ => by unfold mass; positivity) hk
  rw [D.sum_member_mass] at hh'
  have hb := D.upper_frac G (by linarith) hG hf hs hn (D.loc G i.val)
  linarith

lemma partition_of_joined {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) (hj : ∀ b, D.Joined G (true,b)) :
    PartitionData (D.label G) (D.side G) (D.edgeCount G) G p := by
  refine ⟨D.label_surj G,fun _ _ => D.label_internal G,fun _ _ => D.label_paths G hj,
    fun u v _ => D.label_turn G u v,tags_from_balance G _ _ (fun i => (D.count_both G hf.1 i true).symm),
    D.count_pos_of_degree G hμ hG hf hs hn,D.signed_balance G hf.1,?_⟩
  let k := fun i => (D.edgeCount G i:ℝ)*(size (D.label G) (.inl i))⁻¹
  have he (i) : k i=D.rate G i*(Fintype.card V:ℝ) := by
    dsimp [k,size,rate]; rw [D.fiber_left,div_mul_cancel₀ _ (by positivity),div_eq_mul_inv]
  change ∀ i, _*(∑ j, _*k j)≤_*k i
  simp only [he,← mul_assoc,← sum_mul]
  intro i
  nlinarith only [mul_le_mul_of_nonneg_right (D.normalized_coeff G hμ hG hf hs hn i) (show (0:ℝ)≤Fintype.card V by positivity)]

theorem exists_density_partition {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) :
    ∃ T : CornerColor p, PartitionData (T.label G) (T.side G) (T.edgeCount G) G p := by
  obtain ⟨D⟩ := exists_corner_color G (by linarith : (1/2:ℝ)<μ) hG hf hs hn
  obtain ⟨T,hT⟩ := D.orient_color G (by linarith) hG hf hs
  exact ⟨T,T.partition_of_joined G hμ hG hf hs hn hT⟩

#print axioms exists_density_partition
end Kuramoto.P3.CornerColor
