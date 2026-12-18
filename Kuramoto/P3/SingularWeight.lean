import Kuramoto.P3.SingularRigid

/-! PROVED. The exact singular majorant at a dense graph square, including
the split cases. No exceptional set is removed in the comparisons. -/
open MeasureTheory Metric Filter Set Finset
open scoped RealInnerProductSpace ENNReal Topology
namespace Kuramoto.P3
open ComponentChart
variable {V : Type} [Fintype V] [LinearOrder V] {p : V → ℝ}
    {G : SimpleGraph V} [DecidableRel G.Adj]

lemma SquareWeightData.abs_bound {I X Z : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {C : V → X} {W : V → Z} {A : SquarePieces I X} (data : SquareWeightData G p C W A)
    (hf : IsFlat G p) (hsq : IsSquare p) :
    ∃ K > (0:ℝ), ∃ R > (0:ℝ), ∀ x, ‖x‖ ≤ R →
      |A.profile.val x| ≤ K*(graphFrame G p C W).reg x := by
  have hm (i) : 1 ≤ A.profile.mass i := by
    change 1 ≤ (A.count i : ℝ); exact_mod_cast data.count_pos i
  have hk (i) : 0 < A.profile.rate i := mul_pos (zero_lt_one.trans_le (hm i)) (data.inv_pos i)
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset I) A.profile.rate univ_nonempty
  obtain ⟨M,hM,hlin⟩ := A.profile.coordinate_bound hm data.separates
  have hsign (i) : |A.profile.sign i| ≤ 1 := by
    cases h : A.positive i <;> simp [SquarePieces.profile,SquarePieces.sign,h]
  have hcoeff (i) : A.profile.sign i*A.profile.imbalance 0 ≤ (13/9)*A.profile.rate i := by
    simpa [SquarePieces.profile,RigidProfile.imbalance] using data.coeff i
  obtain ⟨K,R,hR,hbound⟩ := A.profile.local_rigid_bounds (hk i) (fun j => hi j (mem_univ j))
    hM hlin hsign (fun j => zero_le_one.trans (hm j)) data.invB_pos data.invD_pos hcoeff
  refine ⟨max K 1,zero_lt_one.trans_le (le_max_right ..),R,hR,fun x hx => ?_⟩
  by_cases hz : x=0
  · simp [hz,RigidProfile.val,RigidProfile.b,EdgeFrame.reg]
  have hneg := (hbound (-x) (by simpa using hx)).1
  rw [(A.profile.reflected x).1,(A.profile.reflected x).2,norm_neg] at hneg
  have hs := A.sqGrad_profile data.census (graphFrame_square_rows G p C W hf hsq data.internal)
    data.balance data.metric x
  rw [EdgeFrame.reg,hs,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr hz)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left K 1) (show 0 ≤ A.profile.sqGrad x by
    rw [← hs]; positivity))
  rcases le_total 0 (A.profile.val x) with h|h
  · rw [abs_of_nonneg h]; exact (hbound x hx).1
  · rw [abs_of_nonpos h]; exact hneg

namespace CornerColor
variable [Nonempty V] (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nonempty V] [LinearOrder V] in
lemma side_exists (b : Bool) : ∃ i, D.side G i=b := by
  obtain ⟨c,h⟩ := D.loc_onto G (false,b)
  exact ⟨⟨c,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩

theorem singular_reg_integral (hf : IsFlat G p) (hs : IsSquare p)
    (d : PartitionData (D.label G) (D.side G) (D.edgeCount G) G p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r > (0:ℝ), (∫⁻ x in ball (0 : rigid (D.label G)) r,
      singular (τ*(D.frame G).reg x)) < ∞ := by
  let A := pieces (D.label G) d.onto (D.side G) (D.edgeCount G)
  have data : SquareWeightData G p (D.cRow G) (D.wRow G) A := data_from_partition _ _ _ G p d
  obtain ⟨K,hK,R,hR,hb⟩ := data.abs_bound hf hs
  obtain ⟨i,hi⟩ := D.side_exists G true
  obtain ⟨j,hj⟩ := D.side_exists G false
  have hp : A.profile.sign i=1 := by simp [A,pieces,SquarePieces.profile,SquarePieces.sign,hi]
  have hn : A.profile.sign j= -1 := by simp [A,pieces,SquarePieces.profile,SquarePieces.sign,hj]
  have hm (k) : 0 < A.profile.mass k := by
    change 0 < (D.edgeCount G k : ℝ); exact_mod_cast d.positive k
  obtain ⟨r,hr,hf'⟩ := A.profile.singular_integral (directions _ _ _ _) volume hm hp hn
  refine ⟨min R r,lt_min hR hr,?_⟩
  let c := τ/K
  have hc : 0 < c := div_pos hτ hK
  calc
    _ ≤ ∫⁻ x in ball (0 : rigid (D.label G)) (min R r), singular c * singular (A.profile.val x) := by
      apply setLIntegral_mono' measurableSet_ball
      intro x hx
      rw [← singular_mul]
      apply singular_anti
      have hx' : ‖x‖ < min R r := by simpa using hx
      rw [abs_mul,abs_of_pos hc]
      apply le_trans (mul_le_mul_of_nonneg_left (hb x (hx'.le.trans (min_le_left ..))) hc.le)
      rw [← mul_assoc,show c*K=τ from div_mul_cancel₀ _ hK.ne']
      exact le_abs_self _
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ (singular_finite hc.ne').ne]
      exact ENNReal.mul_lt_top (singular_finite hc.ne')
        ((lintegral_mono_set (ball_subset_ball (min_le_right R r))).trans_lt hf')

end CornerColor
end Kuramoto.P3
