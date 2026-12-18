import Kuramoto.P3.SliceNull
import Kuramoto.P3.Assembly

/-! PROVED. A single trap handles all constant translates of a target.
The energy is strictly greater than its limiting value at every finite
time unless the initial state is already the endpoint. -/
open MeasureTheory Metric Filter Set Finset
open scoped RealInnerProductSpace Topology
namespace Kuramoto.P3
open ComponentChart
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {p : V → ℝ}

lemma strict_limit_potential {θ q : V → ℝ} (hlim : Tendsto (flow G θ) atTop (𝓝 q))
    (hne : θ≠q) (t : ℝ) : potential G q < potential G (flow G θ t) := by
  have hE : Tendsto (fun u => potential G (flow G θ u)) atTop (𝓝 (potential G q)) :=
    (square_potential_continuous G).continuousAt.tendsto.comp hlim
  have hle := (flow_energy_antitone G θ).le_of_tendsto hE
  apply lt_of_le_of_ne (hle t)
  intro he
  have hmin : IsLocalMin (fun u => potential G (flow G θ u)) t :=
    Eventually.of_forall fun u => he.ge.trans (hle u)
  have hd := hmin.hasDerivAt_eq_zero (flow_energy_hasDerivAt G θ t)
  have hsum : ∑ i, (field G (flow G θ t) i)^2=0 := neg_eq_zero.mp hd
  have heq : IsEquilibrium G (flow G θ t) := by
    intro i
    simpa using (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (field G (flow G θ t) i))).mp
      hsum i (mem_univ i)
  have hc (u : ℝ) : flow G θ u=flow G θ t := by
    have h := flow_equilibrium G heq (u-t)
    rwa [← flow_add,sub_add_cancel] at h
  have hθ : θ=flow G θ t := by simpa only [flow_zero] using hc 0
  have hq : q=flow G θ t := tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := flow G θ t)).congr (fun u => (hc u).symm))
  exact hne (hθ.trans hq.symm)

namespace CornerColor
variable [Nonempty V] (D : CornerColor p)

lemma offset_zero {q : V → ℝ} {c : ℝ} (hq : ∀ i, q i-p i=c) :
    projectShift (D.cRow G) p q=0 ∧ projectShift (D.wRow G) p q=0 := by
  constructor
  · apply ext_inner_right ℝ; intro x
    rw [projectShift,sum_inner,inner_zero_left]
    simp only [real_inner_smul_left,cRow,c_eval_self,hq,← mul_sum,x.property.1,mul_zero]
  · apply ext_inner_right ℝ; intro x
    rw [projectShift,sum_inner,inner_zero_left]
    have hsum : ∑ i,x.val i=0 := by
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := D.label G) (fun _ _ => mem_univ _)]
      exact sum_eq_zero (fun j _ => x.property j)
    simp only [real_inner_smul_left,wRow,w_eval,hq,← mul_sum,hsum,mul_zero]

lemma enter_localSquareSet {θ q : V → ℝ} {c : ℝ} (hq : ∀ i, q i-p i=c)
    (hlim : Tendsto (flow G θ) atTop (𝓝 q)) (hne : θ≠q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, flow G θ N ∈ D.localSquareSet G η := by
  have he : potential G q=potential G p := by
    have he' (i j) : q i-q j=p i-p j := by linarith only [hq i,hq j]
    simp only [potential,he']
  have hx : Tendsto (D.rigidPath G θ) atTop (𝓝 0) := by
    rw [← (D.offset_zero G hq).1]
    unfold rigidPath; simp only [projectShift_eq]
    exact (rowProjection (D.cRow G)).continuous.continuousAt.tendsto.comp (hlim.sub_const p)
  have hz : Tendsto (D.stiffPath G θ) atTop (𝓝 0) := by
    rw [← (D.offset_zero G hq).2]
    unfold stiffPath; simp only [projectShift_eq]
    exact (rowProjection (D.wRow G)).continuous.continuousAt.tendsto.comp (hlim.sub_const p)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hx.eventually (ball_mem_nhds _ hη)).and (hz.eventually (ball_mem_nhds _ hη)))
  obtain ⟨N,hN⟩ := exists_nat_ge T
  refine ⟨N,?_,?_,?_⟩
  · intro t ht
    have h := hT (t+N) (by linarith)
    simp only [dist_zero_right,rigidPath,stiffPath,flow_add] at h
    exact ⟨h.1.le,h.2.le⟩
  · intro n
    rw [← he,← flow_add]; exact strict_limit_potential G hlim hne _
  · have hh := hx.comp (tendsto_atTop_add_const_right (atTop : Filter ℕ)
      (N:ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,rigidPath,flow_add] using hh

end CornerColor

/-- One integer phase-difference pattern, with the entire common-phase line. -/
def offsetBasin (p : V → ℝ) : Set (V → ℝ) :=
  {θ | ∃ q : V → ℝ, (∃ c : ℝ, ∀ i, q i-p i=c) ∧ Tendsto (flow G θ) atTop (𝓝 q)}

theorem offsetBasin_null [Nonempty V] [LinearOrder V] {μ : ℝ}
    (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) :
    volume (offsetBasin G p)=0 := by
  obtain ⟨D,d⟩ := CornerColor.exists_density_partition G hμ hG hf hs hn
  obtain ⟨η,hη,hz⟩ := D.localSquareSet_null G hf hs d
  have hpre : volume (⋃ n : ℕ, (fun θ => flow G θ n) ⁻¹' D.localSquareSet G η)=0 :=
    measure_iUnion_null fun n => flow_preimage_null G n hz
  apply measure_mono_null _ (measure_union_null (D.initial_projection_null G) hpre)
  rintro θ ⟨q,⟨c,hq⟩,hlim⟩
  by_cases he : θ=q
  · left; subst θ; simpa only [mem_ofPred_eq,CornerColor.rigidPath,flow_zero] using (D.offset_zero G hq).1
  · right; exact mem_iUnion.mpr (D.enter_localSquareSet G hq hlim he hη)

#print axioms offsetBasin_null
end Kuramoto.P3
