import Kuramoto.P3.ProjectedGrowth

/-! PROVED. Every translate of the horizontal space has null intersection
with the convergent trap. Translation invariance then gives ambient nullity. -/
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ}
    (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

lemma null_of_horizontal_null {s : Set (V → ℝ)} (hm : MeasurableSet s)
    (hn : ∀ θ, volume (D.horizontal G θ ⁻¹' s) = 0) : volume s=0 := by
  let F := fun z : (V → ℝ) × rigid (D.label G) => D.horizontal G z.1 z.2
  have hF : Continuous F := continuous_fst.add ((D.liftRigid G).continuous.comp continuous_snd)
  have hs : MeasurableSet (F ⁻¹' s) := hF.measurable hm
  have hz : (volume.prod volume) (F ⁻¹' s)=0 := by
    rw [Measure.prod_apply hs]
    change (∫⁻ θ, volume (D.horizontal G θ ⁻¹' s))=0
    simp only [hn,lintegral_zero]
  rw [Measure.prod_apply_symm hs] at hz
  change (∫⁻ a, volume ((fun θ => θ+D.liftRigid G a) ⁻¹' s))=0 at hz
  simp_rw [measure_preimage_add_right,lintegral_const] at hz
  have hpos : 0 < volume (univ : Set (rigid (D.label G))) :=
    (measure_ball_pos volume (0 : rigid (D.label G)) zero_lt_one).trans_le (measure_mono (subset_univ _))
  exact (mul_eq_zero.mp hz).resolve_right hpos.ne'

lemma initial_projection_null : volume {θ | D.rigidPath G θ 0=0}=0 := by
  let := D.rigid_nontrivial G
  apply D.null_of_horizontal_null G (measurableSet_eq_fun
    (D.rigid_continuous G 0).measurable measurable_const)
  intro θ
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  change D.rigidPath G (D.horizontal G θ a) 0=0 at ha
  change D.rigidPath G (D.horizontal G θ b) 0=0 at hb
  rw [(D.horizontal_start G θ a).1] at ha
  rw [(D.horizontal_start G θ b).1] at hb
  exact add_left_cancel (ha.trans hb.symm)

theorem LocalNetworkWeight.slice_null {τ s ρ : ℝ} (hw : D.LocalNetworkWeight G τ s ρ)
    (hτ : 0 < τ) (hs : 0 < s) (hr : 0 < ρ)
    {R : ℝ} (hR : 0 < R) (hfin : (∫⁻ x in ball (0 : rigid (D.label G)) R,
      singular (τ*(D.frame G).reg x)) < ∞)
    (θ : V → ℝ) : volume (D.horizontal G θ ⁻¹' D.localSquareSet G (ρ/2)) = 0 := by
  let := D.rigid_nontrivial G
  let g := D.horizontal G θ
  let f := fun (n : ℕ) a => D.rigidPath G (g a) (n:ℝ)
  have hcont : Continuous g := continuous_const.add (D.liftRigid G).continuous
  have hme := hcont.measurable (D.localSquareSet_measurable G (ρ/2))
  have hdiff (n) : Differentiable ℝ (f n) := fun a =>
    (shifted_derivative (p := p) G (D.cRow G) g (D.horizontal_derivative G θ a) n).differentiableAt
  have hball (a) (ha : g a ∈ D.localSquareSet G (ρ/2)) (n : ℕ) t (ht : t ∈ Icc (0:ℝ) n) :
      ‖D.rigidPath G (g a) t‖ ≤ ρ ∧ ‖D.stiffPath G (g a) t‖ ≤ ρ :=
    ⟨(ha.1 t ht.1).1.trans (by linarith),(ha.1 t ht.1).2.trans (by linarith)⟩
  refine projected_null volume (w := fun x => singular (τ*(D.frame G).reg x))
    hR hfin hme f (fun a => D.energyPath G τ (g a) 0)
    ((D.energy_measurable G τ 0).comp hcont.measurable) hdiff ?_ (fun a ha => ha.2.2) ?_
  · intro n a ha b hb he
    exact hw.projection_inj D G hs θ n (by positivity) (hball a ha n) (hball b hb n) he
  · intro n a ha
    exact TrappedVolumeGrowth.jacobian_bound D G (hw.volume_growth D G hτ hs hr) hτ θ a n (by positivity)
      (fun t h => ha.1 t h.1) (ha.2.1 n)

/-- A single partition supplies the integrable majorant, the Jacobian
comparison and the injectivity, all on the same horizontal space. -/
lemma localSquareSet_null (hf : IsFlat G p) (hs : IsSquare p)
    (d : PartitionData (D.label G) (D.side G) (D.edgeCount G) G p) :
    ∃ η > (0:ℝ), volume (D.localSquareSet G η)=0 := by
  obtain ⟨τ,hτ,s,hs',ρ,hr,hw⟩ := D.partition_weight G hf hs d
  obtain ⟨R,hR,hfin⟩ := D.singular_reg_integral G hf hs d hτ
  exact ⟨ρ/2,half_pos hr,D.null_of_horizontal_null G (D.localSquareSet_measurable G _)
    (hw.slice_null D G hτ hs' hr hR hfin)⟩

#print axioms localSquareSet_null
end Kuramoto.P3.CornerColor
