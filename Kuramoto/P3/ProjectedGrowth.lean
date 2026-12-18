import Kuramoto.P3.PartitionGrowth
import Kuramoto.P3.VanishingSlices

/-! PROVED. Change-of-variables bound for the actual projected time map. -/
open MeasureTheory Metric Filter Set Finset
open scoped ENNReal Topology
namespace Kuramoto.P3
open ComponentChart CornerColor
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ}
    (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

lemma CornerColor.reg_nonneg (x) : 0 ≤ (D.frame G).reg x := by
  unfold EdgeFrame.reg; positivity

lemma TrappedVolumeGrowth.jacobian_bound {τ η : ℝ} (hg : TrappedVolumeGrowth D G τ η)
    (hτ : 0 < τ) (θ : V → ℝ) (a : rigid (D.label G)) (T : ℝ) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ η ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ η)
    (hp : potential G p < potential G (flow G (D.horizontal G θ a) T)) :
    let f := fun b => D.rigidPath G (D.horizontal G θ b) T
    singular (D.energyPath G τ (D.horizontal G θ a) 0) ≤
      ENNReal.ofReal |(fderiv ℝ f a).det| * singular (τ*(D.frame G).reg (f a)) := by
  let e := Module.finBasis ℝ (rigid (D.label G))
  let g := D.horizontal G θ
  let E := D.energyPath G τ (g a)
  let j := fun t => (D.sliceMatrix G e g a t).det
  let f := fun b => D.rigidPath G (g b) T
  have hj0 : j 0=1 := by
    have hh : (fun b => D.rigidPath G (g b) 0)=fun b => D.rigidPath G θ 0+b :=
      funext (fun b => (D.horizontal_start G θ b).1)
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) a).const_add (D.rigidPath G θ 0)).fderiv
    simp only [id_eq] at hd
    simp only [j,sliceMatrix,hh]; rw [hd]; simp
  have hjT : (fderiv ℝ f a).det = j T := by
    unfold j sliceMatrix; rw [LinearMap.det_toMatrix]
  obtain ⟨hpos,hmon⟩ := hg e θ a T hT hb hp
  have hgain : j 0 * E 0 ^ (-(3/4:ℝ)) ≤ j T * E T ^ (-(3/4:ℝ)) :=
    hmon (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  rw [hj0,one_mul] at hgain
  have hj : 0 < j T := hpos T (right_mem_Icc.mpr hT)
  have h0 : 0 < E 0 := add_pos_of_pos_of_nonneg
    (sub_pos.mpr (hp.trans_le (flow_energy_antitone G (g a) hT)))
    (mul_nonneg hτ.le (D.reg_nonneg G _))
  have hle : τ*(D.frame G).reg (f a) < E T :=
    lt_add_of_pos_left _ (sub_pos.mpr hp)
  have hnn := mul_nonneg hτ.le (D.reg_nonneg G (f a))
  have h1 : 0 < E T := hnn.trans_lt hle
  change singular (E 0) ≤ ENNReal.ofReal |(fderiv ℝ f a).det| * singular (τ*(D.frame G).reg (f a))
  rw [hjT,abs_of_pos hj]
  apply le_trans _ (mul_le_mul_right (singular_anti (x := τ*(D.frame G).reg (f a))
      (y := E T) (by rw [abs_of_nonneg hnn,abs_of_pos h1]; exact hle.le)) _)
  rw [singular_pos h0,singular_pos h1,← ENNReal.ofReal_mul hj.le]
  exact ENNReal.ofReal_le_ofReal hgain

omit [Nonempty V] [LinearOrder V] in
lemma square_potential_continuous : Continuous (potential G) := by
  unfold potential
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split_ifs <;> fun_prop

namespace CornerColor
omit [LinearOrder V] in
lemma rigid_continuous (t : ℝ) : Continuous (fun θ => D.rigidPath G θ t) := by
  simp only [rigidPath,projectShift_eq]
  exact (rowProjection _).continuous.comp ((flow_time_continuous G t).sub continuous_const)

omit [Nonempty V] [LinearOrder V] in
lemma stiff_continuous (t : ℝ) : Continuous (fun θ => D.stiffPath G θ t) := by
  simp only [stiffPath,projectShift_eq]
  exact (rowProjection _).continuous.comp ((flow_time_continuous G t).sub continuous_const)

lemma energy_measurable (τ : ℝ) (t : ℝ) : Measurable (fun θ => D.energyPath G τ θ t) := by
  have hg : Continuous (fun x => (D.frame G).gx x 0) := by
    unfold EdgeFrame.gx EdgeFrame.angle; fun_prop
  exact (((square_potential_continuous G).comp (flow_time_continuous G t)).measurable.sub
    measurable_const).add (measurable_const.mul
      (((hg.comp (D.rigid_continuous G t)).norm.measurable.pow_const (2:ℕ)).div
        (D.rigid_continuous G t).norm.measurable))

/-- Trap over all real forward times. The area estimate only samples integer times. -/
def localSquareSet (η : ℝ) : Set (V → ℝ) :=
  {θ | (∀ t : ℝ, 0 ≤ t → ‖D.rigidPath G θ t‖ ≤ η ∧ ‖D.stiffPath G θ t‖ ≤ η) ∧
    (∀ n : ℕ, potential G p < potential G (flow G θ (n:ℝ))) ∧
    Tendsto (fun n : ℕ => D.rigidPath G θ (n:ℝ)) atTop (𝓝 0)}

omit [LinearOrder V] in
lemma localSquareSet_measurable (η : ℝ) : MeasurableSet (D.localSquareSet G η) := by
  have hclosed : IsClosed {θ | ∀ t : ℝ, 0 ≤ t →
      ‖D.rigidPath G θ t‖ ≤ η ∧ ‖D.stiffPath G θ t‖ ≤ η} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro ht
    exact (isClosed_le (D.rigid_continuous G t).norm continuous_const).inter
      (isClosed_le (D.stiff_continuous G t).norm continuous_const)
  simp only [localSquareSet, Set.ofPred_and]
  refine hclosed.measurableSet.inter (MeasurableSet.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (isOpen_lt continuous_const
      ((square_potential_continuous G).comp (flow_time_continuous G n))).measurableSet
  · exact measurableSet_tendsto (𝓝 0) (fun n => (D.rigid_continuous G (n:ℝ)).measurable)

end CornerColor
end Kuramoto.P3
