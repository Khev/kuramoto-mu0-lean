import Kuramoto.P3.TrappedWeight
open Set
namespace Kuramoto.P3
open CornerColor ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ}

/-- The actual projected horizontal Jacobian stays positive. Its product
with the corrected-energy weight is nondecreasing throughout the interval. -/
def TrappedVolumeGrowth (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj] (τ η : ℝ) : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (e : Module.Basis n ℝ (rigid (D.label G)))
    (θ : V → ℝ) (a : rigid (D.label G)) (T : ℝ), 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ η ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ η) →
    potential G p < potential G (flow G (D.horizontal G θ a) T) →
    let j := fun t => (D.sliceMatrix G e (D.horizontal G θ) a t).det
    let E := D.energyPath G τ (D.horizontal G θ a)
    (∀ t ∈ Icc 0 T, 0 < j t) ∧ MonotoneOn (fun t => j t*(E t)^(-(3/4:ℝ))) (Icc 0 T)

/-- Density-only, finite-time nonlinear weight theorem for a Kuramoto square.
The conclusion uses the spatial derivative of the actual time map. -/
theorem dense_square_weight_theorem (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hsq : IsSquare p) (hn : ¬IsSync p) :
    ∃ D : CornerColor p, ∃ τ > (0:ℝ), ∃ η > (0:ℝ), TrappedVolumeGrowth D G τ η := by
  obtain ⟨D,τ,hτ,s,hs,ρ,hr,hw⟩ := dense_square_network_weight G hμ hG hf hsq hn
  refine ⟨D,τ,hτ,ρ/2,by positivity,?_⟩
  intro n inst1 inst2 e θ a T ht hb hp
  let g := D.horizontal G θ
  let E := D.energyPath G τ (g a)
  let j := fun t => (D.sliceMatrix G e g a t).det
  let f := fun t => j t*(E t)^(-(3/4:ℝ))
  have hseg (t) (h : t ∈ Icc 0 T) (u) (hu : u ∈ Icc 0 t) := hb u ⟨hu.1,hu.2.trans h.2⟩
  have en (t) (h : t ∈ Icc 0 T) : potential G p < potential G (flow G (g a) t) :=
    hp.trans_le (flow_energy_antitone G (g a) h.2)
  have hweight (t) (h : t ∈ Icc 0 T) : 0 < j t ∧ 0 ≤ deriv f t :=
    hw.horizontal_growth D G hs.le hr e θ a h.1 (hseg t h) (en t h)
  have diff (t) (h : t ∈ Icc 0 T) : DifferentiableAt ℝ f t := by
    obtain ⟨S,hS,hSn,_⟩ := hw.horizontal_tangent D G hs.le hr e θ a h.1 (hseg t h)
    have hj := (D.frame G).sliceJac_hasDerivAt e _ _ S (D.sliceMatrix_ode G e g a
      (D.horizontal_derivative G θ a).differentiableAt t S hS)
    obtain ⟨d,hd,_⟩ := hw.pointwise (g a) t S ((hb t h).1.trans (by linarith))
      ((hb t h).2.trans (by linarith)) hSn (en t h)
    have hpos : 0 < E t := by
      apply add_pos_of_pos_of_nonneg (sub_pos.mpr (en t h))
      apply mul_nonneg hτ.le
      unfold EdgeFrame.reg; positivity
    exact (weighted_jacobian_hasDerivAt (α := (3/4:ℝ)) hj hd hpos).differentiableAt
  exact ⟨fun t h => (hweight t h).1,monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t h => (diff t h).continuousAt.continuousWithinAt)
    (fun t h => (diff t (interior_subset h)).differentiableWithinAt) (fun t h => (hweight t (interior_subset h)).2)⟩

#print axioms dense_square_weight_theorem
end Kuramoto.P3
