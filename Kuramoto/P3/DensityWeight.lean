import Kuramoto.P3.DensityPartition
import Kuramoto.P3.StiffSlice

/-! The density-only network weight. The coloring, component labels, linear
chart and every analytic estimate are constructed in the proof. -/
open Finset Set
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ}
    (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def cRow (v : V) := crow (D.label G) (D.label_surj G) (D.label G v)
noncomputable def wRow (v : V) := wrow (D.label G) v
noncomputable def frame := graphFrame G p (D.cRow G) (D.wRow G)
noncomputable def rigidPath (θ : V → ℝ) (t : ℝ) := projectShift (D.cRow G) p (flow G θ t)
noncomputable def stiffPath (θ : V → ℝ) (t : ℝ) := projectShift (D.wRow G) p (flow G θ t)
noncomputable def energyPath (τ : ℝ) (θ : V → ℝ) (t : ℝ) :=
  potential G (flow G θ t)-potential G p+τ*(D.frame G).reg (D.rigidPath G θ t)

lemma chart_ode (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (D.rigidPath G θ) (-(D.frame G).gx (D.rigidPath G θ t) (D.stiffPath G θ t)) t ∧
    HasDerivAt (D.stiffPath G θ) (-(D.frame G).gz (D.rigidPath G θ t) (D.stiffPath G θ t)) t := by
  have he : field G (phaseInChart p (D.cRow G) (D.wRow G) (D.rigidPath G θ t) (D.stiffPath G θ t))=field G (flow G θ t) := by
    funext i
    have hdiff (u v : V) := reconstruct (D.label G) (D.label_surj G) p (flow G θ t) u v
    change ∀ (u v : V), phaseInChart p (D.cRow G) (D.wRow G) (D.rigidPath G θ t) (D.stiffPath G θ t) u-
      phaseInChart p (D.cRow G) (D.wRow G) (D.rigidPath G θ t) (D.stiffPath G θ t) v=flow G θ t u-flow G θ t v at hdiff
    simp only [field,hdiff]
  unfold frame
  rw [graphFrame_gx,graphFrame_gz,neg_neg,neg_neg,he]
  exact ⟨projectShift_flow_derivative G p (D.cRow G) θ t,projectShift_flow_derivative G p (D.wRow G) θ t⟩

/-- All three assertions use the same corrected energy, slope and ball. -/
structure LocalNetworkWeight (τ s ρ : ℝ) : Prop where
  pointwise (θ : V → ℝ) (t : ℝ) (S : rigid (D.label G) →L[ℝ] stiff (D.label G)) :
    ‖D.rigidPath G θ t‖ ≤ ρ → ‖D.stiffPath G θ t‖ ≤ ρ → ‖S‖ ≤ s →
    potential G p < potential G (flow G θ t) →
    ∃ d, HasDerivAt (D.energyPath G τ θ) d t ∧
      0 ≤ D.energyPath G τ θ t*(D.frame G).logJacRate (D.rigidPath G θ t) (D.stiffPath G θ t) S-(3/4:ℝ)*d
  determinant {n : Type} [Fintype n] [DecidableEq n] (e : Module.Basis n ℝ (rigid (D.label G)))
    (θ : V → ℝ) (t : ℝ) (S : rigid (D.label G) →L[ℝ] stiff (D.label G)) (A : ℝ → Matrix n n ℝ) :
    ‖D.rigidPath G θ t‖ ≤ ρ → ‖D.stiffPath G θ t‖ ≤ ρ → ‖S‖ ≤ s →
    potential G p < potential G (flow G θ t) → 0 ≤ (A t).det →
    HasDerivAt A (LinearMap.toMatrix e e ((D.frame G).sliceDerivative (D.rigidPath G θ t) (D.stiffPath G θ t) S).toLinearMap*A t) t →
    0 ≤ deriv (fun u => (A u).det*(D.energyPath G τ θ u)^(-(3/4:ℝ))) t
  trapped (θ ψ : V → ℝ) (T : ℝ) : 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖D.rigidPath G θ t‖ ≤ ρ ∧ ‖D.rigidPath G ψ t‖ ≤ ρ ∧
      ‖D.stiffPath G θ t‖ ≤ ρ ∧ ‖D.stiffPath G ψ t‖ ≤ ρ) →
    ‖D.stiffPath G θ 0-D.stiffPath G ψ 0‖ ≤ s*‖D.rigidPath G θ 0-D.rigidPath G ψ 0‖ →
    ‖D.stiffPath G θ T-D.stiffPath G ψ T‖ ≤ s*‖D.rigidPath G θ T-D.rigidPath G ψ T‖

end CornerColor
open ComponentChart CornerColor
/-- Every dense nonsynchronous flat square of the actual finite Kuramoto
network has a nondecreasing local weight with exponent three quarters. -/
theorem dense_square_network_weight {V : Type} [Fintype V] [Nonempty V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : V → ℝ} {μ : ℝ}
    (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hsq : IsSquare p) (hn : ¬IsSync p) :
    ∃ D : CornerColor p, ∃ τ > (0:ℝ), ∃ s > (0:ℝ), ∃ ρ > (0:ℝ), D.LocalNetworkWeight G τ s ρ := by
  obtain ⟨D,hpart⟩ := exists_density_partition G hμ hG hf hsq hn
  have data := data_from_partition _ _ _ G p hpart
  obtain ⟨τ,hτ,R,hR,hweight⟩ := square_network_weight G p _ _ _ hf hsq data
  let s := min τ 1
  have hs : 0 < s := lt_min hτ zero_lt_one
  obtain ⟨lam,hlam,hgap⟩ := stiff_gap (D.frame G) (graphFrame_stiff_pos G p _ _ hf hsq data.kernel)
  obtain ⟨R',hR',hcone⟩ := (D.frame G).trapped_slice_cone
    (graphFrame_rows G p _ _ data.rowC data.rowW) (graphFrame_square_rows G p _ _ hf hsq data.internal)
    hlam hs (min_le_right ..) hgap
  refine ⟨D,τ,hτ,s,hs,min R R',lt_min hR hR',?_,?_,?_⟩
  · intro θ t S hx hz hS hp
    exact hweight θ t S (hx.trans (min_le_left ..)) (hz.trans (min_le_left ..)) (hS.trans (min_le_left ..)) hp
  · intro n inst1 inst2 e θ t S A hx hz hS hp hj hA
    obtain ⟨d,hd,hgain⟩ := hweight θ t S (hx.trans (min_le_left ..)) (hz.trans (min_le_left ..)) (hS.trans (min_le_left ..)) hp
    have hdet := (D.frame G).sliceJac_hasDerivAt e _ _ S hA
    apply weighted_jacobian_deriv_nonneg hdet hd _ hj hgain
    apply add_pos_of_pos_of_nonneg (sub_pos.mpr hp)
    apply mul_nonneg hτ.le
    unfold EdgeFrame.reg; positivity
  · intro θ ψ T ht hb hi
    apply hcone _ _ _ _ T ht _ _ hi
    · intro t h; obtain ⟨h1,h2,h3,h4⟩ := hb t h
      exact ⟨h1.trans (min_le_right ..),h2.trans (min_le_right ..),h3.trans (min_le_right ..),h4.trans (min_le_right ..)⟩
    · intro t _; exact ⟨(D.chart_ode G θ t).1,(D.chart_ode G ψ t).1,(D.chart_ode G θ t).2,(D.chart_ode G ψ t).2⟩

#print axioms dense_square_network_weight
end Kuramoto.P3
