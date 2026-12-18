import Kuramoto.Defs
import Kuramoto.Far.Band

/-! # Paper 3: statements, without additional axioms
The only proposed external theorem is `Lojasiewicz1963`, a proposition which must
be passed as an explicit hypothesis. No convergence theorem is asserted here.
-/
open Filter MeasureTheory
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V]

/-- Augmented minimum degree; the division-free form also makes sense for n=0. -/
def AugmentedConnectivityGE (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  μ * Fintype.card V ≤ (G.minDegree : ℝ) + 1

def IsEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) : Prop :=
  ∀ u, field G p u = 0

/-- A flat equilibrium, not necessarily a local minimum. -/
def IsFlat (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) : Prop :=
  IsEquilibrium G p ∧ ∀ η, 0 ≤ hessForm G p η

def IsOrdinarySaddle (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) : Prop :=
  IsEquilibrium G p ∧ ∃ η, hessForm G p η < 0

def IsSquare (p : V → ℝ) : Prop := D4 p = 0

def IsTrajectory (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ → V → ℝ) : Prop :=
  ∀ t, HasDerivAt γ (field G (γ t)) t

/-- NAMED HYPOTHESIS: Łojasiewicz's analytic gradient inequality (1963),
specialized to the Kuramoto potential. It is a Prop, not a declared axiom. -/
def Lojasiewicz1963 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ p, IsEquilibrium G p → ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ α : ℝ,
    0 < α ∧ α < 1 ∧ ∀ θ : V → ℝ, dist θ p < r →
      c * |potential G θ - potential G p| ^ α ≤ Real.sqrt (∑ u, (field G θ u) ^ 2)

/-- Almost global synchrony, expressed on real phase lifts with Lebesgue measure. -/
def AlmostGlobalSync (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : (V → ℝ) → ℝ → V → ℝ) : Prop :=
  ∀ᵐ θ ∂volume, ∃ p, IsEquilibrium G p ∧ IsSync p ∧ Tendsto (Φ θ) atTop (𝓝 p)

lemma augmented_of_connectivity (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : μ ≤ 1) (h : ConnectivityGE G μ) : AugmentedConnectivityGE G μ := by
  unfold ConnectivityGE at h
  unfold AugmentedConnectivityGE
  nlinarith

lemma equilibrium_flat_or_ordinary (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (h : IsEquilibrium G p) : IsFlat G p ∨ IsOrdinarySaddle G p := by
  by_cases hpos : ∀ η, 0 ≤ hessForm G p η
  · exact Or.inl ⟨h, hpos⟩
  · push Not at hpos
    exact Or.inr ⟨h, hpos⟩
end Kuramoto.P3
