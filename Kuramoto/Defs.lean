import Mathlib

/-!
# Definitions: Kuramoto potential, synchrony, stability, the critical connectivity `muC`

Everything the *statement* of the main theorem depends on is in this file.
See `../STATEMENT.md` for a line-by-line comparison with the paper.
-/

open Finset

namespace Kuramoto

variable {V : Type} [Fintype V]

/-- The potential `V(θ) = ∑_{j<k} A_jk (1 - cos(θ_j - θ_k))` of the paper, Eq. (4), written as half
of the sum over ordered pairs (the graph has no loops, so the two agree). -/
noncomputable def potential (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, if G.Adj u v then 1 - Real.cos (θ u - θ v) else 0

/-- Synchrony: all phases agree modulo `2π`. -/
def IsSync (θ : V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℤ, θ u - θ v = k * (2 * Real.pi)

/-- Right-hand side of the Kuramoto equation, Eq. (1): `∑_k A_jk sin(θ_k - θ_j)`. -/
noncomputable def field (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) (u : V) : ℝ :=
  ∑ v, if G.Adj u v then Real.sin (θ v - θ u) else 0

/-- The quadratic form of the Hessian of the potential, Eq. (5):
`η ↦ ηᵀ H η = ∑_{j<k} A_jk cos(θ_j - θ_k) (η_j - η_k)²`. -/
noncomputable def hessForm (G : SimpleGraph V) [DecidableRel G.Adj] (θ η : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, if G.Adj u v then Real.cos (θ u - θ v) * (η u - η v) ^ 2 else 0

/-- Strictly stable fixed point: the field vanishes and the Hessian is positive definite apart from
the rotation direction `η = const`. -/
def IsStrictlyStable (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) : Prop :=
  (∀ u, field G θ u = 0) ∧ ∀ η : V → ℝ, (∃ u v, η u ≠ η v) → 0 < hessForm G θ η

/-- `G` has connectivity at least `μ`: minimum degree `≥ μ (n - 1)`. -/
def ConnectivityGE (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  μ * ((Fintype.card V : ℝ) - 1) ≤ G.minDegree

/-- `μ` forces synchrony: in every finite simple graph of connectivity at least `μ`, every local
minimum of the potential is sync. -/
def ForcesSync (μ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ConnectivityGE G μ → ∀ θ : V → ℝ, IsLocalMin (potential G) θ → IsSync θ

/-- The critical connectivity: the infimum of the `μ` that force synchrony. -/
noncomputable def muC : ℝ := sInf {μ : ℝ | ForcesSync μ}

end Kuramoto
