import Kuramoto.Mu0.Charts
import Kuramoto.Mu0.Assembly

/-! PROVED: a concrete graph-to-candidate theorem, with no unresolved front-end
hypothesis. Only region exclusion remains in `Assembly.upper_bound`. -/
namespace Kuramoto.Mu0
variable {V : Type} [Fintype V]

/-- Data consumed by the positive-width exclusions. Stability has already
provided torque and the PSD form in `law`; no local minimum is assumed here. -/
structure Candidate (V : Type) [Fintype V] where
  law : Far.St V
  sheets : OrderedSheets law.θ
  high_degree : DegreeGE law mu0
  positive_width : 0 < sheets.sheets.width

lemma graph_connected [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) : G.Connected := by
  refine ⟨fun u v => ?_⟩
  rcases P2.dense_short_path G half_lt_mu0 hG u v with rfl | h | ⟨w, huw, hwv⟩
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable
  · exact huw.reachable.trans hwv.reachable

/-- Every nonsynchronous local minimum produces a full-sheet candidate.
D4=0 is discharged with genuine local minimality before the PSD law is used. -/
theorem graph_frontend [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hns : ¬ IsSync θ) :
    ∃ c : Candidate V, c.law.θ = θ ∧
      c.law.A = (Far.stOf G θ hθ).A ∧
      D4 θ = 16*c.sheets.sheets.width^2-64*c.sheets.sheets.width^4 := by
  have hpos : 0 < D4 θ := by
    have hb := P2.D4_bounds θ
    have hn : D4 θ ≠ 0 := fun hz =>
      hns (P2.sync_of_D4_zero G half_lt_mu0 hG θ hθ hz)
    exact lt_of_le_of_ne hb.1 (Ne.symm hn)
  let s := Far.stOf G θ hθ
  obtain ⟨O⟩ := orderedSheets_exists s.θ
  let c : Candidate V := ⟨s, O, fun i => (graph_degree_gt G hG θ hθ i).le,
    O.sheets.width_pos hpos⟩
  refine ⟨c, rfl, rfl, ?_⟩
  exact O.sheets.defect_width

end Kuramoto.Mu0
