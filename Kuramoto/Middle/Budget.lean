import Kuramoto.Middle.Auxiliary
import Kuramoto.Middle.HeavyWeights
/-! PROVED. Actual FullSheets budget rows for the middle price families. -/
namespace Kuramoto.Middle.Budget
open Kuramoto.Near Mu0 Bounds Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

lemma frame_loss (P : FullSheets s.θ) (i : Fin 4) (u v : V) :
    1-((frame P i).a u).C ((frame P i).a v) ≤
      (chart (P.u u)-chart (P.u v))^2/2 := by
  change 1-(Real.cos (P.u u)*Real.cos (P.u v)+Real.sin (P.u u)*Real.sin (P.u v)) ≤ _
  rw [chart_cos (P.abs_u u),chart_cos (P.abs_u v),chart_sin,chart_sin]
  exact Auxiliary.half_angle_bound _ _

/-- The L31 unweighted auxiliary credit. -/
theorem auxiliary_one (hd : DegreeGE s m) (P : FullSheets s.θ) (i r : Fin 4) (a : ℝ) :
    avg (fun _ : V => Incident.tilted (frame P i) r a) -
      Auxiliary.auxiliary (frame P i) (fun v => chart (P.u v)) ≤ (frame P i).O := by
  simpa only [one_mul] using Auxiliary.credit (frame P i) hd r a
    (fun v => chart (P.u v)) (fun _ => 1) (frame_loss P i)
    (fun _ => zero_le_one) (by rw [avg_const])

lemma q_bounds (P : FullSheets s.θ) {H : ℝ} (hH : 0 < H) (hz : P.z ≤ H^2) :
    (∀ v, 0 ≤ P.q v/H^2) ∧ avg (fun v => P.q v/H^2) ≤ 1 :=
  Heavy.mean_le_one P hH hz P.q (fun v => ⟨P.q_nonneg v,le_rfl⟩)

/-- The L31 q/H² auxiliary credit. -/
theorem auxiliary_q (hd : DegreeGE s m) (P : FullSheets s.θ) (i r : Fin 4)
    (a : ℝ) {H : ℝ} (hH : 0 < H) (hz : P.z ≤ H^2) :
    avg (fun v => P.q v/H^2*Incident.tilted (frame P i) r a) -
      Auxiliary.auxiliary (frame P i) (fun v => chart (P.u v)) ≤ (frame P i).O := by
  obtain ⟨hr,h1⟩ := q_bounds P hH hz
  exact Auxiliary.credit (frame P i) hd r a (fun v => chart (P.u v))
    (fun v => P.q v/H^2) (frame_loss P i) hr h1

/-- The checked H25 quartic auxiliary credit. -/
theorem auxiliary_h25 (hd : DegreeGE s m) (P : FullSheets s.θ) (i r : Fin 4)
    (a : ℝ) {H : ℝ} (hH : 0 < H) (hz : P.z ≤ H^2) :
    avg (fun v => Heavy.field P true v/H^2*Incident.tilted (frame P i) r a) -
      Auxiliary.auxiliary (frame P i) (fun v => chart (P.u v)) ≤ (frame P i).O := by
  obtain ⟨hr,h1⟩ := Heavy.field_bounds P true hH hz
  exact Auxiliary.credit (frame P i) hd r a (fun v => chart (P.u v))
    (fun v => Heavy.field P true v/H^2) (frame_loss P i) hr h1

/-- The checked H31/H38/H106/CAPS quartics spend the actual incident charge. -/
theorem heavy_incident (hd : DegreeGE s m) (P : FullSheets s.θ) (i r : Fin 4)
    (a ω d : ℝ) (hd0 : 0 ≤ d) (g : V → ℝ)
    {H : ℝ} (hH : 0 < H) (hz : P.z ≤ H^2)
    (hg : avg g+(ω/2+d)*(frame P i).O+d*(frame P i).loss ≤ 0) :
    avg (fun v => g v+d*(Heavy.field P false v/H^2*Incident.tilted (frame P i) r a)) ≤
      -(ω/2)*(frame P i).O := by
  obtain ⟨hr,h1⟩ := Heavy.field_bounds P false hH hz
  exact Incident.with_credit (frame P i) hd r a ω d hd0 g
    (fun v => Heavy.field P false v/H^2) hr h1 hg
end
end Kuramoto.Middle.Budget
