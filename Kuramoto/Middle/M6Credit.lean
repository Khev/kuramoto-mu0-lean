import Kuramoto.Middle.OrderedBudget
import Kuramoto.Middle.Homogeneous
/-! Actual ordered incident credit, retaining the linked charge until integration.
These are generic finite-law rows, not instantiated M6 zone exclusions. -/
namespace Kuramoto.Middle.M6Credit
open Kuramoto.Near Mu0 Bounds Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

def selectedFrame (O : OrderedSheets s.θ) (j : Fin 4) :=
  frame O.sheets (axes O.base O.reflect j)

/-- Any nonnegative multiplier of mean at most one receives the same credit. -/
theorem weighted_credit (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j : Fin 4)
    (theta omega fee : ℝ) (hf : 0 ≤ fee) (g R : V → ℝ)
    (hR : ∀ v, 0 ≤ R v) (hR1 : avg R ≤ 1)
    (h : avg g+(omega/2+fee)*OrderedBudget.opposite O+
      fee*(selectedFrame O j).loss ≤ 0) :
    avg (fun v => g v+fee*(R v*massTilt j theta O.X)) ≤
      -(omega/2)*OrderedBudget.opposite O := by
  have hh := Incident.with_credit (selectedFrame O j) hd (OrderedBudget.edge O j)
    (O.X 3-O.X 0-theta) omega fee hf g R hR hR1
  have hop : (selectedFrame O j).O=OrderedBudget.opposite O := OrderedBudget.frame_opposite O _
  have ht : Incident.tilted (selectedFrame O j) (OrderedBudget.edge O j)
      (O.X 3-O.X 0-theta)=massTilt j theta O.X := OrderedBudget.tilted_eq O j theta
  rw [hop] at hh
  simpa only [ht] using hh h

/-- Spend an actual charged mean against the unweighted tilted deficit. -/
theorem credit (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j : Fin 4)
    (theta omega fee : ℝ) (hf : 0 ≤ fee) (g : V → ℝ)
    (h : avg g+(omega/2+fee)*OrderedBudget.opposite O+
      fee*(selectedFrame O j).loss ≤ 0) :
    avg (fun v => g v+fee*massTilt j theta O.X) ≤
      -(omega/2)*OrderedBudget.opposite O := by
  have hh := Incident.with_credit (selectedFrame O j) hd (OrderedBudget.edge O j)
    (O.X 3-O.X 0-theta) omega fee hf g (fun _ => 1)
    (fun _ => zero_le_one) (by rw [avg_const])
  have hop : (selectedFrame O j).O=OrderedBudget.opposite O :=
    OrderedBudget.frame_opposite O _
  have ht : Incident.tilted (selectedFrame O j) (OrderedBudget.edge O j)
      (O.X 3-O.X 0-theta)=massTilt j theta O.X := OrderedBudget.tilted_eq O j theta
  rw [hop] at hh
  simpa only [ht,one_mul] using hh h

/-- A raw signed sampler keeps the full incident charge in its pair inequality. -/
theorem raw_row (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j i : Fin 4)
    (theta omega fee : ℝ) (hf : 0 ≤ fee) (f : V → Atom)
    (rep : Represents O.sheets i f) (hb : ∀ v, 0 ≤ (f v).r.b)
    (he : ∀ v w, 0 ≤ Kuramoto.Near.envelope (f v) (f w) ∧
      Middle.kern (f v) (f w)+Incident.charge (selectedFrame O j) omega fee v w ≤
        Kuramoto.Near.envelope (f v) (f w)) :
    avg (fun v => price O.sheets i (f v)+fee*massTilt j theta O.X) ≤
      -(omega/2)*OrderedBudget.opposite O := by
  have h := charged_row_bound hd rep hb (Incident.charge (selectedFrame O j) omega fee) he
  rw [Incident.charge_mean] at h
  have hop : (selectedFrame O j).O=OrderedBudget.opposite O := OrderedBudget.frame_opposite O _
  rw [hop] at h
  exact credit hd O j theta omega fee hf _ (by simpa only [add_assoc] using h)

/-- The same credit uses the owner's exact dense Gram row without approximation. -/
theorem homogeneous_row {n r : ℕ} (p : Homogeneous.Packet n r)
    (hc : Homogeneous.checked p=true) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (j i : Fin 4) (theta omega fee : ℝ)
    (hf : 0 ≤ fee) (f : V → Atom) (rep : Represents O.sheets i f)
    (hb : ∀ v, 0 ≤ (f v).r.b)
    (he : ∀ v w, 0 ≤ Homogeneous.envelope p (f v) (f w) ∧
      Homogeneous.kern p (f v) (f w)+Incident.charge (selectedFrame O j) omega fee v w ≤
        Homogeneous.envelope p (f v) (f w)) :
    avg (fun v => price O.sheets i (f v)+fee*massTilt j theta O.X) ≤
      -(omega/2)*OrderedBudget.opposite O := by
  have h := Homogeneous.row_bound p hc hd rep hb
    (Incident.charge (selectedFrame O j) omega fee) he
  rw [Incident.charge_mean] at h
  have hop : (selectedFrame O j).O=OrderedBudget.opposite O := OrderedBudget.frame_opposite O _
  rw [hop] at h
  exact credit hd O j theta omega fee hf _ (by simpa only [add_assoc] using h)
end
end Kuramoto.Middle.M6Credit
