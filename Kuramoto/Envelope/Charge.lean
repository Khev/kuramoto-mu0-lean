import Kuramoto.Middle.HomogeneousSafe

/-! Opposite and incident charges on the input packet labels. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Mu0

def incidentEdge (i : Fin 5) (j k : Fin 4) : Prop :=
  j.val % 2 ≠ k.val % 2 ∧ (i = 4 ∨ i.val = j.val ∨ i.val = k.val)

instance (i : Fin 5) (j k : Fin 4) : Decidable (incidentEdge i j k) := by
  unfold incidentEdge
  infer_instance

noncomputable section
variable {n r : ℕ} (p : Packet n r)

def packetCharge (l a : Atom) : ℝ :=
  ((p.omega:ℝ) + 2*p.fee)*Bounds.opp l.j a.j +
  (p.fee:ℝ)*(if incidentEdge p.inc l.j a.j then 1-(l.co*a.co+l.si*a.si) else 0)

lemma incident_swap (i : Fin 5) (j k : Fin 4) : incidentEdge i k j ↔ incidentEdge i j k := by
  unfold incidentEdge
  rw [ne_comm]
  tauto

lemma packetCharge_swap (l a : Atom) : packetCharge p a l = packetCharge p l a := by
  have ho : Bounds.opp a.j l.j = Bounds.opp l.j a.j := by
    generalize a.j = j
    generalize l.j = k
    fin_cases j <;> fin_cases k <;> norm_num [Bounds.opp, Fin.sub_def] <;> decide
  simp only [packetCharge,ho,incident_swap p.inc l.j a.j,mul_comm a.co,mul_comm a.si]

lemma chart_loss (l a : Atom) :
    1-(l.co*a.co+l.si*a.si) = (l.x-a.x)^2/(2*chartD l.x*chartD a.x) := by
  have hl := (chartD_pos l.x).ne'
  have ha := (chartD_pos a.x).ne'
  unfold Atom.co Atom.si
  field_simp
  unfold chartC chartD
  ring

end
end Kuramoto.Middle.Homogeneous
