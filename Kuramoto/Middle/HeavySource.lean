import Kuramoto.Middle.ChargedGeometry
import Kuramoto.Middle.HeavyRecipe
namespace Kuramoto.Middle.HeavySource
open Mu0 Kuramoto.Near Homogeneous HeavyChart HeavyRecipe Finset
noncomputable section

def SourceSafe (src : HeavyPrice.Source) : Prop :=
  H25Recipe.SourceSafe src ∧
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ) (t : Fin 4) (r : Bool) (j : Fin 4),
    (src.inc=4 ∨ src.inc=(axes t r j).val) →
    ∀ (theta H : ℝ), 0<H → O.sheets.z ≤ H^2 →
    avg (fun v => sourceCost src O t r v+
      (src.fee:ℝ)*(multiplier O v/H^2*massTilt j theta O.X))+
      (src.omega:ℝ)/2*OrderedBudget.opposite O  ≤  0

lemma packetCharge_lower {n r} (p : Packet n r) (hf : (0:ℝ) ≤ p.fee) (l a : Atom) :
    (p.omega:ℝ)*Bounds.opp l.j a.j ≤ packetCharge p l a := by
  have ho : 0 ≤ Bounds.opp l.j a.j := by unfold Bounds.opp; split <;> norm_num
  have hl : 0 ≤ 1-(l.co*a.co+l.si*a.si) := by
    rw [chart_loss]
    exact div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (chartD_pos _).le) (chartD_pos _).le)
  have he : 0 ≤ (if incidentEdge p.inc l.j a.j then 1-(l.co*a.co+l.si*a.si) else 0) := by
    split
    · exact hl
    · exact le_rfl
  have h1 := mul_nonneg hf ho
  have h2 := mul_nonneg hf he
  unfold packetCharge
  linarith only [h1,h2]

theorem source_safe {n r} (p : Packet n r) (hc : checked p=true)
    (hl : layoutCheck p.pieces=true) (he : EnvelopeChecks p (packetCharge p)) :
    SourceSafe (HeavyPrice.source p) := by
  have hf : (0:ℝ) ≤ p.fee := by
    have h := hc
    simp only [checked,Bool.and_eq_true] at h
    exact_mod_cast (of_decide_eq_true h.1.2).2.2.1
  constructor
  · apply H25Recipe.source_safe p hc hl
    intro l hl a ha u hu v hv
    have h := he l hl a ha u hu v hv
    exact ⟨h.1,by linarith only [h.2,packetCharge_lower p hf (atom p l u) (atom p a v)]⟩
  intro V _ _ s hd O t b j hi theta H hH hz
  let c := coordinate O
  let q (v : V) := H25Recipe.selected (HeavyPrice.source p) t b (O.label v) (c v).neg (c v).k
  have lay (v) := layout p.pieces hl (axes t b (O.label v)) ((c v).neg ^^ b) (c v).k (c v).u
  have hx (v) : (q v).x (c v).u=(Cone.sign b:ℝ)*chart (O.offset v) := by
    change (piece p.pieces (axes t b (O.label v)) ((c v).neg ^^ b) (c v).k).x (c v).u=_
    rw [(lay v).2.2]
    have h := (c v).eq
    rw [Bool.xor_comm,signed_signed,← h]
    cases b <;> simp [signed,Cone.sign]
  have hh := ChargedTransport.sampled_bound p hc he hd O t b q (fun v => (c v).u)
    (fun v => (lay v).1) (fun v => (c v).unit) (fun v => (lay v).2.1) hx
    (Incident.charge (Bounds.frame O.sheets (axes O.base O.reflect j)) p.omega p.fee)
    (ChargedGeometry.charge_ge p hf O t j b (fun v => atom p (q v) (c v).u)
      (fun v => (lay v).2.1) hx (by
        rcases hi with h|h
        · left; apply Fin.ext; simpa [HeavyPrice.source] using h
        · exact Or.inr h))
  have hx2 (v) : (q v).x (c v).u^2=chart (O.offset v)^2 := by rw [hx]; cases b <;> simp [Cone.sign]
  simp_rw [hx2] at hh
  rw [Incident.charge_mean,OrderedBudget.frame_opposite] at hh
  have credit := Incident.with_credit (Bounds.frame O.sheets (axes O.base O.reflect j)) hd
    (OrderedBudget.edge O j) (O.X 3-O.X 0-theta) p.omega p.fee hf
    (sourceCost (HeavyPrice.source p) O t b) (fun v => multiplier O v/H^2)
    (multiplier_bounds O H hH hz).1 (multiplier_bounds O H hH hz).2
  rw [OrderedBudget.frame_opposite,OrderedBudget.tilted_eq] at credit
  have hh0 : avg (sourceCost (HeavyPrice.source p) O t b)+
      ((p.omega:ℝ)/2+p.fee)*OrderedBudget.opposite O+
      (p.fee:ℝ)*(Bounds.frame O.sheets (axes O.base O.reflect j)).loss ≤ 0 := by
    change avg (sourceCost (HeavyPrice.source p) O t b)+
      (((p.omega:ℝ)/2+p.fee)*OrderedBudget.opposite O+
      (p.fee:ℝ)*(Bounds.frame O.sheets (axes O.base O.reflect j)).loss) ≤ 0 at hh
    simpa only [add_assoc] using hh
  have h := credit hh0
  change avg (fun v => sourceCost (HeavyPrice.source p) O t b v+
    (p.fee:ℝ)*(multiplier O v/H^2*massTilt j theta O.X))+(p.omega:ℝ)/2*OrderedBudget.opposite O ≤ 0
  linarith only [h]
end
end Kuramoto.Middle.HeavySource
