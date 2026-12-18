import Kuramoto.Middle.M6Transport
import Kuramoto.Middle.HeavyChart
/-! Actual source samplers shared by the M6 and L cells.
The selected piece, its angular coordinate, and its prices all come from the
same original homogeneous packet. The envelope premise is one PacketSigns. -/
namespace Kuramoto.Middle.M6Source
open Kuramoto.Near Mu0 Homogeneous HeavyChart Finset
noncomputable section
set_option maxHeartbeats 0
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

def coordinate (O : OrderedSheets s.θ) (v : V) :=
  HeavyChart.choose (chart_bound (O.offset_abs v))

def selected {n r : ℕ} (p : Packet n r) (O : OrderedSheets s.θ)
    (t : Fin 4) (b : Bool) (v : V) : Piece :=
  piece p.pieces (axes t b (O.label v)) ((coordinate O v).neg ^^ b) (coordinate O v).k

def cost {n r : ℕ} (p : Packet n r) (O : OrderedSheets s.θ)
    (t : Fin 4) (b : Bool) (v : V) : ℝ :=
  let q := selected p O t b v
  let u := (coordinate O v).u
  chart (O.offset v)^2*(m*q.b.val u-(∑ j,(q.a (axes t b j)).val u*O.X j)+
    q.d.val u*((p.H:ℝ)^2-O.sheets.z))

variable {n r : ℕ} (p : Packet n r)

lemma sampler (hl : layoutCheck p.pieces=true) (O : OrderedSheets s.θ)
    (t : Fin 4) (b : Bool) :
    (∀ v,selected p O t b v ∈ p.pieces) ∧
    (∀ v,(selected p O t b v).j=axes t b (O.label v)) ∧
    (∀ v,(selected p O t b v).x (coordinate O v).u=(Cone.sign b:ℝ)*chart (O.offset v)) := by
  have lay (v) := layout p.pieces hl (axes t b (O.label v))
    ((coordinate O v).neg ^^ b) (coordinate O v).k (coordinate O v).u
  refine ⟨fun v => (lay v).1,fun v => (lay v).2.1,?_⟩
  intro v
  change (piece p.pieces (axes t b (O.label v)) ((coordinate O v).neg ^^ b)
    (coordinate O v).k).x (coordinate O v).u=_
  rw [(lay v).2.2]
  have h := (coordinate O v).eq
  rw [Bool.xor_comm,signed_signed,← h]
  cases b <;> simp [signed,Cone.sign]

lemma cost_identity (hl : layoutCheck p.pieces=true) (O : OrderedSheets s.θ)
    (t : Fin 4) (b : Bool) (v : V) :
    cost p O t b v =
    (selected p O t b v).x (coordinate O v).u^2*
      (m*(selected p O t b v).b.val (coordinate O v).u-
        (∑ j,((selected p O t b v).a (axes t b j)).val (coordinate O v).u*O.X j)+
        (selected p O t b v).d.val (coordinate O v).u*((p.H:ℝ)^2-O.sheets.z)) := by
  have hx := (sampler p hl O t b).2.2 v
  rw [hx]
  cases b <;> simp [cost,Cone.sign]

lemma charge_opposite (hs : PacketSigns p) (l a : Atom) :
    (p.omega:ℝ)*Bounds.opp l.j a.j≤packetCharge p l a := by
  have hf : (0:ℝ)≤p.fee := by
    have hc := hs.valid
    simp only [checked,Bool.and_eq_true] at hc
    exact_mod_cast (of_decide_eq_true hc.1.2).2.2.1
  have ho : 0≤Bounds.opp l.j a.j := by unfold Bounds.opp; split <;> norm_num
  have hl : 0≤1-(l.co*a.co+l.si*a.si) := by
    rw [chart_loss]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (chartD_pos l.x).le) (chartD_pos a.x).le)
  unfold packetCharge
  split_ifs <;> nlinarith only [mul_nonneg hf ho,mul_nonneg hf hl]

/-- Forgetting an unused nonnegative incident charge preserves the opposite row. -/
theorem oppositeChecks (hs : PacketSigns p) :
    EnvelopeChecks p (fun l a => (p.omega:ℝ)*Bounds.opp l.j a.j) := by
  intro q hq a ha u hu v hv
  have h := Homogeneous.envelopeChecks_of_signs p hs q hq a ha u hu v hv
  have hdom := charge_opposite p hs (atom p q u) (atom p a v)
  exact ⟨h.1,by linarith only [h.2,hdom]⟩

theorem safe (hs : PacketSigns p) (hl : layoutCheck p.pieces=true)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (t : Fin 4) (b : Bool) :
    avg (cost p O t b)+(p.omega:ℝ)/2*OrderedBudget.opposite O≤0 := by
  obtain ⟨hq,hj,hx⟩ := sampler p hl O t b
  have h := HomogeneousTransport.sampled_safe p hs.valid (oppositeChecks p hs) hd O t b
    (selected p O t b) (fun v => (coordinate O v).u) hq (fun v => (coordinate O v).unit) hj hx
  simpa only [← cost_identity p hl O t b] using h

theorem weighted (hs : PacketSigns p) (hl : layoutCheck p.pieces=true)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val) (theta : ℝ)
    (R : V → ℝ) (hR : ∀ v,0≤R v) (hR1 : avg R≤1) :
    avg (fun v => cost p O t b v+(p.fee:ℝ)*(R v*massTilt j theta O.X))≤
      -((p.omega:ℝ)/2)*OrderedBudget.opposite O := by
  obtain ⟨hq,hj,hx⟩ := sampler p hl O t b
  have h := M6Transport.credited p hs hd O j t b hi
    (selected p O t b) (fun v => (coordinate O v).u) hq (fun v => (coordinate O v).unit) hj hx
    theta R hR hR1
  simpa only [← cost_identity p hl O t b] using h

theorem unweighted (hs : PacketSigns p) (hl : layoutCheck p.pieces=true)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val) (theta : ℝ) :
    avg (fun v => cost p O t b v+(p.fee:ℝ)*massTilt j theta O.X)≤
      -((p.omega:ℝ)/2)*OrderedBudget.opposite O := by
  simpa only [one_mul] using weighted p hs hl hd O j t b hi theta
    (fun _ => 1) (fun _ => zero_le_one) (by rw [avg_const])

/-- The L38/L50 factor q/H² spends the very same sampled incident mean. -/
theorem q_weighted (hs : PacketSigns p) (hl : layoutCheck p.pieces=true)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val) (theta H : ℝ)
    (hH : 0<H) (hz : O.sheets.z≤H^2) :
    avg (fun v => cost p O t b v+(p.fee:ℝ)*(O.sheets.q v/H^2*massTilt j theta O.X))≤
      -((p.omega:ℝ)/2)*OrderedBudget.opposite O := by
  obtain ⟨hR,hR1⟩ := Budget.q_bounds O.sheets hH hz
  exact weighted p hs hl hd O j t b hi theta _ hR hR1
end
end Kuramoto.Middle.M6Source
