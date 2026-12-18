import Kuramoto.Middle.HomogeneousTransport
import Kuramoto.Middle.M6Credit
import Kuramoto.Envelope.Middle
/-! Ordered incident masks and actual sampled homogeneous prices.
All packet envelope information enters through the single shared bridge. -/
namespace Kuramoto.Middle.M6Transport
open Kuramoto.Near Mu0 Bounds Homogeneous Finset
noncomputable section
set_option maxHeartbeats 0

def lossCoefficient (j l k : Fin 4) : ℝ :=
  I 0 (l-j)*adj (k-j)+I 0 (k-j)*adj (l-j)

lemma lossCoefficient_dihedral (t j l k : Fin 4) (b : Bool) :
    lossCoefficient (axes t b j) (axes t b l) (axes t b k) = lossCoefficient j l k := by
  cases b <;> fin_cases t <;> fin_cases j <;> fin_cases l <;> fin_cases k <;>
    simp only [lossCoefficient,axes,Equiv.coe_fn_mk] <;>
    simp only [Fin.sub_def,Fin.add_def,Fin.neg_def] <;> norm_num [I,adj]

lemma lossCoefficient_le (inc : Fin 5) (j l k : Fin 4)
    (hi : inc=4 ∨ inc.val=j.val) :
    lossCoefficient j l k ≤ (if incidentEdge inc l k then (1:ℝ) else 0) := by
  fin_cases inc <;> fin_cases j <;> fin_cases l <;> fin_cases k <;>
    norm_num [incidentEdge] at hi <;>
    simp only [lossCoefficient,Fin.sub_def] <;> norm_num [I,adj,incidentEdge]

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

def cosine (O : OrderedSheets s.θ) (u v : V) :=
  (arc O.sheets u).C (arc O.sheets v)

lemma sampled_cosine (O : OrderedSheets s.θ) (b : Bool) (f : V → Atom)
    (hx : ∀ v, (f v).x=(Cone.sign b:ℝ)*chart (O.offset v)) (u v : V) :
    (f u).co*(f v).co+(f u).si*(f v).si=cosine O u v := by
  unfold Atom.co Atom.si cosine Arc.C arc
  rw [hx,hx]
  change _ = Real.cos (O.sheets.u u)*Real.cos (O.sheets.u v)+
    Real.sin (O.sheets.u u)*Real.sin (O.sheets.u v)
  rw [chart_cos (O.sheets.abs_u u),chart_cos (O.sheets.abs_u v),chart_sin,chart_sin]
  cases hr : O.reflect <;> cases b <;>
    simp [Cone.sign,OrderedSheets.offset,hr,chart,chartC,chartD,neg_div]

lemma loss_identity (O : OrderedSheets s.θ) (j : Fin 4) (u v : V) :
    lost ((M6Credit.selectedFrame O j).J u) ((M6Credit.selectedFrame O j).J v)
      ((M6Credit.selectedFrame O j).a u) ((M6Credit.selectedFrame O j).a v)+
    lost ((M6Credit.selectedFrame O j).J v) ((M6Credit.selectedFrame O j).J u)
      ((M6Credit.selectedFrame O j).a v) ((M6Credit.selectedFrame O j).a u) =
    lossCoefficient j (O.label u) (O.label v)*(1-cosine O u v) := by
  have hsym : cosine O v u=cosine O u v := by unfold cosine Arc.C; ring
  change I 0 (O.sheets.corner u-axes O.base O.reflect j)*
      adj (O.sheets.corner v-axes O.base O.reflect j)*(1-cosine O u v)+
    I 0 (O.sheets.corner v-axes O.base O.reflect j)*
      adj (O.sheets.corner u-axes O.base O.reflect j)*(1-cosine O v u)=_
  rw [hsym,← O.label_transport u,← O.label_transport v]
  rw [← add_mul]
  exact congrArg (fun x : ℝ => x*(1-cosine O u v))
    (lossCoefficient_dihedral O.base j (O.label u) (O.label v) O.reflect)

variable {n r : ℕ} (p : Packet n r)

lemma charge_domination (hc : checked p=true) (O : OrderedSheets s.θ)
    (j t : Fin 4) (b : Bool) (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val)
    (f : V → Atom) (hj : ∀ v, (f v).j=axes t b (O.label v))
    (hx : ∀ v, (f v).x=(Cone.sign b:ℝ)*chart (O.offset v)) (u v : V) :
    Incident.charge (M6Credit.selectedFrame O j) p.omega p.fee u v ≤
      packetCharge p (f u) (f v) := by
  have hfee : (0:ℝ)≤p.fee := by
    simp only [checked,Bool.and_eq_true] at hc
    exact_mod_cast (of_decide_eq_true hc.1.2).2.2.1
  have hL := mul_le_mul_of_nonneg_right
    (lossCoefficient_le p.inc (axes t b j) (axes t b (O.label u)) (axes t b (O.label v)) hi)
    (sub_nonneg.mpr ((arc O.sheets u).Cu (arc O.sheets v)))
  rw [lossCoefficient_dihedral] at hL
  have hopen : opp ((M6Credit.selectedFrame O j).J u) ((M6Credit.selectedFrame O j).J v)=
      opp (O.label u) (O.label v) := by
    change opp (O.sheets.corner u-axes O.base O.reflect j)
      (O.sheets.corner v-axes O.base O.reflect j)=_
    rw [OrderedBudget.opp_shift,← O.label_transport u,← O.label_transport v,OrderedBudget.opp_dihedral]
  unfold Incident.charge packetCharge
  rw [hopen,loss_identity,sampled_cosine O b f hx u v,hj,hj,OrderedBudget.opp_dihedral]
  have hh := mul_le_mul_of_nonneg_left hL hfee
  simp only [ite_mul,one_mul,zero_mul] at hh
  change (p.fee:ℝ)*(lossCoefficient j (O.label u) (O.label v)*(1-cosine O u v))≤
    (p.fee:ℝ)*(if incidentEdge p.inc (axes t b (O.label u)) (axes t b (O.label v))
      then 1-cosine O u v else 0) at hh
  linarith only [hh]

/-- The actual ordered incident mean, with arbitrary patch choices on every atom.
No reflection invariance of the selected incident mask is assumed. -/
theorem sampled_safe (hs : PacketSigns p) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val)
    (q : V → Piece) (u : V → ℝ) (hq : ∀ v, q v ∈ p.pieces)
    (hu : ∀ v, u v ∈ UnitI)
    (hj : ∀ v, (q v).j=axes t b (O.label v))
    (hx : ∀ v, (q v).x (u v)=(Cone.sign b:ℝ)*chart (O.offset v)) :
    avg (fun v => (q v).x (u v)^2*(m*(q v).b.val (u v)-
      (∑ k, ((q v).a (axes t b k)).val (u v)*O.X k)+
      (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z)))+
      ((p.omega:ℝ)/2+p.fee)*OrderedBudget.opposite O+
      (p.fee:ℝ)*(M6Credit.selectedFrame O j).loss ≤ 0 := by
  let f (v : V) := atom p (q v) (u v)
  let g (v : V) := Cone.flip (O.reflect ^^ b) (f v)
  have fj (v) : (f v).j=axes t b (O.label v) := hj v
  have fx (v) : (f v).x=(Cone.sign b:ℝ)*chart (O.offset v) := hx v
  have rep : Represents O.sheets (Cone.about O.base t (O.reflect ^^ b)) g := by
    constructor
    · intro v
      rw [← O.label_transport v,← Cone.reindex,← fj v]
      dsimp [g,Cone.flip]; split <;> rfl
    · intro v
      cases hr : O.reflect <;> cases b <;>
        simp [g,Cone.flip,hr,Cone.mirror,fx,Cone.sign,OrderedSheets.offset,chart,neg_div]
  have hb (v) : 0 ≤ (g v).r.b := by
    have hh := atom_beta p hs.valid (q v) (hq v) (u v) (hu v)
    dsimp [g,Cone.flip]; split <;> exact hh
  have eh (v w) : 0 ≤ Homogeneous.envelope p (g v) (g w) ∧
      Homogeneous.kern p (g v) (g w)+Incident.charge (M6Credit.selectedFrame O j) p.omega p.fee v w ≤
        Homogeneous.envelope p (g v) (g w) := by
    have he := Homogeneous.envelopeChecks_of_signs p hs
      (q v) (hq v) (q w) (hq w) (u v) (hu v) (u w) (hu w)
    have hdom := charge_domination p hs.valid O j t b hi f fj fx v w
    have hh : 0 ≤ Homogeneous.envelope p (f v) (f w) ∧
        Homogeneous.kern p (f v) (f w)+Incident.charge (M6Credit.selectedFrame O j) p.omega p.fee v w ≤
          Homogeneous.envelope p (f v) (f w) := ⟨he.1,by linarith only [he.2,hdom]⟩
    dsimp [g,Cone.flip]
    split
    · rw [HomogeneousTransport.envelope_mirror p hs.valid,HomogeneousTransport.kernel_mirror]
      exact hh
    · exact hh
  have h := Homogeneous.row_bound p hs.valid hd rep hb
    (Incident.charge (M6Credit.selectedFrame O j) p.omega p.fee) eh
  rw [Incident.charge_mean] at h
  have hOpp : (M6Credit.selectedFrame O j).O=OrderedBudget.opposite O :=
    OrderedBudget.frame_opposite O _
  rw [hOpp] at h
  have cost (v) : price O.sheets (Cone.about O.base t (O.reflect ^^ b)) (g v) =
      (q v).x (u v)^2*(m*(q v).b.val (u v)-
        (∑ k,((q v).a (axes t b k)).val (u v)*O.X k)+
        (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z)) := by
    have ep : price O.sheets (Cone.about O.base t (O.reflect ^^ b)) (g v) =
        (∑ k, (f v).r.a (axes t b k)*O.X k)-(f v).r.d*O.sheets.z := by
      unfold price
      rw [← Equiv.sum_comp (axes O.base O.reflect)]
      dsimp [g]; simp_rw [Cone.axes_price]
      cases O.reflect ^^ b <;> rfl
    rw [ep]
    change (∑ k, ((q v).x (u v)^2*(m*(q v).b.val (u v)-
      ((q v).a (axes t b k)).val (u v))+
      (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X k)-
        (q v).x (u v)^2*(q v).d.val (u v)*O.sheets.z = _
    have split (k : Fin 4) :
        ((q v).x (u v)^2*(m*(q v).b.val (u v)-((q v).a (axes t b k)).val (u v))+
        (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X k =
        (q v).x (u v)^2*(m*(q v).b.val (u v)+(q v).d.val (u v)*(p.H:ℝ)^2)*O.X k-
          (q v).x (u v)^2*(((q v).a (axes t b k)).val (u v)*O.X k) := by ring
    simp_rw [split]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,O.mass_one]
    ring
  simp_rw [cost] at h
  linarith only [h]

/-- Spend precisely this sampled linked mean against the true mass tilt. -/
theorem credited (hs : PacketSigns p) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val)
    (q : V → Piece) (u : V → ℝ) (hq : ∀ v, q v ∈ p.pieces)
    (hu : ∀ v, u v ∈ UnitI)
    (hj : ∀ v, (q v).j=axes t b (O.label v))
    (hx : ∀ v, (q v).x (u v)=(Cone.sign b:ℝ)*chart (O.offset v))
    (theta : ℝ) (R : V → ℝ) (hR : ∀ v, 0≤R v) (hR1 : avg R≤1) :
    avg (fun v => (q v).x (u v)^2*(m*(q v).b.val (u v)-
      (∑ k, ((q v).a (axes t b k)).val (u v)*O.X k)+
      (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z))+
      (p.fee:ℝ)*(R v*massTilt j theta O.X)) ≤
      -((p.omega:ℝ)/2)*OrderedBudget.opposite O := by
  have hf : (0:ℝ)≤p.fee := by
    have hc := hs.valid
    simp only [checked,Bool.and_eq_true] at hc
    exact_mod_cast (of_decide_eq_true hc.1.2).2.2.1
  exact M6Credit.weighted_credit hd O j theta p.omega p.fee hf _ R hR hR1
    (sampled_safe p hs hd O j t b hi q u hq hu hj hx)
end
end Kuramoto.Middle.M6Transport
