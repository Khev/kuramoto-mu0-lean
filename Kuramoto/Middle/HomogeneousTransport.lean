import Kuramoto.Middle.HeavyChart
import Kuramoto.Middle.OrderedBudget
/-! PROVED transport of the same sampled dense fields, with opposite charge. -/
namespace Kuramoto.Middle.HomogeneousTransport
open Kuramoto.Near Mu0 Finset Homogeneous
noncomputable section
variable {n r : ℕ} (p : Packet n r)

lemma opposite_mirror (j k : Fin 4) : Bounds.opp (-j) (-k) = Bounds.opp j k := by
  have h : (-k)-(-j)=2 ↔ k-j=2 := by fin_cases j <;> fin_cases k <;> decide
  simp only [Bounds.opp,h]

lemma envelope_mirror (hc : checked p = true) (l a : Atom) :
    Homogeneous.envelope p (Cone.mirror l) (Cone.mirror a) = Homogeneous.envelope p l a := by
  unfold Homogeneous.envelope
  rw [Cone.part_mirror,Cone.part_mirror]
  rfl

lemma kernel_mirror (l a : Atom) :
    Homogeneous.kern p (Cone.mirror l) (Cone.mirror a) = Homogeneous.kern p l a := by
  unfold Homogeneous.kern
  rw [(Cone.mirrored l).1,(Cone.mirrored a).1,
    (Cone.mirrored l).2.1,(Cone.mirrored a).2.1]
  simp only [Homogeneous.hessian,Cone.mirror]; ring

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

theorem sampled_safe (hc : checked p = true)
    (he : EnvelopeChecks p (fun l a => (p.omega:ℝ)*Bounds.opp l.j a.j))
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (t : Fin 4) (b : Bool)
    (q : V → Piece) (u : V → ℝ) (hq : ∀ v, q v ∈ p.pieces)
    (hu : ∀ v, u v ∈ UnitI)
    (hj : ∀ v, (q v).j=axes t b (O.label v))
    (hx : ∀ v, (q v).x (u v)=(Cone.sign b:ℝ)*chart (O.offset v)) :
    avg (fun v => (q v).x (u v)^2*(m*(q v).b.val (u v)-
      (∑ j, ((q v).a (axes t b j)).val (u v)*O.X j)+
      (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z)))+
      (p.omega:ℝ)/2*OrderedBudget.opposite O ≤ 0 := by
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
    have hh := atom_beta p hc (q v) (hq v) (u v) (hu v)
    dsimp [g,Cone.flip]; split <;> exact hh
  have eh (v w) : 0 ≤ Homogeneous.envelope p (g v) (g w) ∧
      Homogeneous.kern p (g v) (g w)+(p.omega:ℝ)*Bounds.opp (g v).j (g w).j ≤
        Homogeneous.envelope p (g v) (g w) := by
    have hh := he (q v) (hq v) (q w) (hq w) (u v) (hu v) (u w) (hu w)
    dsimp [g,Cone.flip]
    split
    · rw [envelope_mirror p hc,kernel_mirror,show (Cone.mirror (f v)).j=-(f v).j from rfl,
        show (Cone.mirror (f w)).j=-(f w).j from rfl,opposite_mirror]
      exact hh
    · exact hh
  have h := Homogeneous.row_bound p hc hd rep hb
    (fun v w => (p.omega:ℝ)*Bounds.opp (g v).j (g w).j) eh
  have charge (v w) : Bounds.opp (g v).j (g w).j =
      Bounds.opp (O.label v) (O.label w) := by
    dsimp [g,Cone.flip]
    split
    · rw [show (Cone.mirror (f v)).j=-(f v).j from rfl,
        show (Cone.mirror (f w)).j=-(f w).j from rfl,opposite_mirror]
      rw [fj, fj,OrderedBudget.opp_dihedral]
    · rw [fj,fj,OrderedBudget.opp_dihedral]
  have cost (v) : price O.sheets (Cone.about O.base t (O.reflect ^^ b)) (g v) =
      (q v).x (u v)^2*(m*(q v).b.val (u v)-
        (∑ j,((q v).a (axes t b j)).val (u v)*O.X j)+
        (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z)) := by
    have ep : price O.sheets (Cone.about O.base t (O.reflect ^^ b)) (g v) =
        (∑ j, (f v).r.a (axes t b j)*O.X j)-(f v).r.d*O.sheets.z := by
      unfold price
      rw [← Equiv.sum_comp (axes O.base O.reflect)]
      dsimp [g]; simp_rw [Cone.axes_price]
      cases O.reflect ^^ b <;> rfl
    rw [ep]
    change (∑ j, ((q v).x (u v)^2*(m*(q v).b.val (u v)-
      ((q v).a (axes t b j)).val (u v))+
      (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X j)-
        (q v).x (u v)^2*(q v).d.val (u v)*O.sheets.z = _
    have split (j : Fin 4) :
        ((q v).x (u v)^2*(m*(q v).b.val (u v)-((q v).a (axes t b j)).val (u v))+
        (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X j =
        (q v).x (u v)^2*(m*(q v).b.val (u v)+(q v).d.val (u v)*(p.H:ℝ)^2)*O.X j-
          (q v).x (u v)^2*(((q v).a (axes t b j)).val (u v)*O.X j) := by ring
    simp_rw [split]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,O.mass_one]
    ring
  simp_rw [cost,charge,show (fun v w => s.A v w*((p.omega:ℝ)*
    Bounds.opp (O.label v) (O.label w))) =
      (fun v w => (p.omega:ℝ)*(s.A v w*Bounds.opp (O.label v) (O.label w)))
        by funext v w; ring] at h
  rw [pairAvg_mul] at h
  change _+(1/2)*((p.omega:ℝ)*OrderedBudget.opposite O) ≤ 0 at h
  linarith only [h]
end
end Kuramoto.Middle.HomogeneousTransport
