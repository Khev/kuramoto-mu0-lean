import Kuramoto.Middle.ChargedTransport
namespace Kuramoto.Middle.ChargedGeometry
open Mu0 Kuramoto.Near Bounds Homogeneous Finset
noncomputable section
set_option maxHeartbeats 0

def idx (j : Fin 4) : Fin 5 := ⟨j.val,by omega⟩
lemma parity_axes (t l k : Fin 4) (b : Bool) :
    (axes t b l).val%2 ≠ (axes t b k).val%2 ↔ l.val%2 ≠ k.val%2 := by
  cases b <;> fin_cases t <;> fin_cases l <;> fin_cases k <;> decide
lemma incident_axes (t j l k : Fin 4) (b : Bool) :
    incidentEdge (idx (axes t b j)) (axes t b l) (axes t b k) ↔ incidentEdge (idx j) l k := by
  unfold incidentEdge idx
  simp only [parity_axes]
  have h0 : (⟨(axes t b j).val,by omega⟩ : Fin 5) ≠ 4 := by
    intro h; have := congrArg Fin.val h; have := (axes t b j).isLt; simp at *; omega
  have h1 : (⟨j.val,by omega⟩ : Fin 5) ≠ 4 := by
    intro h; have := congrArg Fin.val h; have := j.isLt; simp at *; omega
  simp only [h0,h1,false_or,Fin.val_inj]
  simp only [(axes t b).injective.eq_iff]
lemma incident_selected {i : Fin 5} (t j l k : Fin 4) (b : Bool)
    (hi : i=4 ∨ i.val=(axes t b j).val) :
    incidentEdge (idx j) l k → incidentEdge i (axes t b l) (axes t b k) := by
  intro h
  rcases hi with rfl|hi
  · exact ⟨(parity_axes t l k b).mpr h.1,Or.inl rfl⟩
  · have he : i=idx (axes t b j) := Fin.ext hi
    rw [he,incident_axes]; exact h
def lcQ (base j l k : Fin 4) (b : Bool) : ℚ :=
  let x := axes base b l-axes base b j
  let y := axes base b k-axes base b j
  (if x=0 then 1 else 0)*(1-(if y=0 then 1 else 0)-(if y=2 then 1 else 0))+
    (if y=0 then 1 else 0)*(1-(if x=0 then 1 else 0)-(if x=2 then 1 else 0))
lemma lc_checked : ∀ (base j l k : Fin 4) (b : Bool),
    lcQ base j l k b=(if incidentEdge (idx j) l k then 1 else 0) := by decide +kernel
lemma lost_coefficient (base j l k : Fin 4) (b : Bool) :
    I 0 (axes base b l-axes base b j)*adj (axes base b k-axes base b j)+
      I 0 (axes base b k-axes base b j)*adj (axes base b l-axes base b j) =
      if incidentEdge (idx j) l k then 1 else 0 := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (lc_checked base j l k b)
  simpa only [lcQ,I,adj,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_zero,apply_ite (fun q : ℚ => (q:ℝ)),eq_comm] using h

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
lemma atom_loss (O : OrderedSheets s.θ) (f : V → Atom) (b : Bool)
    (hx : ∀ v, (f v).x=(Cone.sign b:ℝ)*chart (O.offset v)) (v w : V) :
    1-((f v).co*(f w).co+(f v).si*(f w).si) =
      1-(arc O.sheets v).C (arc O.sheets w) := by
  rw [Arc.C]
  simp only [Atom.co,Atom.si,hx,arc]
  rw [chart_cos (O.sheets.abs_u v),chart_cos (O.sheets.abs_u w),chart_sin,chart_sin]
  cases hr : O.reflect <;> cases b <;>
    simp [OrderedSheets.offset,hr,Cone.sign,chart,chartC,chartD,neg_div] <;> ring

lemma charge_ge {n r} (p : Packet n r) (hf : (0:ℝ) ≤ p.fee)
    (O : OrderedSheets s.θ) (t j : Fin 4) (b : Bool) (f : V → Atom)
    (hj : ∀ v, (f v).j=axes t b (O.label v))
    (hx : ∀ v, (f v).x=(Cone.sign b:ℝ)*chart (O.offset v))
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val) (v w : V) :
    Incident.charge (frame O.sheets (axes O.base O.reflect j)) p.omega p.fee v w  ≤ 
      packetCharge p (f v) (f w) := by
  have hloss := atom_loss O f b hx v w
  have hnon : 0 ≤ 1-(arc O.sheets v).C (arc O.sheets w) := sub_nonneg.mpr ((arc O.sheets v).Cu _)
  have hop : opp ((frame O.sheets (axes O.base O.reflect j)).J v)
      ((frame O.sheets (axes O.base O.reflect j)).J w) = opp (O.label v) (O.label w) := by
    change opp (O.sheets.corner v-axes O.base O.reflect j)
      (O.sheets.corner w-axes O.base O.reflect j) = _
    rw [OrderedBudget.opp_shift,← O.label_transport v,← O.label_transport w,OrderedBudget.opp_dihedral]
  have hcoef :
      I 0 ((frame O.sheets (axes O.base O.reflect j)).J v)*
        adj ((frame O.sheets (axes O.base O.reflect j)).J w)+
      I 0 ((frame O.sheets (axes O.base O.reflect j)).J w)*
        adj ((frame O.sheets (axes O.base O.reflect j)).J v) =
      if incidentEdge (idx j) (O.label v) (O.label w) then 1 else 0 := by
    change I 0 (O.sheets.corner v-axes O.base O.reflect j)*adj (O.sheets.corner w-axes O.base O.reflect j)+
      I 0 (O.sheets.corner w-axes O.base O.reflect j)*adj (O.sheets.corner v-axes O.base O.reflect j)=_
    rw [← O.label_transport v,← O.label_transport w,lost_coefficient]
  have hs : (arc O.sheets w).C (arc O.sheets v)=(arc O.sheets v).C (arc O.sheets w) := by unfold Arc.C; ring
  unfold Incident.charge packetCharge lost
  rw [hop,hj,hj,OrderedBudget.opp_dihedral,hloss]
  change _+ (p.fee:ℝ)*(I 0 _*adj _*(1-(arc O.sheets v).C (arc O.sheets w))+
    I 0 _*adj _*(1-(arc O.sheets w).C (arc O.sheets v)))  ≤  _
  rw [hs,← add_mul,hcoef]
  by_cases h : incidentEdge (idx j) (O.label v) (O.label w)
  · rw [if_pos h,if_pos (incident_selected t j _ _ b hi h),one_mul]
  · rw [if_neg h,zero_mul,mul_zero]
    split <;> have hp := mul_nonneg hf hnon <;> linarith only [hp]
end
end Kuramoto.Middle.ChargedGeometry
