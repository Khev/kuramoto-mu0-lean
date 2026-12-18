import Kuramoto.Envelope.Cut

/-! PROVED. Bridge from two polynomial checks per unordered pair to the
original HomogeneousSafe.EnvelopeChecks interface and genuine finite-law rows. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Mu0 RPoly Finset Kuramoto.Envelope Near.Central.Certificate
variable {n r : ℕ} (p : Packet n r) (q a : Piece)
namespace Dense
def total (n r : ℕ) := count r + ((10+(n+n))+16)
def left := freeL p q ++ (kernelL p q ++ cutL p q)
def right := freeR p q ++ (kernelR p q ++ cutR q)

noncomputable section
variable (u v : ℝ)
lemma cap_identity (hc : checked p = true) :
    product (count r) (left p q) (right p a) u v =
    ev (O q) u * ev (O a) v * envelope p (atom p q u) (atom p a v) := by
  rw [left,right,product_head (len_freeL p q) (len_freeR p a),free_identity p q a u v hc]

lemma linked_identity (hc : checked p = true) :
    product (total n r) (left p q) (right p a) u v =
    ev (O q) u * ev (O a) v * (envelope p (atom p q u) (atom p a v) -
      kern p (atom p q u) (atom p a v) - packetCharge p (atom p q u) (atom p a v)) := by
  have hl : (kernelL p q).length = 10+(n+n) := by
    simp [kernelL,scalarL,crossL]
    omega
  have hr : (kernelR p a).length = 10+(n+n) := by
    simp [kernelR,scalarR,crossR]
    omega
  rw [total,left,right,product_append (len_freeL p q) (len_freeR p a),
    product_append hl hr,free_identity p q a u v hc,kernel_identity p q a u v hc,cut_identity]
  ring

theorem free (hc : checked p = true)
    (h : 0 ≤ product (count r) (left p q) (right p a) u v) :
    0 ≤ envelope p (atom p q u) (atom p a v) :=
  Envelope.free (positive q a u v) (cap_identity p q a u v hc) h

theorem linked (hc : checked p = true)
    (h : 0 ≤ product (total n r) (left p q) (right p a) u v) :
    kern p (atom p q u) (atom p a v) + packetCharge p (atom p q u) (atom p a v) ≤
      envelope p (atom p q u) (atom p a v) :=
  Envelope.linked (positive q a u v) (linked_identity p q a u v hc) h
end

def PairSigns : Prop := ∀ u ∈ UnitI, ∀ v ∈ UnitI,
  0 ≤ product (count r) (left p q) (right p a) u v ∧
  0 ≤ product (total n r) (left p q) (right p a) u v

theorem pairSigns_of_matched
    (l : Matched (total n r) (left p q)) (b : Matched (total n r) (right p a))
    (hf : ∀ u ∈ UnitI, ∀ v ∈ UnitI, 0 ≤ Bilinear.value (count r) l.cols b.cols u v)
    (hg : ∀ u ∈ UnitI, ∀ v ∈ UnitI, 0 ≤ Bilinear.value (total n r) l.cols b.cols u v) :
    PairSigns p q a := by
  have hN : 0 < total n r := by unfold total count; omega
  intro u hu v hv
  exact ⟨l.sign b hN (Nat.le_add_right _ _) (hf u hu v hv),
    l.sign b hN le_rfl (hg u hu v hv)⟩

end Dense

/-- Both products, including diagonals, on the closed chart square.
No kernel or envelope inequality is assumed here. -/
structure PacketSigns : Prop where
  valid : checked p = true
  pairs : ∀ (i j : Fin p.pieces.length), i ≤ j →
    Dense.PairSigns p (p.pieces.get i) (p.pieces.get j)

noncomputable section
def ChargedGood (l b : Atom) :=
  0 ≤ envelope p l b ∧ kern p l b + packetCharge p l b ≤ envelope p l b
lemma ChargedGood.swap (hc : checked p = true) {l b : Atom}
    (h : ChargedGood p l b) : ChargedGood p b l := by
  have heh : hessian p b l = hessian p l b := by
    unfold hessian Gram.form
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hek : kern p b l = kern p l b := by unfold kern; rw [heh]; ring
  simp only [checked,Bool.and_eq_true] at hc
  have he : envelope p b l = envelope p l b := by
    unfold envelope
    rw [Dense.gram_flip hc.1.1.2,add_comm]
  unfold ChargedGood
  rw [he,hek,packetCharge_swap p l b]
  exact h

theorem envelopeChecks_of_signs (hs : PacketSigns p) : EnvelopeChecks p (packetCharge p) := by
  have go (i j : Fin p.pieces.length) (hij : i ≤ j) (u v : ℝ) (hu : u ∈ UnitI) (hv : v ∈ UnitI) :
      ChargedGood p (atom p (p.pieces.get i) u) (atom p (p.pieces.get j) v) := by
    have h := hs.pairs i j hij u hu v hv
    exact ⟨Dense.free p _ _ u v hs.valid h.1,Dense.linked p _ _ u v hs.valid h.2⟩
  intro l hl b hb u hu v hv
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  rcases le_total i j with h|h
  · exact go i j h u v hu hv
  · exact ChargedGood.swap p hs.valid (go j i h v u hv hu)

theorem envelopeChecks_zeroFee (hs : PacketSigns p) (hf : p.fee = 0) :
    EnvelopeChecks p (fun l a => (p.omega:ℝ)*Bounds.opp l.j a.j) := by
  simpa [EnvelopeChecks,packetCharge,hf] using envelopeChecks_of_signs p hs

theorem weighted_of_signs (hs : PacketSigns p)
    (hq : q ∈ p.pieces) (ha : a ∈ p.pieces) {u v P₀ : ℝ}
    (hu : u ∈ UnitI) (hv : v ∈ UnitI) (hp : 0 ≤ P₀) (hp1 : P₀ ≤ 1) :
    P₀ * (kern p (atom p q u) (atom p a v)+packetCharge p (atom p q u) (atom p a v)) ≤
      envelope p (atom p q u) (atom p a v) := by
  have h := envelopeChecks_of_signs p hs q hq a ha u hu v hv
  exact link_majorant hp hp1 h.1 h.2

theorem rows_of_signs {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (P : FullSheets s.θ) (hs : PacketSigns p) (hd : DegreeGE s m)
    {xs : List ℚ} (hp : spans p.pieces 1 0 xs = true)
    (hn : spans p.pieces (-1) 0 xs = true) :
    ∃ F, Fields P p F ∧ ∀ i, avg (fun u => price P i (F i u)) +
      (1/2)*pairAvg (fun u v => s.A u v*packetCharge p (F i u) (F i v)) ≤ 0 :=
  rows p P hs.valid hd hp hn (packetCharge p) (envelopeChecks_of_signs p hs)
end
end Kuramoto.Middle.Homogeneous
