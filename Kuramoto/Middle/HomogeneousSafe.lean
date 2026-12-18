import Kuramoto.Middle.HomogeneousCover
import Kuramoto.Near.Transport
/-! PROVED. Checked exact homogeneous packets supply genuine finite-law rows
conditional on both pointwise envelope inequalities. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Mu0 Finset
noncomputable section
variable {n r : ℕ} (p : Packet n r)
def PairGood (l a : Atom) : Prop := 0 ≤ envelope p l a ∧ kern p l a ≤ envelope p l a

lemma PairGood.swap (hc : checked p = true) {l a : Atom} (h : PairGood p l a) :
    PairGood p a l := by
  have heh : hessian p a l = hessian p l a := by
    unfold hessian Gram.form
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have hek : kern p a l = kern p l a := by unfold kern; rw [heh]; ring
  simp only [checked,Bool.and_eq_true] at hc
  have hg : Gram.form p.S (fun i => a.r.u i) (fun i => l.r.u i) =
      Gram.form p.S (fun i => l.r.u i) (fun i => a.r.u i) := by
    rw [Gram.product hc.1.1.2,Gram.product hc.1.1.2]
    apply sum_congr rfl; intro k _; ring
  have he : envelope p a l = envelope p l a := by unfold envelope; rw [hg]; ring
  unfold PairGood; rw [he,hek]; exact h

lemma pair_mirror {l a : Atom} (h : PairGood p l a) :
    PairGood p (Cone.mirror l) (Cone.mirror a) := by
  have he : envelope p (Cone.mirror l) (Cone.mirror a) = envelope p l a := by
    unfold envelope; rw [Cone.part_mirror,Cone.part_mirror]; rfl
  have hk : kern p (Cone.mirror l) (Cone.mirror a) = kern p l a := by
    unfold kern
    rw [(Cone.mirrored l).1,(Cone.mirrored a).1,
      (Cone.mirrored l).2.1,(Cone.mirrored a).2.1]
    simp only [hessian,Cone.mirror]; ring
  unfold PairGood; rw [he,hk]; exact h

def EnvelopeChecks (J : Atom → Atom → ℝ) : Prop :=
  ∀ q ∈ p.pieces, ∀ v ∈ p.pieces, ∀ x ∈ UnitI, ∀ y ∈ UnitI,
    0 ≤ envelope p (atom p q x) (atom p v y) ∧
    kern p (atom p q x) (atom p v y)+J (atom p q x) (atom p v y) ≤
      envelope p (atom p q x) (atom p v y)

/-- Beta, matrix positivity, chart coverage, and phase realization are discharged
by the packet. Only the displayed envelope tests remain proof arguments. -/
theorem rows {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (P : FullSheets s.θ) (h : checked p = true) (hd : DegreeGE s m)
    {xs : List ℚ} (hp : spans p.pieces 1 0 xs = true)
    (hn : spans p.pieces (-1) 0 xs = true)
    (J : Atom → Atom → ℝ) (he : EnvelopeChecks p J) :
    ∃ F, Fields P p F ∧ ∀ i, avg (fun u => price P i (F i u)) +
      (1/2)*pairAvg (fun u v => s.A u v*J (F i u) (F i v)) ≤ 0 := by
  obtain ⟨F,hF⟩ := fields P h hp hn
  refine ⟨F,hF,fun i => row_bound p h hd (hF.represents i) (hF.beta i)
    (fun u v => J (F i u) (F i v)) ?_⟩
  intro u v
  obtain ⟨q,hq,x,hx,eq⟩ := hF.actual i u
  obtain ⟨a,ha,y,hy,ea⟩ := hF.actual i v
  rw [eq,ea]
  exact he q hq a ha x hx y hy
end
end Kuramoto.Middle.Homogeneous
