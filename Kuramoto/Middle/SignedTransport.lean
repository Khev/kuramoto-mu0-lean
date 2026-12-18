import Kuramoto.Middle.Base
import Kuramoto.Near.Transport
/-! Transport the partner's genuine signed rows through all rotations and
reflections, retaining their original phase realization and exact prices. -/
namespace Kuramoto.Middle.SignedTransport
open Kuramoto.Near Mu0 Finset
noncomputable section
abbrev Domain := {x : ℝ // |x| < 829/1000}
abbrev Field := Fin 4 → Domain → Atom
structure Good (f : Field) : Prop where
  j : ∀ i x, (f i x).j = i
  x : ∀ i x, (f i x).x = x.val
  beta : ∀ i x, 0 ≤ (f i x).r.b
  pair : ∀ i j x y, Middle.PairGood (f i x) (f j y)

lemma field {ps : List Patch} {xs : List ℤ} (h : BaseVerified ps)
    (hp : spans ps 1 0 xs = true) (hn : spans ps (-1) 0 xs = true) :
    ∃ f : Field, Good f ∧ ∀ i x, ∃ p ∈ ps, ∃ u ∈ UnitI, f i x = p.pt u := by
  have hits (x : Domain) := chart_hits hp hn x.property
  unfold Hits at hits
  choose u f hu hf hg using hits
  obtain ⟨hb,he⟩ := h.sound
  refine ⟨fun i x => (f x i).pt (u x),⟨?_,?_,?_,?_⟩,?_⟩
  · intro i x; exact (hf x i).2.1
  · intro i x; exact (hf x i).2.2
  · intro i x; exact hb _ (hf x i).1 _ (hu x)
  · intro i j x y; exact he _ (hf x i).1 _ (hf y j).1 _ (hu x) _ (hu y)
  · intro i x; exact ⟨_,(hf x i).1,_,hu x,rfl⟩

lemma pair_mirror {l b : Atom} (h : Middle.PairGood l b) :
    Middle.PairGood (Cone.mirror l) (Cone.mirror b) := by
  have e : envelope (Cone.mirror l) (Cone.mirror b) = envelope l b := by
    unfold envelope; rw [Cone.part_mirror,Cone.part_mirror]; rfl
  have k : kern (Cone.mirror l) (Cone.mirror b) = kern l b := by
    unfold kern
    rw [(Cone.mirrored l).1,(Cone.mirrored b).1,(Cone.mirrored l).2.1,(Cone.mirrored b).2.1]
    simp only [Cone.mirror]; ring
  rwa [Middle.PairGood,e,k]

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}
def obs (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :=
  f (axes t r (O.label u)) ⟨Cone.sign r*chart (O.offset u),Cone.off O r u⟩
def pull (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :=
  Cone.flip (O.reflect ^^ r) (obs f O t r u)

omit [Nonempty V] in
lemma represents {f : Field} (g : Good f) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) :
    Represents O.sheets (Cone.about O.base t (O.reflect ^^ r)) (pull f O t r) := by
  constructor
  · intro u
    have hj : (obs f O t r u).j = axes t r (O.label u) := g.j _ _
    rw [← O.label_transport u,← Cone.reindex,← hj]
    unfold pull Cone.flip; split <;> rfl
  · intro u
    have hx : (obs f O t r u).x = Cone.sign r*chart (O.offset u) := g.x _ _
    cases he : O.reflect <;> cases r <;>
      simp [pull,obs,Cone.flip,he,Cone.mirror,g.x,Cone.sign,OrderedSheets.offset,chart,neg_div]

omit [Nonempty V] in
lemma pull_price (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :
    price O.sheets (Cone.about O.base t (O.reflect ^^ r)) (pull f O t r u) =
      let l := obs f O t r u
      (∑ j, l.r.a (axes t r j)*O.X j)-l.r.d*O.sheets.z := by
  unfold price pull
  rw [← Equiv.sum_comp (axes O.base O.reflect)]
  simp_rw [Cone.axes_price]
  cases O.reflect ^^ r <;> rfl

theorem safe {f : Field} (g : Good f) (hd : DegreeGE s m)
    (O : OrderedSheets s.θ) (t : Fin 4) (r : Bool) :
    avg (fun u => (∑ j, (obs f O t r u).r.a (axes t r j)*O.X j)-
      (obs f O t r u).r.d*O.sheets.z) ≤ 0 := by
  have hb (u : V) : 0≤(pull f O t r u).r.b := by
    have h0 := g.beta (axes t r (O.label u)) ⟨_,Cone.off O r u⟩
    unfold pull Cone.flip; split <;> exact h0
  have he (u v : V) : Middle.PairGood (pull f O t r u) (pull f O t r v) := by
    have h0 := g.pair (axes t r (O.label u)) (axes t r (O.label v))
      ⟨_,Cone.off O r u⟩ ⟨_,Cone.off O r v⟩
    unfold pull Cone.flip; split
    · exact pair_mirror h0
    · exact h0
  have h := Middle.row_bound hd (represents g O t r) hb he
  simpa only [pull_price] using h

/-- A sampler may choose any checked base patch at each actual atom. Only its
label and chart coordinate must realize the fixed dihedral transform. -/
theorem sampled_safe (O : OrderedSheets s.θ) (t : Fin 4) (r : Bool) (f : V → Atom)
    (hj : ∀ u, (f u).j=axes t r (O.label u))
    (hx : ∀ u, (f u).x=Cone.sign r*chart (O.offset u))
    (hb : ∀ u, 0≤(f u).r.b) (he : ∀ u v, Middle.PairGood (f u) (f v))
    (hd : DegreeGE s m) :
    avg (fun u => (∑ j, (f u).r.a (axes t r j)*O.X j)-(f u).r.d*O.sheets.z)≤0 := by
  let g := fun u => Cone.flip (O.reflect ^^ r) (f u)
  have rep : Represents O.sheets (Cone.about O.base t (O.reflect ^^ r)) g := by
    constructor
    · intro u
      rw [← O.label_transport u,← Cone.reindex,← hj u]
      dsimp [g,Cone.flip]; split <;> rfl
    · intro u
      cases ho : O.reflect <;> cases r <;>
        simp [g,Cone.flip,ho,Cone.mirror,hx,Cone.sign,OrderedSheets.offset,chart,neg_div]
  have bg (u : V) : 0≤(g u).r.b := by dsimp [g,Cone.flip]; split <;> exact hb u
  have eg (u v : V) : Middle.PairGood (g u) (g v) := by
    dsimp [g,Cone.flip]; split
    · exact pair_mirror (he u v)
    · exact he u v
  have price_eq (u : V) : price O.sheets (Cone.about O.base t (O.reflect ^^ r)) (g u)=
      (∑ j,(f u).r.a (axes t r j)*O.X j)-(f u).r.d*O.sheets.z := by
    unfold price
    rw [← Equiv.sum_comp (axes O.base O.reflect)]
    dsimp [g]
    simp_rw [Cone.axes_price]
    cases O.reflect ^^ r <;> rfl
  simpa only [price_eq] using Middle.row_bound hd rep bg eg
end
end Kuramoto.Middle.SignedTransport
