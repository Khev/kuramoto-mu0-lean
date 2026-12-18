import Kuramoto.Near.Match
namespace Kuramoto.Near.Cone
open Mu0 Finset
noncomputable section

def mirror (l : Atom) : Atom :=
  ⟨-l.j,-l.x,⟨l.r.b,-l.r.t,fun i => l.r.a (-i),-l.r.p,l.r.d,l.r.v,l.r.u⟩⟩
lemma mirrored (l : Atom) :
    (mirror l).c = l.c ∧ (mirror l).s = -l.s ∧ (mirror l).p = -l.p ∧ (mirror l).q = l.q := by
  have hc : (mirror l).co = l.co := by simp [Atom.co,mirror,chartC,chartD]
  have hs : (mirror l).si = -l.si := by simp [Atom.si,mirror,chartD,neg_div]
  simp only [Atom.c,Atom.s,Atom.p,Atom.q,hc,hs,neg_sq]
  have hj : (mirror l).j = -l.j := rfl
  rw [hj]
  generalize l.j = j; fin_cases j <;> norm_num [turn,Fin.neg_def]

lemma part_mirror (l b : Atom) : part (mirror l) (mirror b) = part l b := by
  unfold part
  rw [(mirrored b).2.2.1,(mirrored b).2.2.2]; simp [mirror]
lemma pair_mirror {l b : Atom} (h : PairGood l b) : PairGood (mirror l) (mirror b) := by
  have e : envelope (mirror l) (mirror b) = envelope l b := by
    unfold envelope; rw [part_mirror,part_mirror]; rfl
  have k : kern (mirror l) (mirror b) = kern l b := by
    unfold kern; rw [(mirrored l).1,(mirrored b).1,(mirrored l).2.1,(mirrored b).2.1]
    simp only [mirror]; ring
  rwa [PairGood,e,k]

def flip (b : Bool) (l : Atom) := if b then mirror l else l
def about (a t : Fin 4) (b : Bool) := if b then a+t else a-t
lemma reindex (a t i : Fin 4) (u r : Bool) :
    (if u ^^ r then -(axes t r i) else axes t r i) =
      axes a u i - about a t (u ^^ r) := by
  cases u <;> cases r <;> simp [axes,about] <;> abel
lemma axes_price (l : Atom) (a t i : Fin 4) (u r : Bool) :
    (flip (u ^^ r) l).r.a (axes a u i - about a t (u ^^ r)) = l.r.a (axes t r i) := by
  rw [← reindex]; cases u <;> cases r <;> simp [flip,mirror]

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}
def obs (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :=
  (f (axes t r (O.label u))).pt (sign r*chart (O.offset u))
def pull (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :=
  flip (O.reflect ^^ r) (obs f O t r u)

omit [Nonempty V] in
lemma represents {f : Field} (g : Good f) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) :
    Represents O.sheets (about O.base t (O.reflect ^^ r)) (pull f O t r) := by
  constructor
  · intro u
    have hj : (obs f O t r u).j = axes t r (O.label u) := g.j _
    rw [← O.label_transport u,← reindex,← hj]
    unfold pull flip; split <;> rfl
  · intro u
    cases he : O.reflect <;> cases r <;>
      simp [pull,obs,flip,he,mirror,Chart.pt,sign,OrderedSheets.offset,chart,neg_div]

omit [Nonempty V] in
lemma pull_price (f : Field) (O : OrderedSheets θ) (t : Fin 4) (r : Bool) (u : V) :
    price O.sheets (about O.base t (O.reflect ^^ r)) (pull f O t r u) =
      let l := obs f O t r u
      (∑ j, l.r.a (axes t r j)*O.X j) - l.r.d*O.sheets.z := by
  unfold price pull
  rw [← Equiv.sum_comp (axes O.base O.reflect)]
  simp_rw [axes_price]
  cases O.reflect ^^ r <;> rfl

omit [Nonempty V] in
lemma off (O : OrderedSheets θ) (r : Bool) (u : V) :
    |(sign r:ℝ)*chart (O.offset u)| < 829/1000 := by
  cases r <;> simpa [sign] using chart_bound (O.offset_abs u)

theorem safe {f : Field} (g : Good f) {p : Exterior.Price} {t : Fin 4} {r : Bool}
    (h : same f r t p = true) : Exterior.Safe p := by
  intro V _ _ s hd O hp hh
  have hb (u : V) : 0 ≤ (pull f O t r u).r.b := by
    have h0 : 0 ≤ (obs f O t r u).r.b := (g.b _ _ (off O r u)).1
    unfold pull flip; split <;> exact h0
  have he (u v : V) : PairGood (pull f O t r u) (pull f O t r v) := by
    have h0 : PairGood (obs f O t r u) (obs f O t r v) := g.pairs _ _ _ _ (off O r u) (off O r v)
    unfold pull flip; split
    · exact pair_mirror h0
    · exact h0
  have hu := row_bound hd (represents g O t r) hb he
  have hm : 0 ≤ (money:ℝ) := by norm_num [money]
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos hm hu)
  rw [← avg_mul]
  apply avg_mono; intro u
  rw [pull_price]
  exact upper h g O hh _ _ (chart_bound (O.offset_abs u))
end
end Kuramoto.Near.Cone
