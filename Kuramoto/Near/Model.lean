import Kuramoto.Near.Table
import Kuramoto.Mu0.Charts

namespace Kuramoto.Near
open Mu0 Finset
noncomputable section
abbrev UnitI := Set.Icc (0:ℝ) 1
def Sub.atPt (q : Sub) (x : ℝ) := ((q.i:ℝ)+x)/q.d
lemma subdivide (q : Sub) {x : ℝ} (hx : x ∈ UnitI) :
    (∃ u ∈ UnitI, q.l.atPt u = q.atPt x) ∨ (∃ u ∈ UnitI, q.r.atPt u = q.atPt x) := by
  obtain ⟨h,h'⟩ := hx
  by_cases hc : 2*x ≤ 1
  · left; refine ⟨2*x,⟨by linarith, hc⟩,?_⟩
    simp only [Sub.atPt, Sub.l]; push_cast; ring
  · right; refine ⟨2*x-1,⟨by linarith,by linarith⟩,?_⟩
    simp only [Sub.atPt, Sub.r]; push_cast; ring

lemma test_sound {f : Sub → Sub → Bool} {t : Tree} {P : ℝ → ℝ → Prop}
    (h : test f t = true)
    (leaf : ∀ a b, 0 < a.d → 0 < b.d → f a b = true →
      ∀ x ∈ UnitI, ∀ y ∈ UnitI, P (a.atPt x) (b.atPt y)) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, P x y := by
  suffices go : ∀ (t : Tree) (a b : Sub), 0 < a.d → 0 < b.d → t.check f a b = true →
      ∀ x ∈ UnitI, ∀ y ∈ UnitI, P (a.atPt x) (b.atPt y) by
    simpa [Sub.atPt,unitBox] using go t unitBox unitBox (by decide) (by decide) h
  intro v
  induction v with
  | tip => exact leaf
  | left l r hl hr =>
    intro a b ha hb ht x hx y hy
    simp only [Tree.check,Bool.and_eq_true] at ht
    rcases subdivide a hx with ⟨u,hu,he⟩|⟨u,hu,he⟩
    · rw [← he]; exact hl a.l b (by unfold Sub.l; simp [ha]) hb ht.1 u hu y hy
    · rw [← he]; exact hr a.r b (by unfold Sub.r; simp [ha]) hb ht.2 u hu y hy
  | right l r hl hr =>
    intro a b ha hb ht x hx y hy
    simp only [Tree.check,Bool.and_eq_true] at ht
    rcases subdivide b hy with ⟨u,hu,he⟩|⟨u,hu,he⟩
    · rw [← he]; exact hl a b.l ha (by unfold Sub.l; simp [hb]) ht.1 x hx u hu
    · rw [← he]; exact hr a b.r ha (by unfold Sub.r; simp [hb]) ht.2 x hx u hu

def Poly4.val (t : ℝ) (p : Poly4) : ℝ :=
  (p.a+t*p.b+t^2*p.c+t^3*p.d+t^4*p.e)/(D:ℝ)
structure Atom where
  j : Fin 4
  x : ℝ
  r : Row ℝ

def Patch.pt (p : Patch) (t : ℝ) : Atom :=
  ⟨p.j, (p.lo + t*((p.hi:ℝ)-p.lo))/1000, p.row.map (Poly4.val t)⟩
namespace Atom
def co (l : Atom) := chartC l.x / chartD l.x
def si (l : Atom) := l.x / chartD l.x
def c (l : Atom) := (turn l.j l.co l.si).1
def s (l : Atom) := (turn l.j l.co l.si).2
def p (l : Atom) := l.co*l.si*(l.co^2-l.si^2)
def q (l : Atom) := l.co^2*l.si^2
end Atom
def m : ℝ := 6929077063695863/10^16
def part (l r : Atom) : ℝ := m*l.r.b-l.r.a r.j+l.r.p*r.p+l.r.d*r.q
def envelope (l r : Atom) : ℝ :=
  part l r + part r l - ∑ i ∈ range 12, l.r.u i*r.r.u i
def kern (l r : Atom) : ℝ :=
  l.r.b+r.r.b+(l.r.t-r.r.t)*(l.c*r.s-l.s*r.c) +
    (∑ i ∈ range 19, (l.r.v i-r.r.v i)^2)*(l.c*r.c+l.s*r.s)
def PairGood (l r : Atom) : Prop := 0 ≤ envelope l r ∧ kern l r ≤ envelope l r
def threshold (k : ℤ) : ℝ := k/100000
def corner (k : ℤ) (r : Row ℝ) (j : Fin 4) (z : ℝ) :=
  threshold k*(∑ a, r.a a) - (4*threshold k-1)*r.a j - r.d*z
def charge (k : ℤ) (a b : Atom) (z : ℝ) :=
  corner k a.r (a.j-b.j) z + corner k b.r (b.j-a.j) z
def sqZ (l : ℤ) : ℝ := ((l:ℝ)/1000)^2

lemma d_pos : (0:ℝ) < D := by norm_num [D]
lemma den_pos : (0:ℝ) < den := by norm_num [den]
lemma PairGood.swap {l r : Atom} (h : PairGood l r) : PairGood r l := by
  have he : envelope r l = envelope l r := by
    unfold envelope; rw [add_comm]; congr 1
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hk : kern r l = kern l r := by
    unfold kern; simp_rw [sub_sq_comm (r.r.v _) (l.r.v _)]; ring
  unfold PairGood; rw [he,hk]; exact h
end
end Kuramoto.Near
