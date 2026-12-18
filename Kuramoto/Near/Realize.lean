import Kuramoto.Near.Model

namespace Kuramoto.Near
open Mu0
noncomputable section
abbrev dbl (n : ℕ) := n+n
abbrev quad (n : ℕ) := dbl (dbl n)
def Sub.A (q : Sub) : ℝ := (q.d:ℝ)^4*D
def Sub.H (q : Sub) (l : Atom) : ℝ := (q.d:ℝ)^2*4000000*chartD l.x
lemma Sub.Apos {q : Sub} (h : 0 < q.d) : 0 < q.A := mul_pos (by positivity) d_pos
lemma Sub.Hpos {q : Sub} (h : 0 < q.d) (l : Atom) : 0 < q.H l :=
  mul_pos (by positivity) (chartD_pos _)

variable {w n e stride : ℕ} {x y t a b : ℝ} {p r : Pack} {q : Sub}
lemma Hom.changeVal (h : Hom w x y n e p a) (he : a = b) : Hom w x y n e p b :=
  he ▸ h
lemma Hom.squared (h : Hom w x y n e p a) : Hom w x y (dbl n) (dbl e) (sq p) (a^2) :=
  (h.mul h).changeVal (by ring)
lemma Hom.pow4 (h : Hom w x y n e p a) : Hom w x y (quad n) (quad e) (fourth p) (a^4) :=
  h.squared.squared.changeVal (by ring)
lemma Hom.pval (hu : Hom w x y n e p (a*t)) (ha : Hom w x y n e r a) (f : Poly4) :
    Hom w x y (quad n) (quad e) (poly p r f) (a^4*D*Poly4.val t f) := by
  have h := ((((ha.scale f.a).add (hu.scale f.b)).mul ha).add (hu.squared.scale f.c)).mul ha.squared
  have g := ((ha.scale f.d).add (hu.scale f.e)).mul (hu.squared.mul hu)
  rw [show n + (dbl n + n) = n+n + dbl n by unfold dbl; omega,
      show e + (dbl e + e) = e+e + dbl e by unfold dbl; omega] at g
  apply (h.add g).changeVal
  unfold Poly4.val
  have := d_pos.ne'
  field_simp; ring

structure Axis (w : ℕ) (x y : ℝ) (n e stride : ℕ) (q : Sub) (t : ℝ) : Prop where
  u : Hom w x y n e (coord w stride q) ((q.d:ℝ)*t)
  a : Hom w x y n e (common w stride q) (q.d:ℝ)

lemma mkAxis (hq : 0 < q.d)
    (h : Hom w x y n e (packedAxis w 0) (1-t))
    (h' : Hom w x y n e (packedAxis w stride) t) :
    Axis w x y n e stride q (q.atPt t) := by
  constructor
  · apply ((h.scale q.i).add (h'.scale (q.i+1:ℕ))).changeVal
    unfold Sub.atPt; push_cast
    have hd : (0:ℝ) < q.d := by exact_mod_cast hq
    field_simp; ring
  · apply ((h.add h').scale q.d).changeVal
    push_cast; ring
lemma xAxis (w) (x y : ℝ) (hq : 0 < q.d) : Axis w x y 1 0 1 q (q.atPt x) := by
  apply mkAxis hq
  · simpa [packedAxis,slot,wt] using
      Hom.mono (w:=w) (x:=x) (y:=y) 1 0 0 (by decide : 0 ≤ 1) (le_refl 0)
  · simpa [packedAxis,slot,wt] using
      Hom.mono (w:=w) (x:=x) (y:=y) 1 1 0 (le_refl 1) (le_refl 0)
lemma yAxis (w) (x y : ℝ) (hq : 0 < q.d) : Axis w x y 0 1 17 q (q.atPt y) := by
  apply mkAxis hq
  · simpa [packedAxis,slot,wt] using
      Hom.mono (w:=w) (x:=x) (y:=y) 1 0 0 (le_refl 0) (by decide : 0 ≤ 1)
  · simpa [packedAxis,slot,wt] using
      Hom.mono (w:=w) (x:=x) (y:=y) 1 0 1 (le_refl 0) (le_refl 1)

structure RowRep (w : ℕ) (x y : ℝ) (n e : ℕ) (f : Row Pack) (g : Row ℝ) (A : ℝ) : Prop where
  b : Hom w x y n e f.b (A*g.b)
  t : Hom w x y n e f.t (A*g.t)
  a : ∀ j, Hom w x y n e (f.a j) (A*g.a j)
  p : Hom w x y n e f.p (A*g.p)
  d : Hom w x y n e f.d (A*g.d)
  v : ∀ i, Hom w x y n e (f.v i) (A*g.v i)
  u : ∀ i, Hom w x y n e (f.u i) (A*g.u i)

lemma Axis.row (h : Axis w x y n e stride q t) (d : Patch) :
    RowRep w x y (quad n) (quad e) (cutrow w stride q d) (d.pt t).r q.A := by
  have g := h.u.pval h.a
  exact ⟨g _, g _, fun _ => g _, g _, g _, fun _ => g _, fun _ => g _⟩
structure LiftRep (w : ℕ) (x y : ℝ) (n e : ℕ) (f : Lift) (l : Atom) (A H : ℝ) : Prop where
  j : f.j = l.j
  r : RowRep w x y (quad n) (quad e) f.r l.r A
  a : Hom w x y (quad n) (quad e) f.a A
  h : Hom w x y (dbl n) (dbl e) f.h H
  c : Hom w x y (dbl n) (dbl e) f.c (H*l.c)
  s : Hom w x y (dbl n) (dbl e) f.s (H*l.s)
  p : Hom w x y (quad (dbl n)) (quad (dbl e)) f.p (H^4*l.p)
  q : Hom w x y (quad (dbl n)) (quad (dbl e)) f.q (H^4*l.q)

lemma turns {H : ℝ} (hc : Hom w x y n e p (H*a)) (hs : Hom w x y n e r (H*b)) (j : Fin 4) :
    Hom w x y n e (turn j p r).1 (H*(turn j a b).1) ∧
    Hom w x y n e (turn j p r).2 (H*(turn j a b).2) := by
  have hn := hc.neg.changeVal (show -(H*a) = H*(-a) by ring)
  have hm := hs.neg.changeVal (show -(H*b) = H*(-b) by ring)
  unfold turn
  split_ifs
  · exact ⟨hc,hs⟩
  · exact ⟨hm,hc⟩
  · exact ⟨hn,hm⟩
  · exact ⟨hs,hn⟩

lemma Axis.realize (h : Axis w x y n e stride q t) (d : Patch) :
    LiftRep w x y n e (lift w stride q d) (d.pt t) q.A (q.H (d.pt t)) := by
  let L := d.pt t
  have hz := ((h.a.scale d.lo).add (h.u.scale (d.hi-d.lo))).changeVal
    (b:=(q.d:ℝ)*1000*L.x) (by simp only [L,Patch.pt,Int.cast_sub]; ring)
  have hh := ((h.a.squared.scale 4000000).add hz.squared).changeVal
    (b:=q.H L) (by unfold Sub.H chartD; push_cast; ring)
  have hc := ((h.a.squared.scale 4000000).sub hz.squared).changeVal
    (b:=q.H L*L.co) (by
      unfold Sub.H Atom.co
      have := (chartD_pos L.x).ne'
      push_cast; field_simp; unfold chartC; ring)
  have hs := ((h.a.mul hz).scale 4000).changeVal
    (b:=q.H L*L.si) (by
      unfold Sub.H Atom.si
      have := (chartD_pos L.x).ne'
      push_cast; field_simp; ring)
  have ht := turns hc hs L.j
  refine ⟨rfl,h.row d,h.a.pow4.scale D,hh,ht.1,ht.2,?_,?_⟩
  · apply ((hc.mul hs).mul (hc.squared.sub hs.squared)).changeVal
    change _ = q.H L ^ 4*L.p
    unfold Atom.p; ring
  · apply (hc.squared.mul hs.squared).changeVal
    change _ = q.H L ^ 4*L.q
    unfold Atom.q; ring
end
end Kuramoto.Near
