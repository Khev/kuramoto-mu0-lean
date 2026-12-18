import Kuramoto.Near.Realize

namespace Kuramoto.Near
open Finset
noncomputable section
variable {w n e k j : ℕ} {x y A B H G : ℝ}
  {f g : Lift} {l r : Atom}
lemma Hom.dotProd {u v : ℕ → Pack} {a b : ℕ → ℝ}
    (h : ∀ i, Hom w x y n e (u i) (A*a i))
    (h' : ∀ i, Hom w x y k j (v i) (B*b i)) (d : ℕ) :
    Hom w x y (n+k) (e+j) (dot d u v) (A*B*(∑ i ∈ range d, a i*b i)) := by
  induction d with
  | zero => simp only [dot, range_zero, sum_empty, mul_zero]; exact Hom.zero .. 
  | succ d ih =>
    apply (ih.add ((h d).mul (h' d))).changeVal
    rw [sum_range_succ]; ring

def scl (A B H G : ℝ) := A^2*B^2*H^4*G^4*den
lemma scl_pos (a : 0 < A) (b : 0 < B) (h : 0 < H) (g : 0 < G) :
    0 < scl A B H G := mul_pos (by positivity) den_pos
lemma Hom.degree {u : Pack} {v : ℝ} (h : Hom w x y n e u v) (h1 : n = k) (h2 : e = j) :
    Hom w x y k j u v := by subst k j; exact h

lemma sideRep (hl : LiftRep w x y n e f l A H) (hr : LiftRep w x y e n g r B G)
    (h : n+e = 1) : Hom w x y 16 16 (side f g) (scl A B H G*part l r) := by
  have h1 := ((hl.r.b.scale floorNum).sub ((hl.r.a g.j).scale den)).mul hr.h.pow4
  have h2 := (((hl.r.p.mul hr.p).add (hl.r.d.mul hr.q))).scale den
  have h3 := (((h1.add h2).mul hl.a).mul hr.a.squared).mul hl.h.pow4
  apply (h3.degree (k:=16) (j:=16) (by unfold quad dbl; omega) (by unfold quad dbl; omega)).changeVal
  rw [hr.j]; unfold part scl m den floorNum; push_cast; ring

variable (hl : LiftRep w x y 1 0 f l A H) (hr : LiftRep w x y 0 1 g r B G)
include hl hr
lemma majorRep : Hom w x y 16 16 (major f g) (scl A B H G*envelope l r) := by
  have h1 := sideRep hl hr rfl
  have h2 := sideRep hr hl rfl
  have h3 := (((((Hom.dotProd hl.r.u hr.r.u 12).mul hl.a).mul hr.a).mul
    hl.h.pow4).mul hr.h.pow4).scale den
  apply ((h1.add h2).sub h3).changeVal
  unfold envelope scl; ring

lemma costRep : Hom w x y 16 16 (cost f g) (scl A B H G*kern l r) := by
  have h1 := (Hom.dotProd hl.r.v hl.r.v 19).mul hr.a.squared
  have h2 := (Hom.dotProd hr.r.v hr.r.v 19).mul hl.a.squared
  have h3 := (((Hom.dotProd hl.r.v hr.r.v 19).mul hl.a).mul hr.a).scale 2
  have hv := (h1.add h2).sub h3
  have ht := (((hl.r.t.mul hr.a).sub (hr.r.t.mul hl.a)).mul hl.a).mul hr.a
  have hb := (((hl.r.b.mul hr.a).add (hr.r.b.mul hl.a)).mul hl.a).mul hr.a
  have ht' := ht.mul ((hl.c.mul hr.s).sub (hl.s.mul hr.c))
  have hv' := hv.mul ((hl.c.mul hr.c).add (hl.s.mul hr.s))
  have h4 := (((hb.mul hl.h).mul hr.h).add ht').add hv'
  apply (((h4.mul (hl.h.squared.mul hl.h)).mul (hr.h.squared.mul hr.h)).scale den).changeVal
  have he : (∑ i ∈ range 19, (l.r.v i-r.r.v i)^2) =
      (∑ i ∈ range 19, l.r.v i*l.r.v i)+(∑ i ∈ range 19, r.r.v i*r.r.v i)-
      (∑ i ∈ range 19, l.r.v i*r.r.v i)*2 := by
    rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intros; ring
  unfold kern scl
  rw [he]; push_cast; ring
omit hl hr
theorem pair_sound {p q : Patch} {t : Tree}
    (h : test (fun a b => pairCheck w a b p q) t = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, PairGood (p.pt x) (q.pt y) := by
  apply test_sound (P:=fun x y => PairGood (p.pt x) (q.pt y)) h
  intro a b ha hb he x hx y hy
  simp only [pairCheck, Bool.and_eq_true] at he
  have hf := (xAxis w x y ha).realize p
  have hg := (yAxis w x y hb).realize q
  have hm := majorRep hf hg
  have hc := costRep hf hg
  have h1 := hm.sound (by decide) (by decide : slot 16 16 < 289) hx hy he.1
  have h2 := (hm.sub hc).sound (by decide) (by decide : slot 16 16 < 289) hx hy he.2
  have hs := scl_pos (Sub.Apos ha) (Sub.Apos hb)
    (Sub.Hpos ha (p.pt (a.atPt x))) (Sub.Hpos hb (q.pt (b.atPt y)))
  exact ⟨nonneg_of_mul_nonneg_right h1 hs, le_of_mul_le_mul_left (sub_nonneg.mp h2) hs⟩
end
end Kuramoto.Near
