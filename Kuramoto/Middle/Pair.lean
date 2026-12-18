import Kuramoto.Near.Integration
namespace Kuramoto.Middle
open Kuramoto.Near Finset
def cost (l r : Lift) : Pack :=
  let v := dot 23 l.r.v l.r.v*sq r.a + dot 23 r.r.v r.r.v*sq l.a -
    dot 23 l.r.v r.r.v*l.a*r.a*K 2
  let t := (l.r.t*r.a-r.r.t*l.a)*l.a*r.a
  let b := (l.r.b*r.a+r.r.b*l.a)*l.a*r.a
  (b*l.h*r.h + t*(l.c*r.s-l.s*r.c) + v*(l.c*r.c+l.s*r.s))*
    (sq l.h*l.h)*(sq r.h*r.h)*K den
def pairCheck (w : ℕ) (x y : Sub) (p q : Patch) : Bool :=
  let l := lift w 1 x p
  let r := lift w 17 y q
  let a := major l r
  Hom.accept w 289 a && Hom.accept w 289 (a-cost l r)


noncomputable def kern (l r : Atom) : ℝ :=
  l.r.b+r.r.b+(l.r.t-r.r.t)*(l.c*r.s-l.s*r.c) +
    (∑ i ∈ range 23, (l.r.v i-r.r.v i)^2)*(l.c*r.c+l.s*r.s)
def PairGood (l r : Atom) : Prop := 0 ≤ envelope l r ∧ kern l r ≤ envelope l r
lemma PairGood.swap {l r : Atom} (h : PairGood l r) : PairGood r l := by
  have he : envelope r l = envelope l r := by
    unfold envelope; rw [add_comm]; congr 1
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hk : kern r l = kern l r := by
    unfold kern; simp_rw [sub_sq_comm (r.r.v _) (l.r.v _)]; ring
  unfold PairGood; rw [he,hk]; exact h
noncomputable section
variable {w n e k j : ℕ} {x y A B H G : ℝ} {f g : Lift} {l r : Atom}
variable (hl : LiftRep w x y 1 0 f l A H) (hr : LiftRep w x y 0 1 g r B G)
include hl hr
lemma costRep : Hom w x y 16 16 (cost f g) (scl A B H G*kern l r) := by
  have h1 := (Hom.dotProd hl.r.v hl.r.v 23).mul hr.a.squared
  have h2 := (Hom.dotProd hr.r.v hr.r.v 23).mul hl.a.squared
  have h3 := (((Hom.dotProd hl.r.v hr.r.v 23).mul hl.a).mul hr.a).scale 2
  have hv := (h1.add h2).sub h3
  have ht := (((hl.r.t.mul hr.a).sub (hr.r.t.mul hl.a)).mul hl.a).mul hr.a
  have hb := (((hl.r.b.mul hr.a).add (hr.r.b.mul hl.a)).mul hl.a).mul hr.a
  have ht' := ht.mul ((hl.c.mul hr.s).sub (hl.s.mul hr.c))
  have hv' := hv.mul ((hl.c.mul hr.c).add (hl.s.mul hr.s))
  have h4 := (((hb.mul hl.h).mul hr.h).add ht').add hv'
  apply (((h4.mul (hl.h.squared.mul hl.h)).mul (hr.h.squared.mul hr.h)).scale den).changeVal
  have he : (∑ i ∈ range 23, (l.r.v i-r.r.v i)^2) =
      (∑ i ∈ range 23, l.r.v i*l.r.v i)+(∑ i ∈ range 23, r.r.v i*r.r.v i)-
      (∑ i ∈ range 23, l.r.v i*r.r.v i)*2 := by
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
end Kuramoto.Middle
