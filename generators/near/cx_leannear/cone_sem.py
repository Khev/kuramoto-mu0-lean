from cone_init import out
r=(out/'Realize.lean').read_text()
p=(out/'Pair.lean').read_text()
s='''import Kuramoto.Near.Cone
namespace Kuramoto.Near.Cone
open Mu0 Finset
noncomputable section
'''+r[r.index('variable {w'):r.index('lemma Hom.pval')]+r[r.index('structure Axis'):r.index('structure RowRep')].replace(' 17 ',' 37 ')+r[r.index('lemma turns'):r.index('lemma Axis.realize')]+'''
def deg (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => deg a k + a
lemma deg_mul (a b : ℕ) : deg a b = b*a := by
  induction b with
  | zero => simp [deg]
  | succ k ih => rw [deg,ih,Nat.succ_mul]
def fval (t : ℝ) (f : Poly) (d : ℕ) :=
  ∑ i ∈ range (d+1), ((f.getD i 0:ℤ):ℝ)*t^i
def Chart.pt (p : Chart) (t : ℝ) : Atom :=
  let ev (f : Poly) := fval t f 10 / (p.d:ℝ)^2
  let vec (f : Poly) := fval t f 5 / p.d
  ⟨p.j,t,⟨ev p.r.b,ev p.r.t,fun j => ev (p.r.a j),ev p.r.p,ev p.r.d,
    fun i => vec (p.r.v i),fun i => vec (p.r.u i)⟩⟩
lemma Hom.power (h : Hom w x y n e p a) (d : ℕ) :
    Hom w x y (deg n d) (deg e d) (powP p d) (a^d) := by
  induction d with
  | zero => simpa [powP,deg] using Hom.const (w:=w) (x:=x) (y:=y) 1
  | succ k ih => rw [powP,deg,deg,pow_succ]; exact ih.mul h

lemma Hom.eval (hu : Hom w x y n e p (a*t)) (ha : Hom w x y n e r a) (f : Poly) (d : ℕ) :
    Hom w x y (deg n d) (deg e d) (evalP p r f d) (a^d*fval t f d) := by
  induction d with
  | zero => simpa [evalP,deg,fval] using Hom.const (w:=w) (x:=x) (y:=y) (f.getD 0 0)
  | succ k ih =>
    rw [evalP]
    apply ((ih.mul ha).add ((hu.power (k+1)).scale _)).changeVal
    unfold fval; rw [sum_range_succ _ (k+1),mul_pow]; ring
def A (a : ℝ) (p : Chart) := a^5*p.d
def H (a t : ℝ) := 4*a^2*chartD t
structure LiftRep (w : ℕ) (x y : ℝ) (n e : ℕ) (f : Lift) (l : Atom) (A H : ℝ) : Prop where
  j : f.j = l.j
  b : Hom w x y (deg n 10) (deg e 10) f.r.b (A^2*l.r.b)
  t : Hom w x y (deg n 10) (deg e 10) f.r.t (A^2*l.r.t)
  a : ∀ j, Hom w x y (deg n 10) (deg e 10) (f.r.a j) (A^2*l.r.a j)
  p : Hom w x y (deg n 10) (deg e 10) f.r.p (A^2*l.r.p)
  d : Hom w x y (deg n 10) (deg e 10) f.r.d (A^2*l.r.d)
  v : ∀ i, Hom w x y (deg n 5) (deg e 5) (f.r.v i) (A*l.r.v i)
  u : ∀ i, Hom w x y (deg n 5) (deg e 5) (f.r.u i) (A*l.r.u i)
  amp : Hom w x y (deg n 5) (deg e 5) f.a A
  h : Hom w x y (dbl n) (dbl e) f.h H
  c : Hom w x y (dbl n) (dbl e) f.c (H*l.c)
  s : Hom w x y (dbl n) (dbl e) f.s (H*l.s)
  pm : Hom w x y (quad (dbl n)) (quad (dbl e)) f.p (H^4*l.p)
  qm : Hom w x y (quad (dbl n)) (quad (dbl e)) f.q (H^4*l.q)

lemma realize (hz : Hom w x y n e p (a*t)) (ha : Hom w x y n e r a)
    (d : Chart) (hd : 0 < d.d) :
    LiftRep w x y n e (up p r d) (d.pt t) (A a d) (H a t) := by
  have hp : (0:ℝ) < d.d := by exact_mod_cast hd
  have e10 (f : Poly) := (hz.eval ha f 10).changeVal
    (b:=(A a d)^2*(fval t f 10/(d.d:ℝ)^2)) (by unfold A; field_simp)
  have e5 (f : Poly) := (hz.eval ha f 5).changeVal
    (b:=A a d*(fval t f 5/d.d)) (by unfold A; field_simp)
  have ha5 : Hom w x y (deg n 5) (deg e 5) (five r*K d.d) (A a d) := by
    have he := ((ha.pow4.mul ha).scale d.d).changeVal (b:=A a d) (by unfold A; ring)
    rw [show deg n 5 = quad n+n by simp [deg,quad,dbl,add_assoc], show deg e 5 = quad e+e by simp [deg,quad,dbl,add_assoc]]
    exact he
  have hh := ((ha.squared.scale 4).add hz.squared).changeVal
    (b:=H a t) (by unfold H chartD; push_cast; ring)
  have hc := ((ha.squared.scale 4).sub hz.squared).changeVal
    (b:=H a t*(d.pt t).co) (by
      change _ = H a t*(chartC t/chartD t)
      unfold H; have := (chartD_pos t).ne'
      push_cast; field_simp; unfold chartC; ring)
  have hs := ((ha.mul hz).scale 4).changeVal
    (b:=H a t*(d.pt t).si) (by
      change _ = H a t*(t/chartD t)
      unfold H; have := (chartD_pos t).ne'
      push_cast; field_simp)
  have ht := turns hc hs d.j
  refine ⟨rfl,e10 _,e10 _,fun _ => e10 _,e10 _,e10 _,fun _ => e5 _,fun _ => e5 _,ha5,hh,ht.1,ht.2,?_,?_⟩
  · apply ((hc.mul hs).mul (hc.squared.sub hs.squared)).changeVal
    change _ = H a t ^ 4*(d.pt t).p
    unfold Atom.p; ring
  · apply (hc.squared.mul hs.squared).changeVal
    change _ = H a t ^ 4*(d.pt t).q
    unfold Atom.q; ring
end
end Kuramoto.Near.Cone
'''
(out/'ConeReal.lean').write_text(s)
