import Kuramoto.Envelope.Free

/-! PROVED. Dense kernel terms, including the cross term of the Hessian. -/
namespace Kuramoto.Middle.Homogeneous.Dense
open Kuramoto.Near Mu0 RPoly Finset Kuramoto.Envelope
variable {n r : ℕ} (p : Packet n r) (q a : Piece)

def beta (q : Piece) := mul (sqP (X q)) (poly q.b)
def torque (q : Piece) := add (neg (X q)) (mul (sqP (X q)) (poly q.t))
def diagP := gramSq p.G (V q)
def scalarL : List P :=
  [mul (beta q) (O q), O q, mul (torque q) (cosN q), mul (torque q) (sinN q),
   cosN q,sinN q,mul (diagP p q) (cosN q),mul (diagP p q) (sinN q),cosN q,sinN q]
def scalarR : List P :=
  [neg (O q),neg (mul (beta q) (O q)),neg (sinN q),cosN q,
   mul (torque q) (sinN q),neg (mul (torque q) (cosN q)),
   neg (cosN q),neg (sinN q),neg (mul (diagP p q) (cosN q)),neg (mul (diagP p q) (sinN q))]
def crossL (n : ℕ) (q : Piece) (f : P) :=
  List.ofFn fun i : Fin n => scale 2 (mul (V q i) f)
def crossR (f : P) := List.ofFn fun i => mul (column p.G (V q) i) f
def kernelL := scalarL p q ++ (crossL n q (cosN q) ++ crossL n q (sinN q))
def kernelR := scalarR p q ++ (crossR p q (cosN q) ++ crossR p q (sinN q))

noncomputable section
variable (u v : ℝ)
def inner (l b : Atom) := Gram.form p.G (fun i => l.r.v i) (fun i => b.r.v i)
lemma ev_beta : ev (beta q) u = (atom p q u).r.b := by
  rw [beta,ev_mul,ev_sq,ev_X,ev_poly]
  rfl
lemma ev_torque : ev (torque q) u = (atom p q u).r.t := by
  rw [torque,ev_add,ev_neg,ev_mul,ev_sq,ev_X,ev_poly]
  rfl
lemma ev_diag : ev (diagP p q) u = inner p (atom p q u) (atom p q u) := by
  simp only [diagP,ev_gramSq,ev_V p,inner]

lemma distance (hc : checked p = true) (l b : Atom) :
    hessian p l b = inner p l l + inner p b b - 2*inner p l b := by
  simp only [checked,Bool.and_eq_true] at hc
  unfold inner hessian
  rw [Gram.distance hc.1.1.1,Gram.product hc.1.1.1,Gram.product hc.1.1.1,Gram.product hc.1.1.1,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma cross_identity (f g : P) :
    product n (crossL n q f) (crossR p a g) u v =
    2*ev f u*ev g v*inner p (atom p q u) (atom p a v) := by
  unfold crossL crossR inner
  simp_rw [← ev_V p]
  rw [product_fn,← ev_form,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ev_scale,ev_mul,ev_mul]
  push_cast
  ring

lemma scalar_identity :
    product 10 (scalarL p q) (scalarR p a) u v =
    let l := atom p q u
    let b := atom p a v
    ev (O q) u*ev (O a) v*
      (-(l.r.b+b.r.b+(l.r.t-b.r.t)*(l.c*b.s-l.s*b.c)
        +(inner p l l+inner p b b)*(l.c*b.c+l.s*b.s))) := by
  simp only [product,sum_range_succ,scalarL,scalarR,List.getD_cons_zero,List.getD_cons_succ,
    range_zero,sum_empty,ev_neg,ev_mul,ev_beta p,ev_torque p,ev_diag,
    (ev_cs p q u).1,(ev_cs p q u).2,(ev_cs p a v).1,(ev_cs p a v).2]
  ring

lemma kernel_identity (hc : checked p = true) :
    product (10+(n+n)) (kernelL p q) (kernelR p a) u v =
    ev (O q) u*ev (O a) v*(-kern p (atom p q u) (atom p a v)) := by
  have h1 : (scalarL p q).length = 10 := rfl
  have h2 : (scalarR p a).length = 10 := rfl
  have h3 : (crossL n q (cosN q)).length = n := List.length_ofFn
  have h4 : (crossR p a (cosN a)).length = n := List.length_ofFn
  rw [kernelL,kernelR,product_append h1 h2,scalar_identity,
      product_append h3 h4,cross_identity,cross_identity,
      (ev_cs p q u).1,(ev_cs p q u).2,(ev_cs p a v).1,(ev_cs p a v).2,
      kern,distance p hc]
  ring
end
end Kuramoto.Middle.Homogeneous.Dense
