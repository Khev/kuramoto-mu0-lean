import Kuramoto.Near.Wide
namespace Kuramoto.Near.Cone
abbrev Poly := List ℤ
structure Chart where
  j : Fin 4
  d : ℤ
  r : Row Poly

def ten (p : Pack) := sq (fourth p*p)
def five (p : Pack) := fourth p*p
def powP (p : Pack) : ℕ → Pack
  | 0 => K 1
  | n+1 => powP p n*p
def evalP (u a : Pack) (f : Poly) : ℕ → Pack
  | 0 => K (f.getD 0 0)
  | n+1 => evalP u a f n*a + powP u (n+1)*K (f.getD (n+1) 0)

def up (u a : Pack) (p : Chart) : Lift :=
  let v := fun f => evalP u a f 10
  let z := fun f => evalP u a f 5
  let r := p.r
  let f := (⟨v r.b,v r.t,fun j => v (r.a j),v r.p,v r.d,
    fun i => z (r.v i),fun i => z (r.u i)⟩ : Row Pack)
  let h := sq a*K 4 + sq u
  let c := sq a*K 4 - sq u
  let s := a*u*K 4
  let t := turn p.j c s
  ⟨p.j,f,five a*K p.d,h,t.1,t.2,c*s*(sq c-sq s),sq c*sq s⟩

def side (l r : Lift) : Pack :=
  ((l.r.b*K floorNum - l.r.a r.j*K den)*fourth r.h +
    (l.r.p*r.p + l.r.d*r.q)*K den)*sq r.a*fourth l.h
def major (l r : Lift) : Pack :=
  side l r + side r l -
    dot 12 l.r.u r.r.u*l.a*r.a*fourth l.h*fourth r.h*K den
def cost (l r : Lift) : Pack :=
  let v := dot 19 l.r.v l.r.v*sq r.a + dot 19 r.r.v r.r.v*sq l.a -
    dot 19 l.r.v r.r.v*l.a*r.a*K 2
  let t := l.r.t*sq r.a-r.r.t*sq l.a
  let b := l.r.b*sq r.a+r.r.b*sq l.a
  (b*l.h*r.h + t*(l.c*r.s-l.s*r.c) + v*(l.c*r.c+l.s*r.s))*
    (sq l.h*l.h)*(sq r.h*r.h)*K den
def check (w : ℕ) (k : ℤ) (x y : Sub) (p q : Chart) : Bool :=
  let u := coord w 1 x*K k
  let a := common w 1 x*K 1000
  let b := common w 37 y
  let z := coord w 37 y*K 2 - b
  let l := up u a p
  let r := up (u*z) (a*b) q
  let f := major l r
  Hom.accept w 703 f && Hom.accept w 703 (f-cost l r)
def tested (w : ℕ) (k : ℤ) (p q : Chart) (t : Tree) :=
  test (fun x y => check w k x y p q) t
end Kuramoto.Near.Cone
