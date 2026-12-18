import Kuramoto.Near.Pack
/-! PROVED arithmetic API for the raw signed fields. All input polynomials
    have degree at most four, with common denominator 10^24. -/
namespace Kuramoto.Near
structure Poly4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving Inhabited
structure Row (α : Type) where
  b : α
  t : α
  a : Fin 4 → α
  p : α
  d : α
  v : ℕ → α
  u : ℕ → α

def Row.map {α β : Type} (f : α → β) (r : Row α) : Row β :=
  ⟨f r.b, f r.t, fun j => f (r.a j), f r.p, f r.d,fun i => f (r.v i),fun i => f (r.u i)⟩
structure Patch where
  j : Fin 4
  lo : ℤ
  hi : ℤ
  row : Row Poly4
def D : ℤ := 10^24
def den : ℤ := 10^16
def floorNum : ℤ := 6929077063695863
def sq (x : Pack) := x*x
def fourth (x : Pack) := sq (sq x)
def poly (u a : Pack) (p : Poly4) :=
  ((a*K p.a + u*K p.b)*a + sq u*K p.c)*sq a + (a*K p.d+u*K p.e)*(sq u*u)
def packedAxis (w i : ℕ) : Pack := ⟨radix w ^ i,1⟩
structure Sub where
  i : ℕ
  d : ℕ
def Sub.l (q : Sub) : Sub := ⟨2*q.i,2*q.d⟩
def Sub.r (q : Sub) : Sub := ⟨2*q.i+1,2*q.d⟩
def unitBox : Sub := ⟨0,1⟩
def coord (w stride : ℕ) (q : Sub) :=
  packedAxis w 0*K q.i+packedAxis w stride*K (q.i+1:ℕ)
def common (w stride : ℕ) (q : Sub) :=
  (packedAxis w 0+packedAxis w stride)*K q.d
def cutrow (w stride : ℕ) (q : Sub) (p : Patch) : Row Pack :=
  p.row.map (poly (coord w stride q) (common w stride q))
def turn {α} [Neg α] (j : Fin 4) (c s : α) : α × α :=
  if j = 0 then (c,s) else if j = 1 then (-s,c) else if j = 2 then (-c,-s) else (s,-c)
structure Lift where
  j : Fin 4
  r : Row Pack
  a : Pack
  h : Pack
  c : Pack
  s : Pack
  p : Pack
  q : Pack
def lift (w stride : ℕ) (box : Sub) (d : Patch) : Lift :=
  let u := coord w stride box
  let a := common w stride box
  let z := a*K d.lo + u*K (d.hi-d.lo)
  let h := sq a*K 4000000 + sq z
  let c := sq a*K 4000000 - sq z
  let s := a*z*K 4000
  let t := turn d.j c s
  ⟨d.j, cutrow w stride box d, fourth a*K D, h, t.1,t.2,c*s*(sq c-sq s),sq c*sq s⟩

def dot : ℕ → (ℕ → Pack) → (ℕ → Pack) → Pack
  | 0, _, _ => K 0
  | n+1, f, g => dot n f g + f n*g n

def side (l r : Lift) : Pack :=
  ((l.r.b*K floorNum - l.r.a r.j*K den)*fourth r.h +
    (l.r.p*r.p + l.r.d*r.q)*K den)*l.a*sq r.a*fourth l.h
def major (l r : Lift) : Pack :=
  side l r + side r l -
    dot 12 l.r.u r.r.u*l.a*r.a*fourth l.h*fourth r.h*K den

def cost (l r : Lift) : Pack :=
  let v := dot 19 l.r.v l.r.v*sq r.a + dot 19 r.r.v r.r.v*sq l.a -
    dot 19 l.r.v r.r.v*l.a*r.a*K 2
  let t := (l.r.t*r.a-r.r.t*l.a)*l.a*r.a
  let b := (l.r.b*r.a+r.r.b*l.a)*l.a*r.a
  (b*l.h*r.h + t*(l.c*r.s-l.s*r.c) + v*(l.c*r.c+l.s*r.s))*
    (sq l.h*l.h)*(sq r.h*r.h)*K den
def pairCheck (w : ℕ) (x y : Sub) (p q : Patch) : Bool :=
  let l := lift w 1 x p
  let r := lift w 17 y q
  let a := major l r
  Hom.accept w 289 a && Hom.accept w 289 (a-cost l r)

def massPrice (r : Row Pack) (j : Fin 4) (k z : ℤ) :=
  (r.a 0 + r.a 1 + r.a 2 + r.a 3)*K (10*k) -
    r.a j*K (40*k-1000000) - r.d*K z
def scalarCheck (w : ℕ) (q : Sub) (p r : Patch) (k z : ℤ) :=
  let f := cutrow w 1 q p
  let g := cutrow w 1 q r
  Hom.accept w 5 (massPrice f (p.j-r.j) k z + massPrice g (r.j-p.j) k z -
    fourth (common w 1 q))
def bCheck (w : ℕ) (q : Sub) (p : Patch) :=
  Hom.accept w 5 (cutrow w 1 q p).b

inductive Tree where
  | tip
  | left (a b : Tree)
  | right (a b : Tree)
  deriving Inhabited
def Tree.check (f : Sub → Sub → Bool) (x y : Sub) : Tree → Bool
  | tip => f x y
  | left a b => a.check f x.l y && b.check f x.r y
  | right a b => a.check f x y.l && b.check f x y.r
def test (f : Sub → Sub → Bool) (t : Tree) := t.check f unitBox unitBox
end Kuramoto.Near
