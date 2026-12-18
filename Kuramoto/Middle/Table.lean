import Kuramoto.Middle.Pair
namespace Kuramoto.Middle
open Kuramoto.Near

noncomputable def threshold (k : ℤ) : ℝ := k/1000000
noncomputable def corner (k : ℤ) (r : Row ℝ) (j : Fin 4) (z : ℝ) :=
  threshold k*(∑ a, r.a a) - (4*threshold k-1)*r.a j - r.d*z
noncomputable def charge (k : ℤ) (a b : Atom) (z : ℝ) :=
  corner k a.r (a.j-b.j) z + corner k b.r (b.j-a.j) z
noncomputable def sqZ (l : ℤ) : ℝ := ((l:ℝ)/10000)^2
def massPrice (r : Row Pack) (j : Fin 4) (k z : ℤ) :=
  (r.a 0 + r.a 1 + r.a 2 + r.a 3)*K (100*k) -
    r.a j*K (400*k-100000000) - r.d*K z
def scalarCheck (w : ℕ) (q : Sub) (p r : Patch) (k z : ℤ) :=
  let f := cutrow w 1 q p
  let g := cutrow w 1 q r
  Hom.accept w 5 (massPrice f (p.j-r.j) k z + massPrice g (r.j-p.j) k z -
    fourth (common w 1 q))

structure Tests where
  pair : Tree
  lo : Tree
  hi : Tree
def packedTest (k l h : ℤ) (p q : Patch) (t : Tests) : Bool :=
  test (fun x y => pairCheck 960 x y p q) t.pair &&
    (if p.lo == q.lo && p.hi == q.hi then
      test (fun x _ => scalarCheck 300 x p q k (l*l)) t.lo &&
      test (fun x _ => scalarCheck 300 x p q k (h*h)) t.hi
    else true)
def sweep (k l h : ℤ) (p : Patch) : List Patch → List Tests → Bool
  | [], [] => true
  | q::qs, t::ts => packedTest k l h p q t && sweep k l h p qs ts
  | _, _ => false
def rowOK (k l h : ℤ) (p : Patch) (qs : List Patch) : Prop :=
  ∃ t ts, test (fun x _ => bCheck 300 x p) t = true ∧ sweep k l h p (p::qs) ts = true

def Verified (k l h : ℤ) : List Patch → Prop
  | [] => True
  | p::qs => rowOK k l h p qs ∧ Verified k l h qs
end Kuramoto.Middle
