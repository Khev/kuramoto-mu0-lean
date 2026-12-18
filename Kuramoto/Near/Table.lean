import Kuramoto.Near.Arithmetic
namespace Kuramoto.Near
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
end Kuramoto.Near
