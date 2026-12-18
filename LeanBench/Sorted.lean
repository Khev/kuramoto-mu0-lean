import LeanBench.Checker
namespace LeanBench
open LeanBench.Trie

def entry (k : Nat) (c : Int) (L : Lin) (K : Lin → Bool) : Bool :=
  forceI c fun c =>
  if c == 0 then K L else
    match L with
    | [] => false
    | (d,j) :: ds => (k == j) && (c == d) && K ds

def addSorted : Nat → Int → Int → Lin → Lin → Lin → Bool
  | 0, _, _, a, b, L => a.isEmpty && b.isEmpty && L.isEmpty
  | n+1, p, q, [], [], L => L.isEmpty
  | n+1, p, q, (a,i)::as, [], L => entry i (p*a) L fun L => addSorted n p q as [] L
  | n+1, p, q, [], (b,j)::bs, L => entry j (q*b) L fun L => addSorted n p q [] bs L
  | n+1, p, q, (a,i)::as, (b,j)::bs, L =>
    if i == j then entry i (p*a+q*b) L fun L => addSorted n p q as bs L
    else if i < j then entry i (p*a) L fun L => addSorted n p q as ((b,j)::bs) L
    else entry j (q*b) L fun L => addSorted n p q ((a,i)::as) bs L

def checkAdd (p q : Int) (a b L : Lin) : Bool :=
  addSorted (a.length+b.length) p q a b L
end LeanBench
