import LeanBench.Trie
import Lean.Elab.Tactic.Decide

/-! PROVED: pure exact integer checkers for the compiled rational SDP benchmark.
All denominators are cleared by positive integers outside the cone. The factor
vectors are integer Gram witnesses. No floating point or native evaluation is used.
The raw Fourier-row/fiber semantic bridge is outside this arithmetic benchmark. -/
namespace LeanBench
open LeanBench.Trie
abbrev Lin := List (Int × Nat)
abbrev Row := List Int × List (List Int) × List Lin

def zeroT : T → Bool
  | .nil => true
  | .bk _ c t => (c == 0) && zeroT t
  | .nd l r => zeroT l && zeroT r

/-- The Paper 2 dot-product Gram contraction, keeping each factor structural. -/
def addPairs (s : Int) (u : List Int) : List (List Int) → List Lin → T → (T → Bool) → Bool
  | v :: vs, h :: hs, t, K => forceI (s * dot u v) fun z =>
      addLin z h t fun t => addPairs 2 u vs hs t K
  | [], [], t, K => K t
  | _, _, _, _ => false

def addRows : List Row → T → (T → Bool) → Bool
  | [], t, K => K t
  | (u,vs,hs) :: rs, t, K => addPairs 1 u vs hs t fun t => addRows rs t K

def checkRows (L : Lin) (rs : List Row) : Bool :=
  addLin (-1) L .nil fun t => addRows rs t zeroT

/-- An explicit integer Gram row: VᵀV, with diagonal/off-diagonal symmetry weights. -/
def dots (s : Int) (u : List Int) : List (List Int) → List Int
  | [] => []
  | v :: vs => (s * dot u v) :: dots 2 u vs

def checkGram (u : List Int) (vs : List (List Int)) (w : List Int) : Bool :=
  dots 1 u vs == w

def checkGramRows : List (List Int × List (List Int) × List Int) → Bool
  | [] => true
  | (u,vs,w) :: rs => checkGram u vs w && checkGramRows rs

/-- Contract a Gram matrix whose factor identity is checked separately. -/
def addWeights : List Int → List Lin → T → (T → Bool) → Bool
  | z :: zs, h :: hs, t, K => addLin z h t fun t => addWeights zs hs t K
  | [], [], t, K => K t
  | _, _, _, _ => false

def addExplicit : List (List Int × List Lin) → T → (T → Bool) → Bool
  | [], t, K => K t
  | (w,h) :: rs, t, K => addWeights w h t fun t => addExplicit rs t K

def checkExplicit (L : Lin) (rs : List (List Int × List Lin)) : Bool :=
  addLin (-1) L .nil fun t => addExplicit rs t zeroT

def addForms : List (Int × Lin) → T → (T → Bool) → Bool
  | [], t, K => K t
  | (z,h) :: rs, t, K => addLin z h t fun t => addForms rs t K

def checkForms (L : Lin) (rs : List (Int × Lin)) : Bool :=
  addLin (-1) L .nil fun t => addForms rs t zeroT

def nonnegative (ws : List Int) : Bool := ws.all fun w => decide (0 ≤ w)

end LeanBench
