import Init

/-!
# The certificate checker (pure functions, evaluated by the Lean kernel)

Index convention: an integer `a` with `|a| ≤ 32` is stored as the natural number `a + 32`.
A product of marks `ρ_r` is stored as a product of primes (one prime `P (r + 32)` per mark), so that
multiplying moments is multiplying natural numbers.  A moment is stored as one natural number
(`key`); conjugate and transposed moments get the same key.

The accumulating functions are written in continuation-passing style so that the kernel evaluates
eagerly (no chains of unevaluated terms).
-/

namespace LeanBench.Trie

/-- packed table of primes, 9 bits each -/
def primeTable : Nat := 77061559166111329516988257231344535858148870798786495043725345336811861304286075632706216637221680711215507063684258662621199455945097991501185463878457712887547740960622786355

/-- the prime coding mark `i - 32` (`P 32 = 1`, as `ρ_0 = 1`) -/
def P (i : Nat) : Nat := (primeTable >>> (9 * i)) % 512

/-- sparse linear form: a binary trie with buckets -/
inductive T where
  | nil : T
  | bk (k : Nat) (c : Int) (t : T) : T
  | nd (l r : T) : T

def forceN (n : Nat) (K : Nat → Bool) : Bool :=
  match n with
  | 0 => K 0
  | m + 1 => K (Nat.succ m)

def forceI (n : Int) (K : Int → Bool) : Bool :=
  match n with
  | .ofNat m => forceN m fun m => K (.ofNat m)
  | .negSucc m => forceN m fun m => K (.negSucc m)

def insB (k : Nat) (c : Int) : T → (T → Bool) → Bool
  | .bk k' c' t, K => bif Nat.beq k k' then forceI (c' + c) fun x => K (.bk k' x t)
      else insB k c t fun t' => K (.bk k' c' t')
  | .nil, K => forceI c fun x => K (.bk k x .nil)
  | .nd l r, K => forceI c fun x => K (.bk k x (.nd l r))

def ins (k : Nat) (c : Int) : Nat → Nat → T → (T → Bool) → Bool
  | 0, _, t, K => insB k c t K
  | n + 1, h, .nil, K => bif Nat.beq (h % 2) 0 then ins k c n (h / 2) .nil fun l => K (.nd l .nil)
      else ins k c n (h / 2) .nil fun r => K (.nd .nil r)
  | n + 1, h, .nd l r, K => bif Nat.beq (h % 2) 0 then ins k c n (h / 2) l fun l => K (.nd l r)
      else ins k c n (h / 2) r fun r => K (.nd l r)
  | _ + 1, _, .bk k' c' t, K => insB k c (.bk k' c' t) K

/-- add `z *` (linear form) to the accumulator -/
def addLin (z : Int) : List (Int × Nat) → T → (T → Bool) → Bool
  | [], t, K => K t
  | (c, k) :: L, t, K => forceN k fun k => ins k (z * c) 10 (k % 1021) t fun t => addLin z L t K

/-- upper bound of a linear form in quantities of absolute value `≤ 1` (key 2 is the constant 1) -/
def T.bound : T → Int
  | .nil => 0
  | .bk k c t => (bif Nat.beq k 2 then c else (Int.natAbs c : Int)) + t.bound
  | .nd l r => l.bound + r.bound

def isNeg : Int → Bool
  | .negSucc _ => true
  | .ofNat _ => false

def bmin (a b : Nat) : Nat := bif Nat.ble a b then a else b

/-- key of the vertex moment -/
def keyX (m mb : Nat) : Nat := bmin (m * 2) (mb * 2)

def raw (a b m : Nat) : Nat := (m * 16384 + (a * 128 + b)) * 2 + 1

/-- key of the edge moment -/
def keyN (a b m mb : Nat) : Nat :=
  bmin (bmin (raw a b m) (raw b a m)) (bmin (raw (64 - a) (64 - b) mb) (raw (64 - b) (64 - a) mb))

/-- a feature: edge/vertex indices `a b`, marks (as a prime product and its conjugate), and a row of
the integer factor of the dual matrix -/
structure Ft where
  a : Nat
  b : Nat
  r : Nat
  m : Nat
  mb : Nat
  u : List Int

inductive Blk where
  | pg
  | deg (p q : Nat)
  | hess
  | diag
  | edge (sg : Int)
  | compl (sg : Int)

/-- the linear form of a Gram entry (times the self-conjugate mark product `e`) -/
def ent (e : Nat) (f g : Ft) : Blk → List (Int × Nat)
  | .pg => [(1, keyX (e * (f.mb * g.m)) (e * (f.m * g.mb)))]
  | .deg p q =>
    [((q : Int), keyN (g.a + 32 - f.a) 32 (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (-(p : Int), keyX (P (g.a + 32 - f.a) * (e * (f.mb * g.m)))
        (P (64 - (g.a + 32 - f.a)) * (e * (f.m * g.mb))))]
  | .diag =>
    [(1, keyN (g.a + 32 - f.a + 1) 31 (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (1, keyN (g.a + 32 - f.a - 1) 33 (e * (f.mb * g.m)) (e * (f.m * g.mb)))]
  | .hess =>
    [(1, keyN (g.a + 32 - f.a + 1) 31 (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (1, keyN (g.a + 32 - f.a - 1) 33 (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (-1, keyN (65 - f.a) (g.a - 1) (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (-1, keyN (63 - f.a) (g.a + 1) (e * (f.mb * g.m)) (e * (f.m * g.mb)))]
  | .edge sg =>
    [(1, keyN (g.a + 32 - f.a) (g.b + 32 - f.b) (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (sg, keyN (g.b + 32 - f.a) (g.a + 32 - f.b) (e * (f.mb * g.m)) (e * (f.m * g.mb)))]
  | .compl sg =>
    [(1, keyX (P (g.a + 32 - f.a) * (P (g.b + 32 - f.b) * (e * (f.mb * g.m))))
        (P (64 - (g.a + 32 - f.a)) * (P (64 - (g.b + 32 - f.b)) * (e * (f.m * g.mb))))),
     (sg, keyX (P (g.b + 32 - f.a) * (P (g.a + 32 - f.b) * (e * (f.mb * g.m))))
        (P (64 - (g.b + 32 - f.a)) * (P (64 - (g.a + 32 - f.b)) * (e * (f.m * g.mb))))),
     (-1, keyN (g.a + 32 - f.a) (g.b + 32 - f.b) (e * (f.mb * g.m)) (e * (f.m * g.mb))),
     (-sg, keyN (g.b + 32 - f.a) (g.a + 32 - f.b) (e * (f.mb * g.m)) (e * (f.m * g.mb)))]

/-- A polynomial in the nonnegative invariants R_k = |rho_(k-32)|².
Each term carries an integer coefficient and a list of invariant indices. -/
abbrev Poly := List (Int × List Nat)

def mono : List Nat → Nat
  | [] => 1
  | k :: ks => P k * P (64-k) * mono ks

def poly (h : Poly) : List (Int × Nat) := h.map fun x => (x.1, mono x.2)

def polyOK (h : Poly) : Bool := h.all fun x => x.2.all fun k => Nat.ble k 64

/-- Expand a product of polynomial localizers; no signs are assumed for coefficients. -/
def expand : List Poly → List (Int × Nat)
  | [] => [(1, 1)]
  | h :: hs => (poly h).flatMap fun x => (expand hs).map fun y => (x.1*y.1, x.2*y.2)

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- add `z * (Σ c e) * entry` -/
def addEnt (b : Blk) (z : Int) (f g : Ft) : List (Int × Nat) → T → (T → Bool) → Bool
  | [], t, K => K t
  | (c, e) :: ex, t, K => addLin (z * c) (ent e f g b) t fun t => addEnt b z f g ex t K

def addRow (b : Blk) (ex : List (Int × Nat)) (f : Ft) : List Ft → T → (T → Bool) → Bool
  | [], t, K => K t
  | g :: gs, t, K => forceI (2 * dot f.u g.u) fun z =>
      addEnt b z f g ex t fun t => addRow b ex f gs t K

def addBlk (b : Blk) (ex : List (Int × Nat)) : List Ft → T → (T → Bool) → Bool
  | [], t, K => K t
  | f :: gs, t, K => forceI (dot f.u f.u) fun z =>
      addEnt b z f f ex t fun t => addRow b ex f gs t fun t => addBlk b ex gs t K

/-- unpack a row of the factor: `len` digits in base `2^128`, each offset by `2^127` -/
def unpack : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, N => Int.subNatNat (N % 340282366920938463463374607431768211456) 170141183460469231731687303715884105728
      :: unpack n (N / 340282366920938463463374607431768211456)

/-- the index ranges for which the entry formulas are exact -/
def inRange (a : Nat) : Bool := Nat.ble 17 a && Nat.ble a 47

/-- build the features of a block from the raw rows `(a, b, r, len, packed row)`;
for phase blocks `a, b` are the two marks, otherwise `r` is the mark -/
def mkFts (pg : Bool) : List (Nat × Nat × Nat × Nat × Nat) → (List Ft → Bool) → Bool
  | [], K => K []
  | (a, b, r, n, N) :: L, K =>
    (inRange a && (inRange b && inRange r)) &&
    (forceN (bif pg then P a * P b else P r) fun m =>
     forceN (bif pg then P (64 - a) * P (64 - b) else P (64 - r)) fun mb =>
     mkFts pg L fun fs => K (⟨a, b, r, m, mb, unpack n N⟩ :: fs))

inductive Item where
  /-- Gram block: indices of the localizing factors, type, rows -/
  | gram (facs : List Nat) (b : Blk) (rows : List (Nat × Nat × Nat × Nat × Nat))
  /-- torque identity with multiplier `c` -/
  | torque (k : Nat) (marks : List Nat) (c : Int)

def Blk.isPg : Blk → Bool
  | .pg => true
  | _ => false

def prodP : List Nat → Nat
  | [] => 1
  | r :: rs => P r * prodP rs

def prodPb : List Nat → Nat
  | [] => 1
  | r :: rs => P (64 - r) * prodPb rs

/-- allowed block types: the degree bound `mu = p/q` and the sign `±1` -/
def Blk.ok (p q : Nat) : Blk → Bool
  | .pg => true
  | .diag => true
  | .hess => true
  | .deg p' q' => Nat.beq p p' && Nat.beq q q'
  | .edge sg => (sg == 1) || (sg == -1)
  | .compl sg => (sg == 1) || (sg == -1)

def run (p q : Nat) (hyps : List Poly) : List Item → T → (T → Bool) → Bool
  | [], t, K => K t
  | .gram facs b rows :: is, t, K =>
      b.ok p q && mkFts b.isPg rows fun fs =>
        addBlk b (expand (facs.map fun i => hyps.getD i [])) fs t fun t => run p q hyps is t K
  | .torque k rs c :: is, t, K =>
      (Nat.ble 1 k && (Nat.ble k 63 && rs.all fun r => Nat.ble r 64)) &&
      addLin c [(1, keyN (k + 1) 31 (prodP rs) (prodPb rs)), (-1, keyN (k - 1) 33 (prodP rs) (prodPb rs))]
        t fun t => run p q hyps is t K

/-- The checker. -/
def check (p q : Nat) (hyps : List Poly) (items : List Item) : Bool :=
  (hyps.all polyOK) && run p q hyps items .nil fun t => isNeg t.bound

end LeanBench.Trie
