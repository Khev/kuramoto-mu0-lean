import Kuramoto.Middle.Homogeneous
import Kuramoto.Middle.ControlTable
import Kuramoto.Middle.RationalMinorants
/-! PROVED coefficient interface. A match compares every stored reduced heavy
control with mixtures of the actual exact homogeneous packet coefficients. -/
namespace Kuramoto.Middle.HeavyPrice
open Homogeneous Controls
structure Source where
  H : ℚ
  fee : ℚ
  omega : ℚ
  inc : ℕ
  pieces : List Piece

def source {n r} (p : Packet n r) : Source := ⟨p.H,p.fee,p.omega,p.inc.val,p.pieces⟩
structure Term where
  src : Source
  reflect : Bool
  turn : Fin 4
  credit : Bool
  weight : ℤ

def perm (t : Term) (j : Fin 4) : Fin 4 := (if t.reflect then -j else j)+t.turn

def termsSafe (j : Fin 4) (ts : List Term) : Bool :=
  ts.all fun t => decide (0 ≤ t.weight ∧ 0 ≤ t.src.fee ∧ 0 ≤ t.src.omega ∧
    (t.credit=true → t.src.inc=4 ∨ t.src.inc=(perm t j).val))

lemma termsSafe_sound {j : Fin 4} {ts : List Term} (h : termsSafe j ts = true)
    {t : Term} (ht : t ∈ ts) :
    0 ≤ t.weight ∧ 0 ≤ t.src.fee ∧ 0 ≤ t.src.omega ∧
      (t.credit=true → t.src.inc=4 ∨ t.src.inc=(perm t j).val) :=
  of_decide_eq_true (List.all_eq_true.mp h t ht)

def defaultPiece : Piece := ⟨0,0,0,⟨0,0,0⟩,⟨0,0,0⟩,fun _ => ⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
def piece (t : Term) (c : ℕ) : Piece :=
  t.src.pieces.getD ((perm t ⟨(c/50)%4,by omega⟩).val*10+
    (if (c/25%2 == 1) ^^ t.reflect then 5 else 0)+c/5%5) defaultPiece

def quadControl (p : Quad) (i : ℕ) : ℚ := p.a+p.b*i/4+p.c*(i.choose 2)/6

def y (k : ℕ) : List ℚ :=
  if k=0 then Heavy.Rational.standard0.y else
  if k=1 then Heavy.Rational.standard1.y else
  if k=2 then Heavy.Rational.standard2.y else
  if k=3 then Heavy.Rational.standard3.y else Heavy.Rational.standard4.y

def yControl (k i : ℕ) : ℚ :=
  ∑ d ∈ Finset.range 5, (y k).getD d 0*(i.choose d)/(Nat.choose 4 d)

def coefficient (t : Term) (H : ℚ) (c d : ℕ) : ℚ :=
  let p := piece t c
  let r := c%5
  if hd : d<4 then -quadControl (p.a (perm t ⟨d,hd⟩)) r else
  if d=4 then -quadControl p.d r else
  if d=5 then (6929077063695863/10^16:ℚ)*quadControl p.b r+quadControl p.d r*t.src.H^2 else
  if d == 6 && t.credit then t.src.fee/H^2*yControl (c/5%5) r else 0

def mixture (ts : List Term) (H : ℚ) (c d : ℕ) : ℚ :=
  (ts.map fun t => t.weight*coefficient t H c d).sum

def checkMatch {w} (t : Controls.Table w 200) (i : ℕ) (D : ℤ) (H : ℚ) (ts : List Term) : Bool :=
  (List.range 200).all fun c => (List.range 7).all fun d =>
    decide (((t.col i d).coeff c:ℚ) = D*mixture ts H c d)

lemma matches_sound {w} (t : Controls.Table w 200) (i : ℕ) (D : ℤ) (H : ℚ) (ts : List Term)
    (h : checkMatch t i D H ts = true) {c d : ℕ} (hc : c<200) (hd : d<7) :
    ((t.col i d).coeff c:ℚ) = D*mixture ts H c d := by
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c
    (List.mem_range.mpr hc)) d (List.mem_range.mpr hd))
end Kuramoto.Middle.HeavyPrice
