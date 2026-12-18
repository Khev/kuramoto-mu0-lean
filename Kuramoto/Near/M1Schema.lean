import Kuramoto.Near.M1Meaning
namespace Kuramoto.Near.Central.Certificate
open RPoly Kuramoto.Near.Poly

def Card.special (c : Card) (i j : Fin c.vs.length) : Bool :=
  let v := c.vs.get i
  let w := c.vs.get j
  decide (c.lo=0 ∧ v.x=0 ∧ v.y=0 ∧ v.z=0 ∧ w.x=0 ∧ w.y=0 ∧ w.z=0)
def Card.index (i j : ℕ) := if j ≤ i then i*(i+1)/2+j else j*(j+1)/2+i
def Card.mult (c : Card) (i j : Fin c.vs.length) : ℚ :=
  (c.k.getD (Card.index i.val j.val) 0:ℚ)/10000

def lower (c : Card) : ℚ := ((c.lo:ℚ)/10000)^2
def upper (c : Card) : ℚ := ((c.hi:ℚ)/10000)^2

noncomputable section
def Polar (p : Packet) (c : Card) (z t : ℝ) :=
  ∀ i j, if Card.special c i j then Exceptional p c i j z t else Normal p c i j z (Card.mult c i j) t

def Good (p : Packet) := Derivatives p ∧
  ∀ c ∈ cards, ∀ z ∈ Set.Icc (lower c:ℝ) (upper c:ℝ), ∀ t ∈ UnitI, Polar p c z t

lemma special_zero {c : Card} {i j : Fin c.vs.length} (h : Card.special c i j = true) :
    c.pt i=0 ∧ c.pt j=0 ∧ c.lo=0 := by
  simp only [Card.special,decide_eq_true_eq] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  constructor
  · dsimp only [Card.pt,Point.atVec]; rw [h1,h2,h3]; simp
  constructor
  · dsimp only [Card.pt,Point.atVec]; rw [h4,h5,h6]; simp
  · exact h0

lemma special_hi : ∀ c ∈ cards, ∀ i j, Card.special c i j = true → c.hi ≤ 60 := by decide +kernel
end
end Kuramoto.Near.Central.Certificate
