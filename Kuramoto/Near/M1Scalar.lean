import Kuramoto.Near.RPoly
import Kuramoto.Near.Margin
namespace Kuramoto.Near.Central.Certificate
open Finset Kuramoto.Near.Poly RPoly

/-- Reduced affine price before multiplication by the squared chart radius. -/
structure Cost where
  base : P
  a : P
  b : P
  d : P
  width : P
  deriving Inhabited

structure Packet where
  radius : P
  costs : List Cost
  deriving Inhabited

def sumP (xs : List P) : P := xs.foldr add []
def costAt (p : Packet) (d : Fin 15) := p.costs.getD d.val default

def atPoint (f : Cost) (v : Point) : P :=
  add f.base (add (scale ((v.x:ℚ)/v.d) f.a)
    (add (scale ((v.y:ℚ)/v.d) f.b) (scale ((v.z:ℚ)/v.d) f.d)))
def reduce (f : Cost) (v : Point) (z : ℚ) : P :=
  add (atPoint f v) (scale (-z) f.width)
def derivative (f : Cost) := add f.a (scale (-1) f.b)
def ordinary (p : Packet) (f : Cost) (v : Point) (z : ℚ) : P :=
  add (reduce f v z) (add (scale (-23/100*z) (derivative f))
    (add (scale (-4/1000) (mul p.radius p.radius)) [-(2/10^12+5/10^8)]))
def exceptional (p : Packet) (f : Cost) (z : ℚ) : P :=
  add (add (add f.base (scale (-z) f.width)) [1/10^12]) (scale (-16/1000) p.radius)
def weighted (p : Packet) (c : Card) (i : Fin c.vs.length) (F : Cost → P) : P :=
  sumP (List.ofFn fun d : Fin 15 => scale (c.weight i d) (F (costAt p d)))
def pairReduced (p : Packet) (c : Card) (i j : Fin c.vs.length) (z : ℚ) :=
  add (weighted p c i (fun f => ordinary p f (c.vs.get j) z))
      (weighted p c j (fun f => ordinary p f (c.vs.get i) z))
def pairExceptional (p : Packet) (c : Card) (i j : Fin c.vs.length) (z : ℚ) :=
  add (weighted p c i (fun f => exceptional p f z)) (weighted p c j (fun f => exceptional p f z))

def square (p : P) := mul p p
def chartDen (p : Packet) := add [1] (scale (1/4) (square p.radius))
def chartCos (p : Packet) := add [1] (scale (-1/4) (square p.radius))
def fourthP (p : P) := square (square p)
def momentNum (p : Packet) := mul (square (chartCos p)) (square p.radius)
def ordinaryFull (p : Packet) (c : Card) (i j : Fin c.vs.length) (z k : ℚ) :=
  add (mul (mul (square p.radius) (fourthP (chartDen p))) (pairReduced p c i j z))
    (scale (-k) (add (momentNum p) (scale (-z) (fourthP (chartDen p)))))

noncomputable section

def Cost.bill (f : Cost) (z t : ℝ) : Bill :=
  ⟨ev f.base t-z*ev f.width t,ev f.a t,ev f.b t,ev f.d t⟩
def Packet.bill (p : Packet) (z t : ℝ) (d : Fin 15) : Bill :=
  let f := (costAt p d).bill z t
  ⟨(ev p.radius t)^2*f.base,(ev p.radius t)^2*f.a,
    (ev p.radius t)^2*f.b,(ev p.radius t)^2*f.d⟩

def value (p : Packet) (c : Card) (i j : Fin c.vs.length) (z t : ℝ) :=
  ∑ d, (c.weight i d:ℝ)*((p.bill z t d).eval (c.pt j)-
    (23/100*z*(p.bill z t d).J+4/1000*(ev p.radius t)^4+
      2/10^12*(ev p.radius t)^2))

lemma ev_sumP (xs : List P) (t : ℝ) : ev (sumP xs) t = (xs.map (fun p => ev p t)).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih => change ev (add p (sumP ps)) t = _; simp [ev_add,ih]
lemma ev_weighted (p : Packet) (c : Card) (i : Fin c.vs.length) (F : Cost → P) (t : ℝ) :
    ev (weighted p c i F) t = ∑ d, (c.weight i d:ℝ)*ev (F (costAt p d)) t := by
  rw [weighted,ev_sumP,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro d hd
  exact ev_scale (c.weight i d) (F (costAt p d)) t

lemma ev_atPoint (f : Cost) (v : Point) (t : ℝ) :
    ev (atPoint f v) t = (f.bill 0 t).eval v.atVec := by
  simp [atPoint,ev_add,ev_scale,Cost.bill,Bill.eval,Point.atVec]; ring
lemma ev_reduce (f : Cost) (v : Point) (z : ℚ) (t : ℝ) :
    ev (reduce f v z) t = (f.bill z t).eval v.atVec := by
  simp [reduce,ev_add,ev_scale,ev_atPoint,Cost.bill,Bill.eval]; ring
lemma ev_derivative (f : Cost) (t z : ℝ) :
    ev (derivative f) t = (f.bill z t).J := by
  simp [derivative,ev_add,ev_scale,Cost.bill,Bill.J]; ring

lemma ev_ordinary (p : Packet) (f : Cost) (v : Point) (z : ℚ) (t : ℝ) :
    (ev p.radius t)^2*ev (ordinary p f v z) t =
      (let b := (f.bill z t); (ev p.radius t)^2*(b.eval v.atVec -
        (23/100*z*b.J+4/1000*(ev p.radius t)^2+2/10^12+5/10^8))) := by
  simp only [ordinary,ev_add,ev_scale,ev_mul,ev,ev_reduce,derivative,
    Cost.bill,Bill.eval,Bill.J]
  push_cast
  ring

lemma ev_pairReduced (p : Packet) (c : Card) (i j : Fin c.vs.length) (z : ℚ) (t : ℝ) :
    (ev p.radius t)^2*ev (pairReduced p c i j z) t = value p c i j z t+value p c j i z t-
      (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2) := by
  have aux (i j : Fin c.vs.length) :
      (ev p.radius t)^2*ev (weighted p c i (fun f => ordinary p f (c.vs.get j) z)) t =
      value p c i j z t-c.n i*(5/10^8*(ev p.radius t)^2) := by
    rw [ev_weighted,mul_sum]
    unfold value Card.n
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    rw [mul_left_comm,ev_ordinary]
    simp only [Packet.bill,Bill.eval,Bill.J,Cost.bill,Card.pt]
    ring
  rw [pairReduced,ev_add,mul_add,aux,aux]
  ring

lemma full_sound {p : Packet} {c : Card} {i j : Fin c.vs.length} {z k : ℚ} {ts : Tree}
    (ok : check (ordinaryFull p c i j z k) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    (k:ℝ)*((chartCos p |> fun q => ev q t)^2*(ev p.radius t)^2 /
      (1+(ev p.radius t)^2/4)^4-z) +
      (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2) ≤ value p c i j z t+value p c j i z t := by
  have he := RPoly.sound ok ht
  have hd : 0 < 1+(ev p.radius t)^2/4 := by positivity
  have hh : ev (fourthP (chartDen p)) t = (1+(ev p.radius t)^2/4)^4 := by
    simp [fourthP,square,chartDen,ev_add,ev_scale,ev_mul,ev]; ring
  have hm : ev (momentNum p) t = (ev (chartCos p) t)^2*(ev p.radius t)^2 := by
    simp [momentNum,square,ev_mul,pow_two]
  simp only [ordinaryFull,ev_add,ev_mul,ev_scale,hh,hm,Rat.cast_neg,
    square,pow_two] at he
  have ha := ev_pairReduced p c i j z t
  have hn : 0 ≤ (1+(ev p.radius t)^2/4)^4 *
      (value p c i j z t+value p c j i z t-
      (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2)) -
      (k:ℝ)*((ev (chartCos p) t)^2*(ev p.radius t)^2-
        z*(1+(ev p.radius t)^2/4)^4) := by
    calc
      _ = (ev p.radius t)^2*(1+(ev p.radius t)^2/4)^4*ev (pairReduced p c i j z) t -
        (k:ℝ)*((ev (chartCos p) t)^2*(ev p.radius t)^2-
          z*(1+(ev p.radius t)^2/4)^4) := by rw [← ha]; ring
      _ ≥ 0 := by convert he using 1 <;> ring
  have hdivide := div_nonneg hn (pow_pos hd 4).le
  have hne := (pow_pos hd 4).ne'
  have hid : ((1+(ev p.radius t)^2/4)^4 *
      (value p c i j z t+value p c j i z t-
      (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2)) -
      (k:ℝ)*((ev (chartCos p) t)^2*(ev p.radius t)^2-
        z*(1+(ev p.radius t)^2/4)^4)) / (1+(ev p.radius t)^2/4)^4 =
      value p c i j z t+value p c j i z t-
      ((k:ℝ)*((ev (chartCos p) t)^2*(ev p.radius t)^2 /
        (1+(ev p.radius t)^2/4)^4-z)+
       (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2)) := by
    field_simp
    <;> ring
  rw [hid] at hdivide
  linarith only [hdivide]

lemma zero_sound {p : Packet} {c : Card} {i j : Fin c.vs.length} {z : ℚ} {ts : Tree}
    (ok : check (pairReduced p c i j z) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    (c.n i+c.n j)*(5/10^8*(ev p.radius t)^2) ≤ value p c i j z t+value p c j i z t := by
  have he := mul_nonneg (sq_nonneg (ev p.radius t)) (RPoly.sound ok ht)
  rw [ev_pairReduced] at he
  linarith only [he]
end
end Kuramoto.Near.Central.Certificate
