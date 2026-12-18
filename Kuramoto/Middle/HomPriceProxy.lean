import Kuramoto.Middle.M6Transport
import Kuramoto.Middle.HeavyChart
/-! Exact polynomial price proxies for paid dense ingredients.
The proxy is used only for scalar prices; its row is not asserted to be a
raw kernel field. Its coefficients are matched to the original dense packet. -/
namespace Kuramoto.Middle.HomPriceProxy
open Kuramoto.Near Mu0 Homogeneous Finset
noncomputable section
set_option maxHeartbeats 400000

def coeff (p : Poly4) : Fin 5 → ℤ := ![p.a,p.b,p.c,p.d,p.e]
def checkPoly (p : Poly4) (c : Fin 5 → ℚ) : Bool :=
  decide (∀ i,(coeff p i:ℚ)=(D:ℚ)*c i)
def evalPoly (c : Fin 5 → ℚ) (u : ℝ) : ℝ :=
  (c 0:ℝ)+u*c 1+u^2*c 2+u^3*c 3+u^4*c 4

lemma poly_sound {p : Poly4} {c : Fin 5 → ℚ} (h : checkPoly p c=true) (u : ℝ) :
    Poly4.val u p=evalPoly c u := by
  have hc (i : Fin 5) : (coeff p i:ℝ)=(D:ℝ)*(c i:ℝ) := by
    exact_mod_cast (of_decide_eq_true h) i
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have h3 := hc 3; have h4 := hc 4
  norm_num [coeff] at h0 h1 h2 h3 h4
  unfold Poly4.val evalPoly
  rw [h0,h1,h2,h3,h4]
  have hn := d_pos.ne'
  field_simp
  <;> ring

def square (q : Piece) (f : Quad) : Fin 5 → ℚ :=
  let x := q.lo
  let y := q.hi-q.lo
  ![x^2*f.a,x^2*f.b+2*x*y*f.a,x^2*f.c+2*x*y*f.b+y^2*f.a,
    2*x*y*f.c+y^2*f.b,y^2*f.c]

lemma square_eval (q : Piece) (f : Quad) (u : ℝ) :
    evalPoly (square q f) u=(q.x u)^2*f.val u := by
  norm_num [evalPoly,square,Piece.x,Quad.val]
  ring

def alpha {n r : ℕ} (p : Packet n r) (q : Piece) (j : Fin 4) : Quad :=
  let mu : ℚ := 6929077063695863/10^16
  ⟨mu*q.b.a-(q.a j).a+q.d.a*p.H^2,
   mu*q.b.b-(q.a j).b+q.d.b*p.H^2,
   mu*q.b.c-(q.a j).c+q.d.c*p.H^2⟩

lemma alpha_eval {n r : ℕ} (p : Packet n r) (q : Piece) (j : Fin 4) (u : ℝ) :
    (alpha p q j).val u=m*q.b.val u-(q.a j).val u+q.d.val u*(p.H:ℝ)^2 := by
  norm_num [alpha,Quad.val,m]
  ring

def gamma (theta : ℚ) (t : Fin 4) (b : Bool) (j : Fin 4) : ℚ :=
  theta*((if j=axes t b 3 then 1 else 0)-(if j=axes t b 0 then 1 else 0))-theta^2/2

def priceCoeff {n r : ℕ} (p : Packet n r) (q : Piece) (S : ℤ)
    (theta : ℚ) (t : Fin 4) (b : Bool) (j : Fin 4) (i : Fin 5) : ℚ :=
  S*((square q (alpha p q j)) i+(if i=0 then p.fee*gamma theta t b j else 0))
def widthCoeff (q : Piece) (S : ℤ) (i : Fin 5) : ℚ := S*square q q.d i

def check {n r : ℕ} (p : Packet n r) (q : Piece) (S : ℤ)
    (theta : ℚ) (t : Fin 4) (b : Bool) (a : Patch) : Bool :=
  decide ((∀ j,checkPoly (a.row.a j) (priceCoeff p q S theta t b j)=true) ∧
    checkPoly a.row.d (widthCoeff q S)=true)

lemma price_eval {n r : ℕ} (p : Packet n r) (q : Piece) (S : ℤ)
    (theta : ℚ) (t : Fin 4) (b : Bool) (j : Fin 4) (u : ℝ) :
    evalPoly (priceCoeff p q S theta t b j) u=
      (S:ℝ)*((q.x u)^2*(m*q.b.val u-(q.a j).val u+q.d.val u*(p.H:ℝ)^2)+
        (p.fee:ℝ)*(gamma theta t b j:ℝ)) := by
  have h := square_eval q (alpha p q j) u
  rw [alpha_eval] at h
  unfold evalPoly at h
  norm_num [evalPoly,priceCoeff]
  linear_combination (S:ℝ)*h

lemma width_eval (q : Piece) (S : ℤ) (u : ℝ) :
    evalPoly (widthCoeff q S) u=(S:ℝ)*(q.x u)^2*q.d.val u := by
  have h := square_eval q q.d u
  unfold evalPoly at h
  norm_num [evalPoly,widthCoeff]
  linear_combination (S:ℝ)*h

lemma gamma_sum (theta : ℚ) (t : Fin 4) (b : Bool) (X : Fin 4 → ℝ)
    (hs : ∑ j,X j=1) :
    (∑ j,(gamma theta t b (axes t b j):ℝ)*X j)=
      (theta:ℝ)*(X 3-X 0)-(theta:ℝ)^2/2 := by
  have h (j : Fin 4) : gamma theta t b (axes t b j)=
      theta*((if j=3 then 1 else 0)-(if j=0 then 1 else 0))-theta^2/2 := by
    simp only [gamma,(axes t b).injective.eq_iff]
  simp_rw [h]
  rw [Fin.sum_univ_four] at hs ⊢
  norm_num
  linear_combination -((theta:ℝ)^2/2)*hs

theorem sound {n r : ℕ} (p : Packet n r) (q : Piece) (S : ℤ)
    (theta : ℚ) (t : Fin 4) (b : Bool) (a : Patch) (h : check p q S theta t b a=true)
    (X : Fin 4 → ℝ) (hs : ∑ j,X j=1) (z u : ℝ) :
    (∑ j,Poly4.val u (a.row.a (axes t b j))*X j)-Poly4.val u a.row.d*z =
      (S:ℝ)*((q.x u)^2*(m*q.b.val u-(∑ j,(q.a (axes t b j)).val u*X j)+
        q.d.val u*((p.H:ℝ)^2-z))+
        (p.fee:ℝ)*((theta:ℝ)*(X 3-X 0)-(theta:ℝ)^2/2)) := by
  obtain ⟨ha,hd⟩ := of_decide_eq_true h
  simp_rw [poly_sound (ha _),price_eval,poly_sound hd,width_eval]
  have hg := gamma_sum theta t b X hs
  simp only [Fin.sum_univ_four] at hs hg ⊢
  linear_combination (S:ℝ)*(q.x u)^2*(m*q.b.val u+q.d.val u*(p.H:ℝ)^2)*hs+
    (S:ℝ)*(p.fee:ℝ)*hg
end
end Kuramoto.Middle.HomPriceProxy
