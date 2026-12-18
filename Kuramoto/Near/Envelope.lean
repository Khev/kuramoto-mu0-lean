import Kuramoto.Near.Retain
import Kuramoto.Near.Blend
namespace Kuramoto.Near.Central
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}
structure Field (V : Type) where
  β : V → ℝ
  τ : V → ℝ
  v : V → Fin 2 → ℝ
  p : V → Bill
  d : V → ℝ
  y : V → Four
  g : V → Four

def corner (j : Fin 4) : Vec :=
  (nominal-(Bounds.I 1 j+Bounds.I 3 j)*(1/2),Bounds.I 2 j-nominal,
   (Bounds.I 1 j-Bounds.I 3 j)*(1/2))
def Field.bill (f : Field V) : Bill :=
  ⟨avg fun a => (f.p a).base, avg fun a => (f.p a).a, avg fun a => (f.p a).b,
    avg fun a => (f.p a).d⟩
def Field.pay (f : Field V) (O : OrderedSheets θ) (a b : V) :=
  m*f.β a-(f.p a).eval (corner (O.label b))+
  1/10^12*(X O.sheets a)^2+f.d a*(O.sheets.q b-O.sheets.z)
def Field.cap (f : Field V) (O : OrderedSheets θ) (a b : V) :=
  (f.pay O a b + f.pay O b a) + 4*(O.sheets.p a*O.sheets.p b) -
  4*inn (f.y a) (f.y b) - inn (f.g a) (f.g b)
def oi (O : OrderedSheets θ) (a b : V) :=
  Bounds.opp (O.sheets.corner a) (O.sheets.corner b)
structure Fits (O : OrderedSheets s.θ) (f : Field V) : Prop where
  degree : ∀ a, 0 ≤ f.β a
  deriv : ∀ a, (f.p a).J ≤ 8*(X O.sheets a)^2
  error : ∀ a, ∑ j, (chartVec O.sheets a j - f.y a j)^2 ≤ (5/2)^2*(X O.sheets a)^4
  free : ∀ a b, 0 ≤ f.cap O a b
  linked : ∀ a b, kernel s f.β f.τ f.v a b + 14/10000*oi O a b ≤ f.cap O a b

omit [Nonempty V] in
lemma avg_right (f : V → ℝ) (c : ℝ) : avg (fun i => f i*c) = avg f*c := by
  simp only [avg,← sum_mul]; ring

omit [Nonempty V] in
lemma bill_mean (f : Field V) (x : Vec) :
    avg (fun a => (f.p a).eval x) = f.bill.eval x := by
  simp only [Bill.eval,Field.bill,avg_add,avg_right]

lemma at_corners (O : OrderedSheets θ) (b : Bill) :
    avg (fun j => b.eval (corner (O.label j))) = b.eval (r O,v O,e O) := by
  have h (i : Fin 4) : avg (fun a => Bounds.I i (O.label a)) = O.X i :=
    (O.mass_indicator i).symm
  simp only [Bill.eval,corner,r,v,e,avg_add,avg_mul,avg_const,avg_sub,avg_right,h]
  ring

lemma pay_mean (O : OrderedSheets θ) (f : Field V) :
    pairAvg (f.pay O) =
    m*avg f.β-f.bill.eval (r O,v O,e O)+1/10^12*S O.sheets := by
  unfold Field.pay
  simp only [pairAvg,avg_add,avg_mul,avg_const,avg_sub,at_corners,
    O.sheets.mean_q,sub_self,mul_zero,add_zero,bill_mean,S]

lemma cap_mean (O : OrderedSheets θ) (f : Field V) :
    pairAvg (f.cap O) =
    2*(m*avg f.β-f.bill.eval (r O,v O,e O)+1/10^12*S O.sheets)-
      4*sqmean f.y-sqmean f.g := by
  unfold Field.cap
  rw [pair_sub,pair_sub,pairAvg_add,Bounds.flip,pay_mean,pairAvg_mul,
    Bounds.product,O.sheets.mean_p,pairAvg_mul,paired,paired]
  ring

omit [Nonempty V] in
lemma J_bound (O : OrderedSheets s.θ) {f : Field V} (h : Fits O f) :
    f.bill.J ≤ 8*S O.sheets := by
  have ht := avg_mono h.deriv
  simp only [Bill.J,avg_sub,avg_mul] at ht
  exact ht

theorem upper (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hh : O.sheets.width ≤ 101/10000) {f : Field V} (h : Fits O f) :
    f.bill.eval (r O,v O,e O)-1/10^12*S O.sheets+14/10000*opp s O+reserve O.sheets ≤ 0 := by
  have h1 := kernel_lower s (m:=m) (fun v => packet_floor_lt_mu0.le.trans (hd v)) f.β f.τ f.v h.degree
  have h2 : pairAvg (fun a b => s.A a b*kernel s f.β f.τ f.v a b+
      14/10000*(s.A a b*oi O a b)) ≤ pairAvg (f.cap O) := by
    apply pairAvg_mono;intro a b
    rw [mul_left_comm (14/10000:ℝ),← mul_add]
    exact link_majorant (s.nonneg a b) (s.le_one a b) (h.free a b) (h.linked a b)
  have he : pairAvg (fun a b => s.A a b*oi O a b) = 2*opp s O := by
    simp only [opp,oi,Bounds.Frame.O,Bounds.frame,sub_zero]; ring
  rw [pairAvg_add,pairAvg_mul,he,cap_mean] at h2
  have h3 : 0 ≤ sqmean f.g := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h1,h2,h3,reserve_le O.sheets hh f.y h.error]
end
end Kuramoto.Near.Central
