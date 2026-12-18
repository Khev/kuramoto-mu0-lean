import Kuramoto.Envelope.Columns

/-! PROVED. The first 12+r rational products reconstruct the independent cap. -/
namespace Kuramoto.Middle.Homogeneous.Dense
open Kuramoto.Near Mu0 RPoly Finset Kuramoto.Envelope
variable {n r : ℕ} (p : Packet n r) (q a : Piece)

def pay (q : Piece) (i : Fin 4) := mul (O q) (mul (sqP (X q)) (poly (q.a i)))
def dip (q : Piece) := mul (O q) (mul (X q) (poly q.p))
def wid (q : Piece) := mul (O q) (mul (sqP (X q)) (poly q.d))
def offset := add (qN q) (scale (-(p.H^2)) (O q))

def one (q : Piece) : List P :=
  List.ofFn (pay q) ++ [dip q,wid q]
def obs : List P :=
  List.ofFn (ind q) ++ [pN q,offset p q]
def freeL : List P :=
  (one q ++ obs p q) ++ List.ofFn (fun i => neg (mul (O q) (column p.S (U q) i)))
def freeR : List P :=
  (obs p q ++ one q) ++ List.ofFn (fun i : Fin r => mul (O q) (U q i))
def count (r : ℕ) := 12+r

lemma len_one : (one q).length = 6 := by simp [one]
lemma len_obs : (obs p q).length = 6 := by simp [obs]
lemma len_freeL : (freeL p q).length = count r := by
  simp [freeL,len_one,len_obs,count,← Nat.add_assoc]
lemma len_freeR : (freeR p q).length = count r := by
  simp [freeR,len_one,len_obs,count,← Nat.add_assoc]

noncomputable section
variable (u v : ℝ)

lemma select_pay :
    product 4 (List.ofFn (pay q)) (List.ofFn (ind a)) u v =
      ev (O q) u * ev (O a) v * ((q.x u)^2 * (q.a a.j).val u) := by
  rw [product_fn]
  simp only [ev_ind,pay,ev_mul,ev_sq,ev_X,ev_poly,Bounds.I]
  simp [mul_ite]
  ring

lemma part_identity :
    product 6 (one q) (obs p a) u v =
      ev (O q) u*ev (O a) v*part (atom p q u) (atom p a v) := by
  rw [one,obs,product_append (List.length_ofFn) (List.length_ofFn) 2,
      select_pay,atom_part]
  simp only [product,sum_range_succ,range_zero,sum_empty,List.getD_cons_zero,
    List.getD_cons_succ,dip,wid,offset,ev_add,ev_mul,ev_sq,ev_scale,ev_X,ev_poly,
    ev_pN p,ev_qN p,Rat.cast_neg,Rat.cast_pow]
  change _ = ev (O q) u*ev (O a) v*((q.x u)^2*((q.a a.j).val u+
      q.d.val u*((atom p a v).q-(p.H:ℝ)^2))+(q.x u)*q.p.val u*(atom p a v).p)
  ring

lemma product_flip (l b : List P) (m : ℕ) :
    product m l b u v = product m b l v u := by
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma gram_flip {m : ℕ} {g : Gram.Data m} (hg : Gram.check g = true) (x y : Fin m → ℝ) :
    Gram.form g x y = Gram.form g y x := by
  rw [Gram.product hg,Gram.product hg]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma free_identity (hc : checked p = true) :
    product (count r) (freeL p q) (freeR p a) u v =
      ev (O q) u*ev (O a) v*envelope p (atom p q u) (atom p a v) := by
  simp only [checked,Bool.and_eq_true] at hc
  have ll : (one q ++ obs p q).length = 12 := by simp [len_one,len_obs]
  have lr : (obs p a ++ one a).length = 12 := by simp [len_one,len_obs]
  rw [count,freeL,freeR,product_append ll lr,
      product_append (len_one q) (len_obs p a) 6,part_identity,
      product_flip u v (obs p q),part_identity,product_fn]
  have h :
      (∑ i : Fin r, ev (neg (mul (O q) (column p.S (U q) i))) u *
        ev (mul (O a) (U a i)) v) =
        -(ev (O q) u*ev (O a) v) * Gram.form p.S
          (fun i => (atom p q u).r.u i) (fun i => (atom p a v).r.u i) := by
    rw [gram_flip hc.1.1.2]
    simp_rw [← ev_U p]
    rw [← ev_form,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ev_neg,ev_mul,ev_mul]
    ring
  rw [h]
  unfold envelope
  ring

end
end Kuramoto.Middle.Homogeneous.Dense
