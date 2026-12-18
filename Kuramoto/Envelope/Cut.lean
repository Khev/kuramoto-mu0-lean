import Kuramoto.Envelope.Kernel

/-! PROVED. Last 16 columns clear the opposite and selected adjacent losses. -/
namespace Kuramoto.Middle.Homogeneous.Dense
open Kuramoto.Near Mu0 RPoly Finset Kuramoto.Envelope
variable {n r : ℕ} (p : Packet n r) (q a : Piece)

def oppL (i : Fin 4) :=
  scale (-(p.omega+2*p.fee)) (ind q (i+2))
def incL (f : P) (i : Fin 4) :=
  select (incidentEdge p.inc q.j i) (scale (-p.fee/2) (mul (cube q) f))
def incR (q : Piece) (f : P) (i : Fin 4) :=
  select (q.j = i) (mul (cube q) f)

def cutL :=
  List.ofFn (oppL p q) ++
  (List.ofFn (incL p q (sqP (X q))) ++
  (List.ofFn (incL p q (scale (-2) (X q))) ++ List.ofFn (incL p q [1])))
def cutR (q : Piece) :=
  List.ofFn (ind q) ++
  (List.ofFn (incR q [1]) ++
  (List.ofFn (incR q (X q)) ++ List.ofFn (incR q (sqP (X q)))))

noncomputable section
variable (u v : ℝ)
lemma opp_identity :
    product 4 (List.ofFn (oppL p q)) (List.ofFn (ind a)) u v =
    ev (O q) u*ev (O a) v*(-((p.omega:ℝ)+2*p.fee)*Bounds.opp q.j a.j) := by
  have ho : Bounds.I (a.j+2) q.j = Bounds.opp q.j a.j := by
    generalize a.j = j
    generalize q.j = k
    fin_cases j <;> fin_cases k <;> norm_num [Bounds.I,Bounds.opp,Fin.sub_def,Fin.add_def] <;> decide
  rw [product_fn]
  simp only [oppL,ev_scale,ev_ind,Rat.cast_neg,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  have hs (f : Fin 4 → ℝ) : (∑ i, f i*(ev (O a) v*Bounds.I i a.j)) = f a.j*ev (O a) v := by
    simp [Bounds.I]
  rw [hs,ho]
  ring

def rate (j k : Fin 4) : ℝ := if incidentEdge p.inc j k then -(p.fee:ℝ)/2 else 0

lemma inc_identity (f g : P) :
    product 4 (List.ofFn (incL p q f)) (List.ofFn (incR a g)) u v =
    rate p q.j a.j * chartD (q.x u)^3 * chartD (a.x v)^3 * ev f u * ev g v := by
  rw [product_fn]
  have hs (h : Fin 4 → ℝ) :
      (∑ i, h i*ev (incR a g i) v) = h a.j*(chartD (a.x v)^3 * ev g v) := by
    simp [incR,select,apply_ite (fun z => ev z v),ev_mul,ev_cube,ev]
  rw [hs]
  unfold incL select rate
  split <;> simp [ev_scale,ev_mul,ev_cube,ev]
  ring

lemma cut_identity :
    product 16 (cutL p q) (cutR a) u v =
    ev (O q) u*ev (O a) v*(-packetCharge p (atom p q u) (atom p a v)) := by
  unfold cutL cutR
  rw [product_append List.length_ofFn List.length_ofFn 12,
      product_append List.length_ofFn List.length_ofFn 8,
      product_append List.length_ofFn List.length_ofFn 4,
      opp_identity,inc_identity,inc_identity,inc_identity,
      packetCharge,chart_loss]
  simp only [ev_sq,ev_scale,ev_X,ev_O,ev,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,mul_zero,
    add_zero,atom,rate]
  have hq := (chartD_pos (q.x u)).ne'
  have ha := (chartD_pos (a.x v)).ne'
  by_cases he : incidentEdge p.inc q.j a.j <;> simp only [he, ite_true, ite_false] <;> field_simp <;> ring
end
end Kuramoto.Middle.Homogeneous.Dense
