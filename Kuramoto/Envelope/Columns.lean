import Kuramoto.Envelope
import Kuramoto.Envelope.Charge

/-! PROVED. Univariate column arithmetic, the chart lift and dense Gram fields. -/
namespace Kuramoto.Envelope
open Kuramoto.Near RPoly Finset

lemma product_head {n : ℕ} {l r : List P} (hl : l.length = n) (hr : r.length = n)
    (a b : List P) (x y : ℝ) :
    product n (l++a) (r++b) x y = product n l r x y := by
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [List.getD_append _ _ _ _ (hl.symm ▸ h),List.getD_append r _ _ _ (hr.symm ▸ h)]

lemma product_append {n : ℕ} {l r : List P} (hl : l.length = n) (hr : r.length = n)
    (m : ℕ) (a b : List P) (x y : ℝ) :
    product (n+m) (l++a) (r++b) x y = product n l r x y + product m a b x y := by
  rw [← product_head hl hr a b]
  unfold product
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [List.getD_append_right l _ _ _ (by omega),List.getD_append_right r _ _ _ (by omega),
      hl,hr,Nat.add_sub_cancel_left]

lemma get_fn {n : ℕ} (f : Fin n → P) (i : Fin n) :
    (List.ofFn f).getD i.val [] = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

lemma product_fn {n : ℕ} (l r : Fin n → P) (x y : ℝ) :
    product n (List.ofFn l) (List.ofFn r) x y = ∑ i, ev (l i) x*ev (r i) y := by
  unfold product
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [get_fn]
end Kuramoto.Envelope

namespace Kuramoto.Middle.Homogeneous.Dense
open Kuramoto.Near Mu0 RPoly Finset
variable {n r : ℕ}

def neg := scale (-1)
def sqP (f : P) := mul f f
def power (f : P) : ℕ → P
  | 0 => [1]
  | k+1 => mul f (power f k)

def psum (f : Fin n → P) := (List.ofFn f).foldr RPoly.add []
def column (g : Gram.Data n) (f : Fin n → P) (i : Fin n) :=
  psum fun j => scale (g.matrix i j) (f j)
def gramSq (g : Gram.Data n) (f : Fin n → P) :=
  psum fun i => mul (f i) (column g f i)

def poly (a : Quad) : P := [a.a,a.b,a.c]
def X (q : Piece) : P := [q.lo,q.hi-q.lo]
def D (q : Piece) := add [1] (scale (1/4) (sqP (X q)))
def C (q : Piece) := add [1] (scale (-1/4) (sqP (X q)))
def O (q : Piece) := sqP (sqP (D q))
def cube (q : Piece) := mul (sqP (D q)) (D q)
def rot (j : Fin 4) (c s : P) : P × P :=
  if j=0 then (c,s) else if j=1 then (neg s,c) else if j=2 then (neg c,neg s) else (s,neg c)
def cosN (q : Piece) := (rot q.j (mul (C q) (cube q)) (mul (X q) (cube q))).1
def sinN (q : Piece) := (rot q.j (mul (C q) (cube q)) (mul (X q) (cube q))).2
def pN (q : Piece) := mul (mul (C q) (X q)) (add (sqP (C q)) (neg (sqP (X q))))
def qN (q : Piece) := mul (sqP (C q)) (sqP (X q))
def select (b : Prop) [Decidable b] (f : P) : P := if b then f else []
def ind (q : Piece) (i : Fin 4) := select (q.j = i) (O q)
def U (q : Piece) (i : Fin r) :=
  select (q.j.val = i.val%4) (power (X q) (i.val/4+1))
def V (q : Piece) (i : Fin n) : P :=
  if i.val < 2 then
    if i.val = 0 then [(if q.j=0 then 1 else 0)-(if q.j=2 then 1 else 0)]
    else [(if q.j=1 then 1 else 0)-(if q.j=3 then 1 else 0)]
  else select (q.j.val = (i.val-2)%4) (power (X q) ((i.val-2)/4+1))

noncomputable section
lemma ev_neg (f : P) (u : ℝ) : ev (neg f) u = -ev f u := by simp [neg,ev_scale]
lemma ev_sq (f : P) (u : ℝ) : ev (sqP f) u = (ev f u)^2 := by rw [sqP,ev_mul,pow_two]
lemma ev_power (f : P) (k : ℕ) (u : ℝ) : ev (power f k) u = (ev f u)^k := by
  induction k with
  | zero => simp [power,ev]
  | succ k ih => rw [power,ev_mul,ih,pow_succ']
lemma ev_psum (f : Fin n → P) (u : ℝ) :
    ev (psum f) u = ∑ i, ev (f i) u := by
  have sum_list (l : List P) :
      ev (l.foldr RPoly.add []) u = (l.map (fun p => ev p u)).sum := by
    induction l with
    | nil => simp [ev]
    | cons a l ih => simp only [List.foldr_cons,ev_add,ih,List.map_cons,List.sum_cons]
  rw [psum,sum_list,List.map_ofFn,List.sum_ofFn]
  rfl
lemma ev_column (g : Gram.Data n) (f : Fin n → P) (i : Fin n) (u : ℝ) :
    ev (column g f i) u = ∑ j, (g.matrix i j:ℝ)*ev (f j) u := by
  simp only [column,ev_psum,ev_scale]
lemma ev_form (g : Gram.Data n) (f a : Fin n → P) (u v : ℝ) :
    (∑ i, ev (f i) u*ev (column g a i) v) =
    Gram.form g (fun i => ev (f i) u) (fun j => ev (a j) v) := by
  simp only [ev_column,mul_sum,Gram.form]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
lemma ev_gramSq (g : Gram.Data n) (f : Fin n → P) (u : ℝ) :
    ev (gramSq g f) u = Gram.form g (fun i => ev (f i) u) (fun j => ev (f j) u) := by
  simp only [gramSq,ev_psum,ev_mul,ev_form]
lemma ev_poly (a : Quad) (u : ℝ) : ev (poly a) u = a.val u := by
  simp [poly,ev,Quad.val]
  ring
lemma ev_X (q : Piece) (u : ℝ) : ev (X q) u = q.x u := by simp [X,ev,Piece.x]
lemma ev_D (q : Piece) (u : ℝ) : ev (D q) u = chartD (q.x u) := by
  simp [D,ev_add,ev_scale,ev_sq,ev_X,ev,chartD]
  ring
lemma ev_C (q : Piece) (u : ℝ) : ev (C q) u = chartC (q.x u) := by
  simp [C,ev_add,ev_scale,ev_sq,ev_X,ev,chartC]
  ring
lemma ev_O (q : Piece) (u : ℝ) : ev (O q) u = chartD (q.x u)^4 := by
  rw [O,ev_sq,ev_sq,ev_D]
  ring
lemma ev_cube (q : Piece) (u : ℝ) : ev (cube q) u = chartD (q.x u)^3 := by
  rw [cube,ev_mul,ev_sq,ev_D]
  ring
lemma positive (q a : Piece) (u v : ℝ) : 0 < ev (O q) u * ev (O a) v := by
  rw [ev_O,ev_O]
  exact mul_pos (pow_pos (chartD_pos _) 4) (pow_pos (chartD_pos _) 4)

variable (p : Packet n r) (q : Piece) (u : ℝ)
lemma ev_cs :
    ev (cosN q) u = ev (O q) u*(atom p q u).c ∧
    ev (sinN q) u = ev (O q) u*(atom p q u).s := by
  have hd := (chartD_pos (q.x u)).ne'
  simp only [cosN,sinN,Atom.c,Atom.s,Atom.co,Atom.si,atom]
  generalize q.j = j
  fin_cases j <;> norm_num [rot,turn,ev_mul,ev_neg,ev_C,ev_X,ev_cube,ev_O]
  all_goals constructor <;> field_simp
lemma ev_pN : ev (pN q) u = ev (O q) u * (atom p q u).p := by
  have hd := (chartD_pos (q.x u)).ne'
  simp only [pN,ev_mul,ev_add,ev_sq,ev_neg,ev_C,ev_X,ev_O,Atom.p,Atom.co,Atom.si,atom]
  field_simp
  ring
lemma ev_qN : ev (qN q) u = ev (O q) u * (atom p q u).q := by
  have hd := (chartD_pos (q.x u)).ne'
  simp only [qN,ev_mul,ev_sq,ev_C,ev_X,ev_O,Atom.q,Atom.co,Atom.si,atom]
  field_simp
lemma ev_ind (i : Fin 4) : ev (ind q i) u = ev (O q) u*Bounds.I i q.j := by
  unfold ind select Bounds.I
  split <;> simp [ev]
lemma ev_U (i : Fin r) : ev (U q i) u = (atom p q u).r.u i := by
  simp only [U,select,atom,dite_eq_left i.isLt,observable]
  split <;> simp [ev_power,ev_X,ev]
lemma ev_V (i : Fin n) : ev (V q i) u = (atom p q u).r.v i := by
  simp only [V,select,atom,dite_eq_left i.isLt,feature]
  split_ifs <;> simp [ev_power,ev_X,ev]
end
end Kuramoto.Middle.Homogeneous.Dense
