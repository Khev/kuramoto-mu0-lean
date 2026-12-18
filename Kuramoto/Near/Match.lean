import Kuramoto.Near.Wedge
import Kuramoto.Near.Costs
namespace Kuramoto.Near.Cone
open Mu0 Finset
def money : ℤ := 1614270094225352589000000000000000000000000
def sign (r : Bool) : ℤ := if r then -1 else 1
def basis (l : Exterior.Lin) (i : Fin 4) :=
  l.d+(if i=1 then l.a else 0)+(if i=2 then l.b else 0)+(if i=3 then l.c else 0)
def pad (f : ℕ → ℤ) (n : ℕ) := if n < 2 then 0 else f (n-2)
def adj (f : Chart) (j : Fin 4) (n : ℕ) : ℤ :=
  (f.r.a j).getD n 0 * 100000000 - f.r.d.getD n 0 * 10201
def same (f : Field) (r : Bool) (t : Fin 4) (p : Exterior.Price) :=
  [0,1,2,3].all fun i => [0,1,2,3].all fun j =>
    (List.range 11).all fun n =>
      let c := f (axes t r i)
      money * adj c (axes t r j) n * sign r ^ n ==
        100000000 * c.d^2 * pad (fun k => basis (p i k) j) n

noncomputable section
def vertex (p : Exterior.Price) (i j : Fin 4) (x : ℝ) :=
  ∑ n ∈ range 9, (basis (p i n) j:ℝ)*x^n

lemma pad_eval (f : ℕ → ℤ) (x : ℝ) :
    ∑ n ∈ range 11, (pad f n:ℝ)*x^n = x^2 * ∑ n ∈ range 9, (f n:ℝ)*x^n := by
  rw [show 11=2+9 by rfl,sum_range_add]
  have h : ∑ n ∈ range 2, (pad f n:ℝ)*x^n = 0 := by
    apply sum_eq_zero; intro n hn; simp [pad,mem_range.mp hn]
  rw [h,zero_add,mul_sum]; apply sum_congr rfl
  intro i _; rw [pow_add,pad,ite_eq_right (by omega)]; simp; ring

variable {f : Field} {r : Bool} {t : Fin 4} {p : Exterior.Price}
lemma all4 (i : Fin 4) : i ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases i <;> decide
lemma adj_eq (h : same f r t p = true) (i j : Fin 4) (n : ℕ) (hn : n < 11) :
    let c := f (axes t r i)
    (money:ℝ)*adj c (axes t r j) n*(sign r:ℝ)^n =
      100000000 * (c.d:ℝ)^2 * pad (fun k => basis (p i k) j) n := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact_mod_cast h i (all4 i) j (all4 j) n hn

lemma vertex_eq (h : same f r t p = true) (g : Good f) (i j : Fin 4) (x : ℝ) :
    let l := (f (axes t r i)).pt (sign r*x)
    (money:ℝ)*(l.r.a (axes t r j) - l.r.d*(101/10000)^2) = x^2 * vertex p i j x := by
  let c := f (axes t r i)
  have hc : (0:ℝ) < c.d := by exact_mod_cast g.d _
  have hv : (money:ℝ)*(fval (sign r*x) (c.r.a (axes t r j)) 10 * 100000000 -
      fval (sign r*x) c.r.d 10 * 10201) = 100000000*(c.d:ℝ)^2*(x^2*vertex p i j x) := by
    unfold fval vertex
    rw [← pad_eval (fun k => basis (p i k) j),sum_mul,sum_mul,← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_congr rfl; intro k hk
    have he := congrArg (fun z : ℝ => z*x^k) (adj_eq h i j k (mem_range.mp hk))
    simp only [adj,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at he
    dsimp only [c]; rw [mul_pow]; linarith only [he]
  change (money:ℝ)*(fval _ _ _ / (c.d:ℝ)^2 - fval _ _ _ / (c.d:ℝ)^2 * (101/10000)^2) = _
  field_simp
  linarith only [hv]

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
lemma combine (O : OrderedSheets s.θ) (l : Exterior.Lin) :
    ∑ j, O.X j*(basis l j:ℝ) = l.ev (Exterior.abc O) := by
  have h := O.mass_one
  rw [Fin.sum_univ_four] at h ⊢
  simp [basis,Exterior.Lin.ev,Exterior.abc]
  rw [show O.X 0 = 1-O.X 1-O.X 2-O.X 3 by linarith]; ring

lemma val_eq (O : OrderedSheets s.θ) (p : Exterior.Price) (i : Fin 4) (x : ℝ) :
    ∑ j, O.X j*vertex p i j x = Exterior.val p (Exterior.abc O) i x := by
  unfold vertex Exterior.val
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, combine]

lemma upper (h : same f r t p = true) (g : Good f)
    (O : OrderedSheets s.θ) (hh : O.sheets.width ≤ 101/10000) (i : Fin 4)
    (x : ℝ) (hx : |x| < 829/1000) :
    let l := (f (axes t r i)).pt (sign r*x)
    x^2 * Exterior.val p (Exterior.abc O) i x ≤
      (money:ℝ)*((∑ j, l.r.a (axes t r j)*O.X j)-l.r.d*O.sheets.z) := by
  intro l
  have hw : O.sheets.z ≤ (101/10000)^2 := by
    rw [← O.sheets.width_sq]
    exact pow_le_pow_left₀ O.sheets.width_nonneg hh 2
  have he : |(sign r:ℝ)*x| < 829/1000 := by cases r <;> simpa [sign] using hx
  have hd : 0 ≤ l.r.d := (g.b _ _ he).2
  have hm : 0 ≤ (money:ℝ) := by norm_num [money]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hw hd) (∑ j, l.r.a (axes t r j)*O.X j)) hm)
  rw [← val_eq,mul_sum]
  have h1 (j : Fin 4) :
      x^2*(O.X j*vertex p i j x) =
        (money:ℝ)*(l.r.a (axes t r j)*O.X j-l.r.d*(101/10000)^2*O.X j) := by
    rw [mul_left_comm,← vertex_eq h g]; dsimp only [l]; ring
  simp_rw [h1]
  rw [← mul_sum,sum_sub_distrib,← mul_sum,O.mass_one,mul_one]
end
end Kuramoto.Near.Cone
