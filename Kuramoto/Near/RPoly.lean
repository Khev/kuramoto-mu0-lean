import Kuramoto.Kernel.RationalChecker
import Kuramoto.Near.Model
/-! Rational polynomial reflection. All computations are kernel reductions. -/
namespace Kuramoto.Near.RPoly
open Finset
abbrev P := List ℚ

def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (a : ℚ) : P → P
  | [] => []
  | b::p => (a*b)::scale a p

def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

def comp : P → P → P
  | [], _ => []
  | a::p, q => add [a] (mul q (comp p q))

noncomputable def ev : P → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a:ℝ)+x*ev p x

lemma ev_add (p q : P) (x : ℝ) : ev (add p q) x = ev p x+ev q x := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => simp only [add,ev,Rat.cast_add,ih]; ring
lemma ev_scale (a : ℚ) (p : P) (x : ℝ) : ev (scale a p) x = (a:ℝ)*ev p x := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih => simp only [scale,ev,Rat.cast_mul,ih]; ring
lemma ev_mul (p q : P) (x : ℝ) : ev (mul p q) x = ev p x*ev q x := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => simp only [mul,ev_add,ev_scale,ev,ih,Rat.cast_zero]; ring
lemma ev_comp (p q : P) (x : ℝ) : ev (comp p q) x = ev p (ev q x) := by
  induction p with
  | nil => simp [comp,ev]
  | cons a p ih => simp [comp,ev_add,ev_mul,ev,ih]

lemma ev_sum (p : P) (x : ℝ) :
    ev p x = ∑ i ∈ range p.length, ((p.getD i 0:ℚ):ℝ)*x^i := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [List.length_cons,sum_range_succ',ev,ih,mul_sum]
    simp only [List.getD_cons_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro i hi
    simp only [List.getD_cons_succ,pow_succ]; ring

def leaf (p : P) : Bool := decide (∀ i : Fin (p.length+1),
  0 ≤ Kuramoto.Kernel.Bernstein.ratConvert p.length (fun k => p.getD k 0) i)

lemma leaf_sound {p : P} (h : leaf p = true) {x : ℝ} (hx : x ∈ UnitI) : 0 ≤ ev p x := by
  have hb := of_decide_eq_true h
  have he := Kuramoto.Kernel.Bernstein.eval_nonneg p.length
    (fun i => (Kuramoto.Kernel.Bernstein.ratConvert p.length (fun k => p.getD k 0) i:ℝ))
    hx (fun i hi => by exact_mod_cast hb ⟨i,by omega⟩)
  simp_rw [Kuramoto.Kernel.Bernstein.cast_ratConvert] at he
  rw [Kuramoto.Kernel.Bernstein.conversion,sum_range_succ] at he
  simpa [List.getD_eq_default,ev_sum] using he

def check : P → Tree → Bool
  | p, .tip => leaf p
  | p, .left l r => check (comp p [0,1/2]) l && check (comp p [1/2,1/2]) r
  | _, .right _ _ => false

theorem sound {p : P} {t : Tree} (h : check p t = true) {x : ℝ} (hx : x ∈ UnitI) :
    0 ≤ ev p x := by
  induction t generalizing p x with
  | tip => exact leaf_sound h hx
  | right a b => simp [check] at h
  | left l r hl hr =>
    simp only [check,Bool.and_eq_true] at h
    by_cases hc : x ≤ 1/2
    · have he := hl h.1 (x:=2*x) (by constructor <;> linarith [hx.1])
      rw [ev_comp] at he
      have e : ev [0,1/2] (2*x) = x := by simp [ev]; ring
      rwa [e] at he
    · have he := hr h.2 (x:=2*x-1) (by constructor <;> linarith [hx.2])
      rw [ev_comp] at he
      have e : ev [1/2,1/2] (2*x-1) = x := by simp [ev]; ring
      rwa [e] at he
end Kuramoto.Near.RPoly
