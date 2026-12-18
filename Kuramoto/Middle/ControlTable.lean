import Kuramoto.Middle.Controls
/-! PROVED. Full paired control tables, with both endpoint alternatives.
The arithmetic data below can be attached to any matching polynomial surfaces. -/
namespace Kuramoto.Middle.Controls
open Kuramoto.Near Finset

lemma zero_rep (w n) : Rep w n (K 0) (fun _ => 0) := by
  constructor <;> simp [K]

structure Column (w n : ℕ) where
  coeff : ℕ → ℤ
  pack : Pack
  rep : Rep w n pack coeff

def zeroColumn (w n : ℕ) : Column w n := ⟨fun _ => 0,K 0,zero_rep w n⟩

def dot : ℕ → (ℕ → Pack) → (ℕ → ℤ) → Pack
  | 0,_,_ => K 0
  | d+1,p,m => dot d p m+p d*K (m d)

lemma dot_rep {w n d : ℕ} (p : ℕ → Pack) (f : ℕ → ℕ → ℤ) (m : ℕ → ℤ)
    (h : ∀ j < d, Rep w n (p j) (f j)) :
    Rep w n (dot d p m) (fun i => ∑ j ∈ range d, f j i*m j) := by
  induction d with
  | zero => simpa [dot] using zero_rep w n
  | succ d ih =>
    have he := (ih (fun j hj => h j (by omega))).add ((h d (by omega)).scale (m d))
    simpa only [dot,sum_range_succ] using he

structure Table (w n : ℕ) where
  rows : List (List (Column w n))
  moments : List (List (List ℤ))

def Table.col {w n} (t : Table w n) (i d : ℕ) : Column w n :=
  (t.rows.getD i []).getD d (zeroColumn w n)
def Table.mom {w n} (t : Table w n) (i : ℕ) (e : Bool) (d : ℕ) : ℤ :=
  ((t.moments.getD i []).getD (if e then 1 else 0) []).getD d 0

def Table.pair {w n} (t : Table w n) (i j : ℕ) (e : Bool) : Pack :=
  dot 7 (fun d => (t.col i d).pack) (t.mom j e)+
  dot 7 (fun d => (t.col j d).pack) (t.mom i e)

def Table.value {w n} (t : Table w n) (i j : ℕ) (e : Bool) (c : ℕ) : ℤ :=
  (∑ d ∈ range 7, (t.col i d).coeff c*t.mom j e d)+
  (∑ d ∈ range 7, (t.col j d).coeff c*t.mom i e d)

lemma Table.pair_rep {w n} (t : Table w n) (i j : ℕ) (e : Bool) :
    Rep w n (t.pair i j e) (t.value i j e) := by
  exact (dot_rep _ _ _ (fun d _ => (t.col i d).rep)).add
    (dot_rep _ _ _ (fun d _ => (t.col j d).rep))

def Table.check {w n} (t : Table w n) : Bool :=
  (List.range t.rows.length).all fun i => (List.range t.rows.length).all fun j =>
    if i ≤ j then [false,true].all (fun e => positiveCheck w n (t.pair i j e)) else true

/-- Every actual stored scalar product is strictly positive, including diagonal
pairs, both width endpoints, and every angular control. -/
theorem Table.sound {w n} (t : Table w n) (h : t.check = true) :
    ∀ i < t.rows.length, ∀ j < t.rows.length, ∀ e, ∀ c < n, 0 < t.value i j e c := by
  have hs (i j) (hi : i < t.rows.length) (hj : j < t.rows.length) (he : i ≤ j) (e : Bool) :
      positiveCheck w n (t.pair i j e) = true := by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [if_pos he] at hc
    exact List.all_eq_true.mp hc e (by cases e <;> simp)
  intro i hi j hj e c hc
  rcases le_total i j with he|he
  · exact (t.pair_rep i j e).positive (hs i j hi hj he e) c hc
  · have ht := (t.pair_rep j i e).positive (hs j i hj hi he e) c hc
    simpa only [Table.value,add_comm] using ht
end Kuramoto.Middle.Controls
