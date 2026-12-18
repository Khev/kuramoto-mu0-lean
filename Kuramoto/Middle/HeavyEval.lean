import Kuramoto.Middle.HeavySource
namespace Kuramoto.Middle.HeavyEval
open Mu0 Kuramoto.Near Homogeneous HeavyChart HeavyRecipe Finset Kernel.Bernstein
noncomputable section
set_option maxHeartbeats 0

def index (l : Fin 4) (b : Bool) (k : Fin 5) (i : ℕ) :=
  l.val*50+(if b then 25 else 0)+k.val*5+i
lemma index_bounds (l : Fin 4) (b : Bool) (k : Fin 5) {i : ℕ} (hi : i<5) :
    index l b k i<200 ∧ (index l b k i/50)%4=l.val ∧
    (index l b k i/5)%5=k.val ∧ index l b k i%5=i ∧
    (index l b k i/25)%2=(if b then 1 else 0) := by
  have hl := l.isLt; have hk := k.isLt
  cases b <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] <;> omega
lemma perm_axes (t : Term) (j : Fin 4) : HeavyPrice.perm t j=axes t.turn t.reflect j := by
  cases hr : t.reflect <;> simp [HeavyPrice.perm,axes,hr] <;> abel
lemma piece_eq (t : Term) (l : Fin 4) (b : Bool) (k : Fin 5) {i : ℕ} (hi : i<5) :
    HeavyPrice.piece t (index l b k i)=H25Recipe.selected t.src t.turn t.reflect l b k := by
  obtain ⟨_,hl,hk,_,hb⟩ := index_bounds l b k hi
  simp only [HeavyPrice.piece,hl,hk,HeavyPrice.defaultPiece,H25Recipe.selected,
    HeavyChart.piece,HeavyChart.idx,HeavyChart.blank,Fin.eta,perm_axes]
  congr 3
  cases b <;> simp [hb]

def coefficient (t : Term) (H : ℚ) (l : Fin 4) (b : Bool) (k : Fin 5) (i d : ℕ) :=
  HeavyPrice.coefficient t H (index l b k i) d
lemma coefficient_eq (t : Term) (H : ℚ) (l : Fin 4) (b : Bool) (k : Fin 5)
    {i : ℕ} (hi : i<5) (d : ℕ) :
    coefficient t H l b k i d =
      H25Recipe.coefficient (.base t.src t.turn t.reflect) 0 H l b k i d+
      (if d=6 ∧ t.credit=true then t.src.fee/H^2*yControl k i else 0) := by
  obtain ⟨_,_,hk,hm,_⟩ := index_bounds l b k hi
  unfold coefficient HeavyPrice.coefficient
  rw [piece_eq t l b k hi]
  simp only [hm,hk,perm_axes]
  unfold H25Recipe.coefficient
  by_cases hd : d<4
  · have : d≠6 := by omega
    simp [hd,this,H25Recipe.quadControl,HeavyPrice.quadControl]
  simp only [hd,dite_false]
  by_cases h4 : d=4
  · simp [h4,H25Recipe.quadControl,HeavyPrice.quadControl]
  simp only [h4,ite_false]
  by_cases h5 : d=5
  · simp [h5,H25Recipe.quadControl,HeavyPrice.quadControl]
  simp only [h5,ite_false]
  by_cases h6 : d=6 <;> cases hc : t.credit <;> simp [h6,hc,yControl]

def evaluated (t : Term) (H : ℚ) (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :=
  eval 4 (fun i => (coefficient t H l b k i d:ℝ)) u
lemma evaluated_eq (t : Term) (H : ℚ) (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :
    evaluated t H l b k u d=H25Recipe.baseVector t.src t.turn t.reflect l b k u d+
      (if d=6 ∧ t.credit=true then (t.src.fee:ℝ)/(H:ℝ)^2*Heavy.poly (minorant k).y u else 0) := by
  have h : evaluated t H l b k u d =
      H25Recipe.evaluated (.base t.src t.turn t.reflect) 0 H l b k u d+
      eval 4 (fun i => ((if d=6 ∧ t.credit=true then t.src.fee/H^2*yControl k i else 0:ℚ):ℝ)) u := by
    unfold evaluated H25Recipe.evaluated
    rw [← eval_add]
    apply sum_congr rfl
    intro i hi
    simpa only [Rat.cast_add] using congrArg (fun q : ℚ => (q:ℝ)*basis 4 i u)
      (coefficient_eq t H l b k (mem_range.mp hi) d)
  rw [h,H25Recipe.base_eval]
  split_ifs with hc
  · simp only [hc,ite_true,Rat.cast_mul,Rat.cast_div,Rat.cast_pow]
    rw [eval_mul,y_eval]
  · simp [hc,eval]

def mixture (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (i d : ℕ) :=
  HeavyPrice.mixture ts H (index l b k i) d

def reduced (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :=
  eval 4 (fun i => (mixture ts j H l b k i d:ℝ)) u
lemma reduced_sum (ts : List Term) (j : Fin 4) (H : ℚ)
    (l : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) (d : ℕ) :
    reduced ts j H l b k u d =
      (ts.map fun t => (t.weight:ℝ)*evaluated t H l b k u d).sum := by
  induction ts with
  | nil => simp [reduced,mixture,HeavyPrice.mixture,eval]
  | cons t ts ih =>
    simp only [reduced,mixture,HeavyPrice.mixture,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul]
    rw [eval_add,eval_mul]
    exact congrArg (fun x => (t.weight:ℝ)*evaluated t H l b k u d+x) ih
end
end Kuramoto.Middle.HeavyEval
