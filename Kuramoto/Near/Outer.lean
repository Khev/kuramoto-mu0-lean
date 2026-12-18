import Kuramoto.Near.Window
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {s : Far.St V}
structure Test (V : Type) where
  β : V → ℝ
  τ : V → ℝ
  v : V → Fin 3 → ℝ
  nn : ∀ i, 0 ≤ β i
def Test.K (f : Test V) (s : Far.St V) := kernel s f.β f.τ f.v


lemma Test.symm (f : Test V) (i j : V) : f.K s j i = f.K s i j := by
  unfold K kernel
  rw [show s.θ i-s.θ j = -(s.θ j-s.θ i) by ring,Real.sin_neg,Real.cos_neg]
  simp_rw [sub_sq_comm (f.v j _) (f.v i _)]
  ring

def earlier (a b : ℝ) : ℝ := if |b| < |a| then 1 else if |a| < |b| then 0 else 1/2
def share (T a b : ℝ) := maskO T a (earlier a b)
def inside (T a b : ℝ) := maskI T a (maskI T b 1)
lemma share_pos (T a b : ℝ) : 0 ≤ share T a b := by
  unfold share maskO earlier;split_ifs <;> norm_num
lemma divide_link (T a b : ℝ) : inside T a b + (share T a b + share T b a) = 1 := by
  unfold inside maskI share maskO earlier; split_ifs <;> norm_num <;> linarith

def centerPay (O : OrderedSheets s.θ) (f : Test V) (T : ℝ) :=
  (1/2)*pairAvg (fun i j => inside T (O.offset i) (O.offset j)* (s.A i j*f.K s i j)) -
    mu0*avg (fun i => maskI T (O.offset i) (f.β i))

def starPay (O : OrderedSheets s.θ) (f : Test V) (T : ℝ) :=
  pairAvg (fun i j => share T (O.offset i) (O.offset j)*max (f.K s i j) 0) -
    mu0*avg (fun i => maskO T (O.offset i) (f.β i))

theorem ordered_join (hd : DegreeGE s mu0) (O : OrderedSheets s.θ) (f : Test V) (T : ℝ) :
    0 ≤ centerPay O f T + starPay O f T := by
  let R (i j : V) := share T (O.offset i) (O.offset j)*max (f.K s i j) 0
  let C (i j : V) := inside T (O.offset i) (O.offset j)*(s.A i j*f.K s i j)
  have hl := kernel_lower s hd f.β f.τ f.v f.nn
  have hu : pairAvg (fun i j => s.A i j*f.K s i j) ≤
      pairAvg (fun i j => C i j + (R i j + R j i)) := by
    apply pairAvg_mono; intro i j
    have ha : s.A i j*f.K s i j ≤ max (f.K s i j) 0 :=
      link_majorant (s.nonneg i j) (s.le_one i j) (le_max_right _ _) (le_max_left _ _)
    unfold R C
    rw [f.symm i j,← add_mul]
    have h := mul_le_mul_of_nonneg_left ha
      (add_nonneg (share_pos T (O.offset i) (O.offset j)) (share_pos T (O.offset j) (O.offset i)))
    have he := congrArg (fun u => u*(s.A i j*f.K s i j)) (divide_link T (O.offset i) (O.offset j))
    linarith only [he,h]
  rw [pairAvg_add,pairAvg_add,pairAvg_swap R] at hu
  have ht : avg (fun i => maskI T (O.offset i) (f.β i)) +
      avg (fun i => maskO T (O.offset i) (f.β i)) = avg f.β := by
    rw [← avg_add]; congr 1; funext i
    unfold maskI maskO; split <;> ring
  have hh := hl.trans hu
  rw [← ht] at hh
  unfold centerPay starPay; unfold R C at hh
  linarith only [hh]
end
end Kuramoto.Near.Ultra
