import Kuramoto.Near.M1Deviation
/-! PROVED. Exact weighted Gram fields. Rational LDL data are checked in Lean;
no numerical square root enters a certificate. -/
namespace Kuramoto.Near.Central.Certificate.Gram
open Mu0 Finset
structure Data (n : ℕ) where
  matrix : Fin n → Fin n → ℚ
  factor : Fin n → Fin n → ℚ
  weight : Fin n → ℚ

def check {n : ℕ} (g : Data n) : Bool :=
  decide ((∀ k, 0 ≤ g.weight k) ∧ ∀ i j,
    g.matrix i j = ∑ k, g.weight k * g.factor i k * g.factor j k)

noncomputable section
variable {n : ℕ} {g : Data n}
def form (g : Data n) (x y : Fin n → ℝ) :=
  ∑ i, ∑ j, (g.matrix i j : ℝ)*x i*y j

def component (g : Data n) (x : Fin n → ℝ) (k : Fin n) :=
  ∑ i, (g.factor i k : ℝ)*x i

theorem identity (h : check g = true) (x y : Fin n → ℝ) :
    form g x y = ∑ k, (g.weight k : ℝ)*component g x k*component g y k := by
  have hc := (of_decide_eq_true h).2
  unfold form component
  have hm (i j) : (g.matrix i j : ℝ) =
      ∑ k, (g.weight k : ℝ)*(g.factor i k : ℝ)*(g.factor j k : ℝ) := by
    exact_mod_cast hc i j
  simp_rw [hm, sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, (g.weight k : ℝ)*g.factor i k*g.factor j k*x i*y j) =
        ∑ i, ∑ k, ∑ j, (g.weight k : ℝ)*g.factor i k*g.factor j k*x i*y j := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = ∑ k, ∑ i, ∑ j, (g.weight k : ℝ)*g.factor i k*g.factor j k*x i*y j := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro k _
      rw [mul_assoc, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring

theorem nonneg (h : check g = true) (x : Fin n → ℝ) : 0 ≤ form g x x := by
  rw [identity h]
  apply sum_nonneg; intro k _
  have hw : (0:ℝ) ≤ g.weight k := by exact_mod_cast (of_decide_eq_true h).1 k
  nlinarith only [mul_nonneg hw (sq_nonneg (component g x k))]

def euclidean (g : Data n) (x : Fin n → ℝ) (k : Fin n) :=
  Real.sqrt (g.weight k : ℝ)*component g x k

lemma component_sub (g : Data n) (x y : Fin n → ℝ) (k) :
    component g (fun i => x i-y i) k = component g x k-component g y k := by
  simp [component,mul_sub,sum_sub_distrib]

lemma distance (h : check g = true) (x y : Fin n → ℝ) :
    form g (fun i => x i-y i) (fun i => x i-y i) =
      ∑ k, (euclidean g x k-euclidean g y k)^2 := by
  rw [identity h]
  apply sum_congr rfl; intro k _
  have hw : (0:ℝ) ≤ g.weight k := by exact_mod_cast (of_decide_eq_true h).1 k
  rw [component_sub]
  unfold euclidean
  rw [← mul_sub,mul_pow,Real.sq_sqrt hw]
  ring

lemma product (h : check g = true) (x y : Fin n → ℝ) :
    form g x y = ∑ k, euclidean g x k*euclidean g y k := by
  rw [identity h]
  apply sum_congr rfl; intro k _
  have hw : (0:ℝ) ≤ g.weight k := by exact_mod_cast (of_decide_eq_true h).1 k
  unfold euclidean
  calc
    (g.weight k : ℝ)*component g x k*component g y k =
        (Real.sqrt (g.weight k : ℝ))^2*component g x k*component g y k := by rw [Real.sq_sqrt hw]
    _ = _ := by ring

variable {V : Type} [Fintype V] [Nonempty V]
lemma average_form (h : check g = true) (f : V → Fin n → ℝ) :
    pairAvg (fun u v => form g (f u) (f v)) =
      ∑ k, (avg (fun u => euclidean g (f u) k))^2 := by
  simp_rw [product h]
  rw [pairAvg_sum]
  apply sum_congr rfl; intro k _
  unfold pairAvg
  simp_rw [avg_mul]
  rw [show (fun u => euclidean g (f u) k * avg (fun v => euclidean g (f v) k)) =
    fun u => avg (fun v => euclidean g (f v) k) * euclidean g (f u) k by funext u; ring,avg_mul]
  ring

lemma average_nonneg (h : check g = true) (f : V → Fin n → ℝ) :
    0 ≤ pairAvg (fun u v => form g (f u) (f v)) := by
  rw [average_form h]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The exact dense Hessian form has the same kernel as actual finite fields. -/
theorem kernel_lower (h : check g = true) (s : Far.St V) {m : ℝ}
    (hd : DegreeGE s m) (b t : V → ℝ) (v : V → Fin n → ℝ)
    (hb : ∀ u, 0 ≤ b u) :
    2*m*avg b ≤ pairAvg (fun u w => s.A u w*(b u+b w+
      (t u-t w)*Real.sin (s.θ w-s.θ u)+
      form g (fun k => v u k-v w k) (fun k => v u k-v w k)*
        Real.cos (s.θ w-s.θ u))) := by
  simp_rw [distance h]
  exact Mu0.kernel_lower s hd b t (fun u => euclidean g (v u)) hb
end
end Kuramoto.Near.Central.Certificate.Gram
