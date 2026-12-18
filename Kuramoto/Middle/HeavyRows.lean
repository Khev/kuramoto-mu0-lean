import Kuramoto.Middle.HeavyEval
namespace Kuramoto.Middle.HeavyRows
open Mu0 Kuramoto.Near Homogeneous HeavyChart HeavyRecipe HeavyEval Finset Kernel.Bernstein
noncomputable section
set_option maxHeartbeats 0

def surface (theta : ℝ) (c : ℕ → ℝ) (z x : ℝ) : Middle.Surface :=
  ⟨⟨x^2*(c 0+c 4*z+c 5+c 6*(theta-theta^2/2)),
    x^2*(c 1-c 0-theta*c 6),x^2*(c 2-c 0-theta*c 6),
    x^2*(c 3-c 0-2*theta*c 6)⟩,x^2*c 6⟩
def dotMoment (c : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :=
  (∑ i, c i.val*X i)+c 4*z+c 5+c 6*F
lemma surface_value (theta : ℝ) (c : ℕ → ℝ) (z x : ℝ) (X : Fin 4 → ℝ)
    (hs : ∑ i, X i=1) (j : Fin 4) :
    (surface theta c z x).val j (X 1,X 2,X 3) =
      x^2*dotMoment c X z (Middle.debit j (X 1,X 2,X 3)+theta*(X 0-X 3)-theta^2/2) := by
  have h := hs
  rw [Fin.sum_univ_four] at h
  unfold surface Middle.Surface.val Central.Bill.eval dotMoment
  dsimp only
  rw [Fin.sum_univ_four,show X 0=1-X 1-X 2-X 3 by linarith only [h]]
  norm_num
  ring

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
def ingredientSurface (a : Term) (theta : ℝ) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :=
  let c := coordinate O v
  surface theta (evaluated a H (O.label v) c.neg c.k c.u) z (chart (O.offset v))
def rowSurface (ts : List Term) (theta : ℝ) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :=
  let c := coordinate O v
  surface theta (reduced ts j H (O.label v) c.neg c.k c.u) z (chart (O.offset v))
lemma ingredient_value (a : Term) (theta : ℝ) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (v : V) (hj : j=1 ∨ j=2) :
    (ingredientSurface a theta j H O O.sheets.z v).val j (Exterior.abc O) =
      sourceCost a.src O a.turn a.reflect v+
      (if a.credit then (a.src.fee:ℝ)*(multiplier O v/(H:ℝ)^2*massTilt j (-theta) O.X) else 0) := by
  dsimp only [ingredientSurface]
  simp only [Exterior.abc]
  rw [surface_value _ _ _ _ _ O.mass_one]
  unfold dotMoment
  simp_rw [evaluated_eq]
  rw [H25Recipe.debit_eq _ _ O.mass_one hj]
  cases hc : a.credit <;>
    norm_num [dotMoment,H25Recipe.baseVector,Fin.sum_univ_four,hc,
      sourceCost,H25Recipe.sourceCost,multiplier,massTilt]
  all_goals ring <;> simp

lemma dotMoment_add (a b : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (fun d => a d+b d) X z F=dotMoment a X z F+dotMoment b X z F := by
  simp only [dotMoment,Fin.sum_univ_four]; ring
lemma dotMoment_scale (a : ℝ) (b : ℕ → ℝ) (X : Fin 4 → ℝ) (z F : ℝ) :
    dotMoment (fun d => a*b d) X z F=a*dotMoment b X z F := by
  simp only [dotMoment,Fin.sum_univ_four]; ring

lemma row_value_sum (ts : List Term) (theta : ℝ) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (z : ℝ) (v : V) :
    (rowSurface ts theta j H O z v).val j (Exterior.abc O) =
      (ts.map fun t => (t.weight:ℝ)*
        (ingredientSurface t theta j H O z v).val j (Exterior.abc O)).sum := by
  have helper (xs : List Term) (F : ℝ) :
      dotMoment (fun d => (xs.map fun t => (t.weight:ℝ)*
        evaluated t H (O.label v) (coordinate O v).neg
          (coordinate O v).k (coordinate O v).u d).sum) O.X z F =
      (xs.map fun t => (t.weight:ℝ)*dotMoment
        (evaluated t H (O.label v) (coordinate O v).neg
          (coordinate O v).k (coordinate O v).u) O.X z F).sum := by
    induction xs with
    | nil => simp [dotMoment]
    | cons t xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [dotMoment_add,dotMoment_scale,ih]
  dsimp only [rowSurface]
  simp only [Exterior.abc]
  rw [surface_value _ _ _ _ _ O.mass_one]
  rw [show reduced ts j H (O.label v) (coordinate O v).neg (coordinate O v).k (coordinate O v).u =
      (fun d => (ts.map fun t => (t.weight:ℝ)*evaluated t H (O.label v)
        (coordinate O v).neg (coordinate O v).k (coordinate O v).u d).sum)
    from funext (fun d => reduced_sum ts j H (O.label v) (coordinate O v).neg
      (coordinate O v).k (coordinate O v).u d)]
  rw [helper,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [ingredientSurface]
  rw [surface_value _ _ _ _ _ O.mass_one]
  ring

lemma sum_nonpos (xs : List ℝ) (h : ∀x∈xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonpos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem row_safe (ts : List Term) (theta : ℝ) (j : Fin 4) (hs : HeavyPrice.termsSafe j ts=true)
    (H : ℚ) (hj : j=1 ∨ j=2) (hH : (0:ℝ)<H)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (hz : O.sheets.z ≤ (H:ℝ)^2)
    (hsource : ∀ a∈ts, HeavySource.SourceSafe a.src) :
    avg (fun v => (rowSurface ts theta j H O O.sheets.z v).val j (Exterior.abc O)) ≤ 0 := by
  simp_rw [row_value_sum]
  rw [H25Recipe.avg_list_sum]
  apply sum_nonpos
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rw [avg_mul]
  obtain ⟨hw,hfee,homega,hinc⟩ := HeavyPrice.termsSafe_sound hs ha
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hw)
  have ho := mul_nonneg (show (0:ℝ) ≤ (a.src.omega:ℝ)/2 by exact_mod_cast (div_nonneg homega (by norm_num : (0:ℚ) ≤ 2))) (OrderedBudget.opposite_nonneg O)
  simp_rw [ingredient_value a theta j H O _ hj]
  cases hc : a.credit
  · simp only [hc,Bool.false_eq_true,ite_false,add_zero]
    have h := (hsource a ha).1 V s hd O a.turn a.reflect
    linarith only [h,ho]
  · simp only [hc,ite_true]
    have hi : a.src.inc=4 ∨ a.src.inc=(axes a.turn a.reflect j).val := by
      simpa only [perm_axes] using hinc hc
    have h := (hsource a ha).2 V s hd O a.turn a.reflect j hi (-theta) H hH hz
    linarith only [h,ho]

lemma row_fee (ts : List Term) (theta : ℝ) (j : Fin 4) (hs : HeavyPrice.termsSafe j ts=true)
    (H : ℚ) (O : OrderedSheets s.θ) (z : ℝ) (v : V) :
    0 ≤ (rowSurface ts theta j H O z v).fee := by
  dsimp only [rowSurface,surface]
  apply mul_nonneg (sq_nonneg _)
  rw [reduced_sum]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hw,hfee,_,_⟩ := HeavyPrice.termsSafe_sound hs ha
  apply mul_nonneg (by exact_mod_cast hw)
  have hy := y_nonneg (coordinate O v).k (coordinate O v).unit
  have hf : (0:ℝ) ≤ a.src.fee := by exact_mod_cast hfee
  rw [evaluated_eq]
  cases hc : a.credit <;> norm_num [H25Recipe.baseVector,hc]
  exact mul_nonneg (div_nonneg hf (sq_nonneg _)) hy

lemma value_interpolate (ts : List Term) (theta : ℝ) (j : Fin 4) (H : ℚ)
    (O : OrderedSheets s.θ) (zl zh t : ℝ) (v : V) (X : Poly.Vec) :
    Middle.value (fun e => rowSurface ts theta j H O (if e then zh else zl)) t j X v =
      (rowSurface ts theta j H O (Middle.mix t zl zh) v).val j X := by
  simp only [Middle.value,Middle.mix,rowSurface,surface,Middle.Surface.val,Central.Bill.eval,Bool.false_eq_true,ite_true,ite_false]
  ring
end
end Kuramoto.Middle.HeavyRows
