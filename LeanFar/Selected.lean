import LeanFar.Transport

/-! PROVED: the actual compiler row operations, including singleton PSD blocks
and normalized coordinate bounds, preserve physical feasibility. -/
namespace LeanFar
open LeanBench LeanBench.Sound

inductive InequalityOrigin where
  | source (i : Nat)
  | diagonal (g j : Nat)
  | lower (key : Nat)
  | upper (key : Nat)
  | zero
  deriving DecidableEq, Repr

def selectedInequality (source : QModel) (table : Nat → QLin) : InequalityOrigin → QLin
  | .source i => substitute table (source.inequalities i)
  | .diagonal g j => substitute table (source.grams g j j)
  | .lower k => [(1,2),(1,k)]
  | .upper k => [(1,2),(-1,k)]
  | .zero => []

lemma psd_diagonal {F : Type} {H : F → F → ℝ} (hp : Kuramoto.Far.PSDk H) (j : F) :
    0 ≤ H j j := by
  simpa [Kuramoto.Far.qf] using hp [(j,1)]

lemma selectedInequality_nonneg (source : QModel) (table : Nat → QLin)
    (raw v : Nat → ℝ) (hr : QFeasible source raw) (hone : v 2 = 1)
    (hbound : ∀ k, |v k| ≤ 1) (binding : ∀ k, qev v (table k) = raw k)
    (origin : InequalityOrigin) : 0 ≤ qev v (selectedInequality source table origin) := by
  have substValue (L : QLin) : qev v (substitute table L) = qev raw L :=
    substitute_binding raw v table L (fun _ _ => binding _)
  cases origin with
  | source i => simpa only [selectedInequality,substValue] using hr.inequalities i
  | diagonal g j =>
    simpa only [selectedInequality,substValue] using psd_diagonal (hr.grams g) j
  | lower k =>
    have h := (abs_le.mp (hbound k)).1
    simp only [selectedInequality,qev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Rat.cast_one,one_mul,hone,add_zero]
    linarith only [h]
  | upper k =>
    have h := (abs_le.mp (hbound k)).2
    simp only [selectedInequality,qev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,hone,add_zero]
    linarith only [h]
  | zero => exact le_refl 0

structure SelectedCompilation (source : QModel) (target : Model) (table : Nat → QLin) where
  scale : ℚ
  positive : 0 < scale
  equationIndex : Nat → Nat
  inequalityOrigin : Nat → InequalityOrigin
  gramIndex : Nat → Nat
  featureIndex : Nat → Nat → Nat
  equations : ∀ i, Cleared scale (substitute table (source.equations (equationIndex i)))
    (target.equations i)
  inequalities : ∀ i, Cleared scale (selectedInequality source table (inequalityOrigin i))
    (target.inequalities i)
  grams : ∀ g i j, Cleared scale
    (substitute table (source.grams (gramIndex g) (featureIndex g i) (featureIndex g j)))
    (target.grams g i j)

theorem SelectedCompilation.feasible {source : QModel} {target : Model} {table : Nat → QLin}
    (c : SelectedCompilation source target table) (raw v : Nat → ℝ)
    (hraw : QFeasible source raw) (hone : v 2 = 1) (hbound : ∀ k, |v k| ≤ 1)
    (binding : ∀ i, qev v (table i) = raw i) : Feasible target v := by
  have substValue (L : QLin) : qev v (substitute table L) = qev raw L :=
    substitute_binding raw v table L (fun _ _ => binding _)
  have hD : (0:ℝ) ≤ (c.scale:ℝ) := le_of_lt (by exact_mod_cast c.positive)
  refine ⟨hone,?_,?_,?_⟩
  · intro i
    rw [cleared_value (c.equations i),substValue,hraw.equations,mul_zero]
  · intro i
    rw [cleared_value (c.inequalities i)]
    exact mul_nonneg hD (selectedInequality_nonneg source table raw v hraw hone hbound binding _)
  · intro g
    have hp := ((hraw.grams (c.gramIndex g)).comap (c.featureIndex g)).smul hD
    have he : kernelValue v (target.grams g) =
        fun i j => (c.scale:ℝ)*qev raw (source.grams (c.gramIndex g)
          (c.featureIndex g i) (c.featureIndex g j)) := by
      funext i j
      exact (cleared_value (c.grams g i j) v).trans (by rw [substValue])
    rw [he]
    exact hp

#print axioms SelectedCompilation.feasible
end LeanFar
