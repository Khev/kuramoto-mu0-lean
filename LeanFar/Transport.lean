import LeanFar.Centered

/-! PROVED: rational affine substitution, positive denominator clearing, row
selection and active Gram submatrices. No compiler implementation is trusted. -/
namespace LeanFar
open LeanBench LeanBench.Sound
abbrev QLin := List (ℚ × Nat)
noncomputable def qev (v : Nat → ℝ) (L : QLin) : ℝ :=
  (L.map fun x => (x.1:ℝ)*v x.2).sum

def qscale (a : ℚ) (L : QLin) : QLin := L.map fun x => (a*x.1,x.2)
def substitute (table : Nat → QLin) (L : QLin) : QLin :=
  L.flatMap fun x => qscale x.1 (table x.2)

lemma qev_append (v : Nat → ℝ) (a b : QLin) :
    qev v (a++b) = qev v a+qev v b := by
  simp [qev,List.map_append,List.sum_append]

lemma qev_scale (v : Nat → ℝ) (a : ℚ) (L : QLin) :
    qev v (qscale a L) = (a:ℝ)*qev v L := by
  induction L with
  | nil => simp [qev,qscale]
  | cons x xs ih =>
    simp only [qscale,List.map_cons,qev,List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- Substitution is proved as an operation. -/
theorem qev_substitute (v : Nat → ℝ) (table : Nat → QLin) (L : QLin) :
    qev v (substitute table L) = qev (fun i => qev v (table i)) L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change qev v (qscale x.1 (table x.2) ++ substitute table xs) = _
    rw [qev_append,qev_scale,ih]
    rfl

lemma qev_congr (a b : Nat → ℝ) (L : QLin)
    (h : ∀ x ∈ L, a x.2 = b x.2) : qev a L = qev b L := by
  unfold qev
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [h x hx]

/-- Sparse verification needs bindings only for keys occurring in the row. -/
theorem substitute_binding (raw v : Nat → ℝ) (table : Nat → QLin) (L : QLin)
    (h : ∀ x ∈ L, qev v (table x.2) = raw x.2) :
    qev v (substitute table L) = qev raw L := by
  rw [qev_substitute]
  exact qev_congr _ _ _ h

def asRational (L : Lin) : QLin := L.map fun x => ((x.1:ℚ),x.2)
lemma qev_asRational (v : Nat → ℝ) (L : Lin) : qev v (asRational L) = ev v L := by
  simp [qev,asRational,ev,List.map_map,Function.comp_def]


def qinsert (c : ℚ) (k : Nat) : QLin → QLin
  | [] => [(c,k)]
  | (d,j)::xs => if k = j then (c+d,j)::xs else (d,j)::qinsert c k xs

def qnormal : QLin → QLin
  | [] => []
  | (c,k)::xs => qinsert c k (qnormal xs)

lemma qev_insert (v : Nat → ℝ) (c : ℚ) (k : Nat) (L : QLin) :
    qev v (qinsert c k L) = (c:ℝ)*v k+qev v L := by
  induction L with
  | nil => simp [qinsert,qev]
  | cons x xs ih =>
    obtain ⟨d,j⟩ := x
    by_cases hk : k = j
    · subst k
      simp only [qinsert,ite_true,qev,List.map_cons,List.sum_cons,Rat.cast_add]
      ring
    · simp only [qinsert,if_neg hk]
      change (d:ℝ)*v j+qev v (qinsert c k xs) = _
      rw [ih]
      simp only [qev,List.map_cons,List.sum_cons]
      ring

lemma qev_normal (v : Nat → ℝ) (L : QLin) : qev v (qnormal L) = qev v L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [qnormal,qev_insert,ih]
    rfl

/-- Pure rational checker; unlike a list equality, this permits cancellation,
merging duplicate keys and arbitrary term order. -/
def checkQEq (a b : QLin) : Bool :=
  (qnormal (a++qscale (-1) b)).all fun x => decide (x.1 = 0)

theorem checkQEq_sound (a b : QLin) (h : checkQEq a b = true) (v : Nat → ℝ) :
    qev v a = qev v b := by
  have hz : qev v (qnormal (a++qscale (-1) b)) = 0 := by
    unfold qev
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have he : p.1 = 0 := of_decide_eq_true (List.all_eq_true.mp h p hp)
    simp [he]
  rw [qev_normal,qev_append,qev_scale] at hz
  norm_num at hz
  linarith only [hz]

/-- A coefficient identity can be kernel-checked independently of semantics. -/
def Cleared (D : ℚ) (source : QLin) (target : Lin) : Prop :=
  checkQEq (asRational target) (qscale D source) = true

lemma cleared_value {D : ℚ} {source : QLin} {target : Lin}
    (h : Cleared D source target) (v : Nat → ℝ) :
    ev v target = (D:ℝ)*qev v source := by
  rw [← qev_asRational]
  change qev v (asRational target) = _
  rw [checkQEq_sound _ _ h v,qev_scale]

structure QModel where
  equations : Nat → QLin
  inequalities : Nat → QLin
  grams : Nat → Nat → Nat → QLin

structure QFeasible (m : QModel) (v : Nat → ℝ) : Prop where
  equations : ∀ i, qev v (m.equations i) = 0
  inequalities : ∀ i, 0 ≤ qev v (m.inequalities i)
  grams : ∀ g, Kuramoto.Far.PSDk (fun i j => qev v (m.grams g i j))

/-- Selected rows are explicitly related to raw rows. Arbitrary reordering and
removing duplicates need no separate compiler-correctness assumption. -/
structure Compilation (source : QModel) (target : Model) (table : Nat → QLin) where
  scale : ℚ
  positive : 0 < scale
  equationIndex : Nat → Nat
  inequalityIndex : Nat → Nat
  gramIndex : Nat → Nat
  featureIndex : Nat → Nat → Nat
  equations : ∀ i, Cleared scale (substitute table (source.equations (equationIndex i)))
    (target.equations i)
  inequalities : ∀ i, Cleared scale (substitute table (source.inequalities (inequalityIndex i)))
    (target.inequalities i)
  grams : ∀ g i j, Cleared scale
    (substitute table (source.grams (gramIndex g) (featureIndex g i) (featureIndex g j)))
    (target.grams g i j)

/-- Positive scaling, affine transport, row selection and PSD restriction preserve
physical feasibility. Normalized bounds may be included in the source model. -/
theorem Compilation.feasible {source : QModel} {target : Model} {table : Nat → QLin}
    (c : Compilation source target table) (raw v : Nat → ℝ)
    (hraw : QFeasible source raw) (hone : v 2 = 1)
    (binding : ∀ i, qev v (table i) = raw i) : Feasible target v := by
  have substValue (L : QLin) : qev v (substitute table L) = qev raw L :=
    substitute_binding raw v table L (fun _ _ => binding _)
  have hD : (0:ℝ) ≤ (c.scale:ℝ) := le_of_lt (by exact_mod_cast c.positive)
  refine ⟨hone,?_,?_,?_⟩
  · intro i
    rw [cleared_value (c.equations i),substValue,hraw.equations,mul_zero]
  · intro i
    rw [cleared_value (c.inequalities i),substValue]
    exact mul_nonneg hD (hraw.inequalities _)
  · intro g
    have hp := ((hraw.grams (c.gramIndex g)).comap (c.featureIndex g)).smul hD
    have he : kernelValue v (target.grams g) =
        fun i j => (c.scale:ℝ)*qev raw (source.grams (c.gramIndex g)
          (c.featureIndex g i) (c.featureIndex g j)) := by
      funext i j
      exact (cleared_value (c.grams g i j) v).trans (by rw [substValue])
    rw [he]
    exact hp

#print axioms qev_substitute
#print axioms Compilation.feasible
end LeanFar
