import LeanFar.Rows

/-! PROVED: unrestricted raw Fourier-coordinate interpretation and canonicalization
identities. This reads actual moments, not independently free real variables. -/
open ComplexConjugate
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

inductive RawCoord where
  | vertex (marks : List Int)
  | edge (a b : Int) (marks : List Int)
  deriving DecidableEq, Repr

noncomputable def RawCoord.value : RawCoord → ℝ
  | .vertex ks => (marks s ks).re
  | .edge a b ks => (s.N a b*marks s ks).re

lemma marks_perm {a b : List Int} (hp : a.Perm b) : marks s a = marks s b := by
  exact (hp.map s.rho).prod_eq

lemma marks_no_zero (ks : List Int) : marks s (ks.filter (fun k => k != 0)) = marks s ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases hk : k = 0
    · subst k
      simp [marks_cons,s.rho_zero,ih]
    · simp [hk,marks_cons,ih]

lemma vertex_perm {a b : List Int} (hp : a.Perm b) :
    RawCoord.value s (.vertex a) = RawCoord.value s (.vertex b) := by
  simp only [RawCoord.value,marks_perm s hp]

lemma edge_perm (a b : Int) {ks ls : List Int} (hp : ks.Perm ls) :
    RawCoord.value s (.edge a b ks) = RawCoord.value s (.edge a b ls) := by
  simp only [RawCoord.value,marks_perm s hp]

lemma vertex_neg (ks : List Int) :
    RawCoord.value s (.vertex (ks.map Neg.neg)) = RawCoord.value s (.vertex ks) := by
  simp only [RawCoord.value,← marks_conj,Complex.conj_re]

lemma edge_neg (a b : Int) (ks : List Int) :
    RawCoord.value s (.edge (-a) (-b) (ks.map Neg.neg)) =
      RawCoord.value s (.edge a b ks) := by
  simp only [RawCoord.value,← s.conj_N,← marks_conj,← map_mul,Complex.conj_re]

lemma edge_swap (a b : Int) (ks : List Int) :
    RawCoord.value s (.edge a b ks) = RawCoord.value s (.edge b a ks) := by
  simp only [RawCoord.value,s.N_symm a b]

lemma vertex_no_zero (ks : List Int) :
    RawCoord.value s (.vertex (ks.filter (fun k => k != 0))) = RawCoord.value s (.vertex ks) := by
  simp only [RawCoord.value,marks_no_zero]

lemma edge_no_zero (a b : Int) (ks : List Int) :
    RawCoord.value s (.edge a b (ks.filter (fun k => k != 0))) =
      RawCoord.value s (.edge a b ks) := by
  simp only [RawCoord.value,marks_no_zero]

lemma RawCoord.abs_value_le (c : RawCoord) : |c.value s| ≤ 1 := by
  cases c with
  | vertex ks => exact (Complex.abs_re_le_norm _).trans (marks_norm s ks)
  | edge a b ks =>
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_mul (s.norm_N_le a b) (marks_norm s ks) (norm_nonneg _) zero_le_one).trans
      (by norm_num)

/-- The affine checker convention: constant 1 at key 2, coordinate i at key i+3.
Unused keys and absent table entries interpret as 0. -/
noncomputable def rawTableValue (table : List RawCoord) (key : Nat) : ℝ :=
  if key = 2 then 1 else if 3 ≤ key then
    match table[key-3]? with
    | none => 0
    | some c => c.value s
  else 0

lemma rawTable_one (table : List RawCoord) : rawTableValue s table 2 = 1 := by
  simp [rawTableValue]

lemma rawTable_entry (table : List RawCoord) (i : Nat) (c : RawCoord)
    (h : table[i]? = some c) : rawTableValue s table (i+3) = c.value s := by
  have hn : i+3 ≠ 2 := by omega
  simp [rawTableValue,hn,h]

lemma rawTable_bound (table : List RawCoord) (k : Nat) : |rawTableValue s table k| ≤ 1 := by
  unfold rawTableValue
  split_ifs
  · norm_num
  · split
    · norm_num
    · exact RawCoord.abs_value_le s _
  · norm_num


lemma neutral_marks (k : Int) (ks : List Int) :
    marks s ([-k,k]++ks) = (invariant s k:ℂ)*marks s ks := by
  simp only [List.cons_append,List.nil_append,marks_cons]
  rw [← mul_assoc,neutral_pair]

def RawCoord.localize (k : Int) : RawCoord → RawCoord
  | .vertex ks => .vertex ([-k,k]++ks)
  | .edge a b ks => .edge a b ([-k,k]++ks)

lemma RawCoord.localize_value (k : Int) (c : RawCoord) :
    (c.localize k).value s = invariant s k*c.value s := by
  cases c with
  | vertex ks =>
    simp only [RawCoord.localize,RawCoord.value,neutral_marks,Complex.re_ofReal_mul]
  | edge a b ks =>
    simp only [RawCoord.localize,RawCoord.value,neutral_marks]
    rw [show s.N a b*((invariant s k:ℂ)*marks s ks) =
      (invariant s k:ℂ)*(s.N a b*marks s ks) by ring,Complex.re_ofReal_mul]

abbrev RawExpr := List (Int × RawCoord)
noncomputable def rawExprValue (e : RawExpr) : ℝ :=
  (e.map fun x => (x.1:ℝ)*x.2.value s).sum

def localizeExpr (k : Int) (e : RawExpr) : RawExpr :=
  e.map fun x => (x.1,x.2.localize k)

lemma localizeExpr_value (k : Int) (e : RawExpr) :
    rawExprValue s (localizeExpr k e) = invariant s k*rawExprValue s e := by
  induction e with
  | nil => simp [localizeExpr,rawExprValue]
  | cons x xs ih =>
    simp only [localizeExpr,List.map_cons,rawExprValue,List.sum_cons] at ih ⊢
    rw [RawCoord.localize_value,ih]
    ring

/-- Physical interval multipliers preserve every necessary scalar row. -/
lemma localizeExpr_nonneg (k : Int) (e : RawExpr)
    (he : 0 ≤ rawExprValue s e) : 0 ≤ rawExprValue s (localizeExpr k e) := by
  rw [localizeExpr_value]
  exact mul_nonneg (invariant_nonneg s k) he

lemma marks_amplitude (ks : List Int) (A : Int → ℝ)
    (ha : ∀ k ∈ ks, ‖s.rho k‖ ≤ A k) :
    ‖marks s ks‖ ≤ (ks.map A).prod := by
  induction ks with
  | nil => simp [marks]
  | cons k ks ih =>
    have hk := ha k (by simp)
    have ht := ih (fun j hj => ha j (by simp [hj]))
    rw [marks_cons,norm_mul,List.map_cons,List.prod_cons]
    exact mul_le_mul hk ht (norm_nonneg _) ((norm_nonneg _).trans hk)

/-- Isolated Fourier marks carry their individual amplitude caps; the edge factor costs ≤1. -/
lemma rawCoord_amplitude (c : RawCoord) (A : Int → ℝ)
    (ha : ∀ k ∈ (match c with | .vertex ks => ks | .edge _ _ ks => ks),
      ‖s.rho k‖ ≤ A k) :
    |c.value s| ≤ ((match c with | .vertex ks => ks | .edge _ _ ks => ks).map A).prod := by
  cases c with
  | vertex ks => exact (Complex.abs_re_le_norm _).trans (marks_amplitude s ks A ha)
  | edge a b ks =>
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (s.norm_N_le a b)).trans
      (marks_amplitude s ks A ha)

#print axioms localizeExpr_value
#print axioms rawCoord_amplitude
#print axioms RawCoord.abs_value_le
#print axioms rawTable_bound
end Kuramoto.Mu0.LeanFar
