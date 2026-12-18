import Kuramoto.P3.EdgeFrame
import Kuramoto.P3.Square

/-! PROVED. The edge frame is assembled from a SimpleGraph. The edge energy
is the existing potential difference and both chart forces are projections of
the existing field. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3

variable {V : Type} {X Z : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def phaseInChart (p : V → ℝ) (C : V → X) (W : V → Z) (x : X) (z : Z) (i : V) :=
  p i+inner ℝ (C i) x+inner ℝ (W i) z

noncomputable def graphFrame (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (C : V → X) (W : V → Z) : EdgeFrame (V×V) X Z where
  phase e := if e.1 < e.2 ∧ G.Adj e.1 e.2 then p e.1-p e.2 else 0
  rigid e := if e.1 < e.2 ∧ G.Adj e.1 e.2 then C e.1-C e.2 else 0
  stiff e := if e.1 < e.2 ∧ G.Adj e.1 e.2 then W e.1-W e.2 else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (C : V → X) (W : V → Z)

/-- Symmetric oriented edge sums count each edge once. -/
private lemma orient_sum {M : Type*} [AddCommMonoid M] (f : V → V → M)
    (hs : ∀ i j, f i j=f j i) :
    (∑ i, ∑ j, if i<j ∧ G.Adj i j then f i j else 0)+
    (∑ i, ∑ j, if i<j ∧ G.Adj i j then f i j else 0) =
    ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt_of_gt h]
  · subst j; simp
  · simp [h,not_lt_of_gt h,G.adj_comm j i,hs j i]

lemma graphFrame_rows (hC : ∀ i, ‖C i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1) :
    (graphFrame G p C W).rowsBounded := by
  rintro ⟨i,j⟩
  by_cases h : i<j ∧ G.Adj i j
  · simp only [graphFrame,h, and_self,if_true]
    constructor
    · linarith [norm_sub_le (C i) (C j),hC i,hC j]
    · linarith [norm_sub_le (W i) (W j),hW i,hW j]
  · simp [graphFrame,h]

lemma graphFrame_square_rows (hf : IsFlat G p) (hs : IsSquare p)
    (hC : ∀ i j, G.Adj i j → Real.cos (p i-p j)=1 → C i=C j) :
    (graphFrame G p C W).squareRows := by
  rintro ⟨i,j⟩
  by_cases h : i<j ∧ G.Adj i j
  · simp only [graphFrame,h, and_self,if_true]
    rcases flat_square_edge_cos G hf hs h.2 with hc|hc
    · exact Or.inr (sub_eq_zero.mpr (hC _ _ h.2 hc))
    · exact Or.inl hc
  · simp [graphFrame,h]

private lemma angle_edge (x : X) (z : Z) (i j : V) (h : i<j ∧ G.Adj i j) :
    (graphFrame G p C W).angle x z (i,j) =
    phaseInChart p C W x z i-phaseInChart p C W x z j := by
  simp [graphFrame,EdgeFrame.angle,h,phaseInChart,inner_sub_left]
  ring

lemma graphFrame_energy (x : X) (z : Z) :
    (graphFrame G p C W).energy x z = potential G (phaseInChart p C W x z)-potential G p := by
  let θ := phaseInChart p C W x z
  let f := fun i j => Real.cos (p i-p j)-Real.cos (θ i-θ j)
  have hs (i j) : f i j=f j i := by dsimp [f]; rw [← neg_sub (p j), ← neg_sub (θ j),Real.cos_neg,Real.cos_neg]
  have he : (graphFrame G p C W).energy x z = ∑ i, ∑ j, if i<j ∧ G.Adj i j then f i j else 0 := by
    unfold EdgeFrame.energy
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i<j ∧ G.Adj i j
    · rw [angle_edge G p C W _ _ _ _ h]
      simp [graphFrame,h,f,θ]
    · simp [graphFrame,EdgeFrame.angle,h]
  have hd : (∑ i, ∑ j, if G.Adj i j then f i j else 0) =
    (∑ i, ∑ j, if G.Adj i j then 1-Real.cos (θ i-θ j) else 0)-
    (∑ i, ∑ j, if G.Adj i j then 1-Real.cos (p i-p j) else 0) := by
    simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp [f]
  change _ = potential G θ-potential G p
  rw [he]
  unfold potential
  linarith only [orient_sum G f hs,hd]

/-- Projection of the actual graph field into any linear chart rows. -/
private lemma orient_force {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (θ : V → ℝ) (A : V → Y) :
    (∑ i, ∑ j, if i<j ∧ G.Adj i j then Real.sin (θ i-θ j) • (A i-A j) else 0) =
    -∑ i, field G θ i • A i := by
  let f := fun i j => Real.sin (θ i-θ j) • (A i-A j)
  have hs (i j) : f i j=f j i := by
    dsimp [f]; rw [← neg_sub (θ j),← neg_sub (A j), Real.sin_neg, neg_smul,smul_neg,neg_neg]
  let row := ∑ i, field G θ i • A i
  have h1 : (∑ i, ∑ j, if G.Adj i j then Real.sin (θ i-θ j) • A i else 0) = -row := by
    dsimp [row,field]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_smul, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs
    · rw [← neg_sub (θ j) (θ i),Real.sin_neg,neg_smul]
    · simp
  have h2 : (∑ i, ∑ j, if G.Adj i j then Real.sin (θ i-θ j) • A j else 0) = row := by
    dsimp [row,field]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_smul]
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j <;> simp [h,G.adj_comm j i]
  have h3 : (∑ i, ∑ j, if G.Adj i j then f i j else 0) = -row-row := by
    rw [← h1,← h2]
    simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp [f,smul_sub]
  have h4 := (orient_sum G f hs).trans h3
  change _ = -row
  change _+_ = -row-row at h4
  rw [← two_smul ℝ,sub_eq_add_neg,← two_smul ℝ] at h4
  exact (smul_right_injective Y (by norm_num : (2:ℝ) ≠ 0)) h4

lemma graphFrame_gx (x : X) (z : Z) :
    (graphFrame G p C W).gx x z = -∑ i, field G (phaseInChart p C W x z) i • C i := by
  rw [← orient_force G]
  unfold EdgeFrame.gx
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i<j ∧ G.Adj i j
  · rw [angle_edge G p C W _ _ _ _ h]
    simp [graphFrame,h]
  · simp [graphFrame,h]

lemma graphFrame_gz (x : X) (z : Z) :
    (graphFrame G p C W).gz x z = -∑ i, field G (phaseInChart p C W x z) i • W i := by
  rw [← orient_force G]
  unfold EdgeFrame.gz
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i<j ∧ G.Adj i j
  · rw [angle_edge G p C W _ _ _ _ h]
    simp [graphFrame,h]
  · simp [graphFrame,h]

#print axioms graphFrame_energy
#print axioms graphFrame_gx
end Kuramoto.P3
