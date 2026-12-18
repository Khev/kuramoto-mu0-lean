import Kuramoto.Kernel.FiniteLaw

open Finset
namespace Kuramoto.Kernel
variable {I D V : Type} [Fintype I] [Fintype D] [Fintype V]

/-- An affine row, with coefficients that may depend on the atom. -/
noncomputable def affineRow (c : I → V → ℝ) (L : I → V → D → ℝ)
    (i : I) (x : V) (A : D → ℝ) : ℝ := c i x + ∑ d, L i x d * A d

omit [Fintype V] in
lemma affineRow_mix (c : I → V → ℝ) (L : I → V → D → ℝ)
    (lam : I → ℝ) (hlam : ∑ i, lam i = 1) (vertex : I → D → ℝ) (i : I) (x : V) :
    affineRow c L i x (fun d => ∑ j, lam j * vertex j d) =
      ∑ j, lam j * affineRow c L i x (vertex j) := by
  unfold affineRow
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul, hlam, one_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro d _; ring

/-- Symmetrization is an exact identity before any sign hypothesis is applied. -/
lemma polarization_identity (lam : I → ℝ) (G : I → I → ℝ) :
    (∑ i, ∑ j, lam i * lam j * G i j) =
      (1/2 : ℝ) * ∑ i, ∑ j, lam i * lam j * (G i j + G j i) := by
  have hs : (∑ i, ∑ j, lam i * lam j * G j i) = ∑ i, ∑ j, lam i * lam j * G i j := by
    rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  simp only [mul_add, sum_add_distrib]
  rw [hs]; ring

/-- Pairwise polarized vertex bounds propagate to every convex combination.
The reserve q(x) may vanish on an origin slice. -/
theorem affine_polarization_lower (c : I → V → ℝ) (L : I → V → D → ℝ)
    (lam : I → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (vertex : I → D → ℝ) (q : V → ℝ)
    (hpair : ∀ i j x, 2 * q x ≤ affineRow c L i x (vertex j) + affineRow c L j x (vertex i))
    (x : V) :
    q x ≤ ∑ i, lam i * affineRow c L i x (fun d => ∑ j, lam j * vertex j d) := by
  simp_rw [affineRow_mix c L lam hlam1 vertex, mul_sum, ← mul_assoc]
  rw [polarization_identity]
  have hle : (∑ i, ∑ j, lam i * lam j * (2 * q x)) ≤
      ∑ i, ∑ j, lam i * lam j *
        (affineRow c L i x (vertex j) + affineRow c L j x (vertex i)) := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hpair i j x) (mul_nonneg (hlam0 i) (hlam0 j))
  have he : (∑ i, ∑ j, lam i * lam j * (2 * q x)) = 2 * q x := by
    simp only [← sum_mul, ← mul_sum, hlam1, one_mul, mul_one]
  rw [he] at hle; linarith

/-- Nonnegative combinations of valid integrated tests cannot have a positive reserve. -/
theorem polarization_contradiction (a : V → ℝ) (ha : ∀ x, 0 ≤ a x)
    (c : I → V → ℝ) (L : I → V → D → ℝ)
    (lam : I → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (vertex : I → D → ℝ) (q : V → ℝ) (hq : 0 < avg a q)
    (hpair : ∀ i j x, 2 * q x ≤ affineRow c L i x (vertex j) + affineRow c L j x (vertex i))
    (htest : ∀ i, avg a (fun x => affineRow c L i x (fun d => ∑ j, lam j * vertex j d)) ≤ 0) :
    False := by
  have hlow : avg a q ≤ avg a (fun x =>
      ∑ i, lam i * affineRow c L i x (fun d => ∑ j, lam j * vertex j d)) := by
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (affine_polarization_lower c L lam hlam0 hlam1 vertex q hpair x) (ha x)
  have he : avg a (fun x => ∑ i, lam i *
      affineRow c L i x (fun d => ∑ j, lam j * vertex j d)) =
      ∑ i, lam i * avg a (fun x => affineRow c L i x (fun d => ∑ j, lam j * vertex j d)) := by
    unfold avg; simp only [mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro x _; ring
  rw [he] at hlow
  have hnonpos : (∑ i, lam i * avg a (fun x =>
      affineRow c L i x (fun d => ∑ j, lam j * vertex j d))) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (htest i)
  linarith

/-- Every point in the convex hull of a finite indexed vertex family has normalized weights. -/
theorem convexHull_coordinates (vertex : I → D → ℝ) {A : D → ℝ}
    (hA : A ∈ convexHull ℝ (Set.range vertex)) :
    ∃ lam : I → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      A = fun d => ∑ i, lam i * vertex i d := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hA
  obtain ⟨s, w, hw, hw1, hrep⟩ := hA
  refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with hi
    · exact hw i hi
    · exact le_refl _
  · simpa using hw1
  · rw [affineCombination_eq_linear_combination s vertex w hw1] at hrep
    rw [← hrep]
    funext d
    simp

/-- Semantic finite-cover use of the previous theorem, explicitly on the actual convex hull. -/
theorem hull_polarization (c : I → V → ℝ) (L : I → V → D → ℝ)
    (vertex : I → D → ℝ) (q : V → ℝ)
    (hpair : ∀ i j x, 2 * q x ≤ affineRow c L i x (vertex j) + affineRow c L j x (vertex i))
    {A : D → ℝ} (hA : A ∈ convexHull ℝ (Set.range vertex)) :
    ∃ lam : I → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∀ x, q x ≤ ∑ i, lam i * affineRow c L i x A := by
  obtain ⟨lam, h0, h1, rfl⟩ := convexHull_coordinates vertex hA
  exact ⟨lam, h0, h1, affine_polarization_lower c L lam h0 h1 vertex q hpair⟩
end Kuramoto.Kernel
