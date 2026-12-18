import Kuramoto.Defs
import Kuramoto.LocalMin

/-! Finite atomic laws and the common signed-kernel inequality. All sums are finite.
No equilibrium or stability is asserted at interpolation vertices. -/

open Finset
namespace Kuramoto.Kernel

variable {V : Type} [Fintype V]

noncomputable def avg (a f : V → ℝ) : ℝ := ∑ i, a i * f i
noncomputable def pair (a : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * f i j

lemma avg_add (a f g : V → ℝ) : avg a (f + g) = avg a f + avg a g := by
  simp [avg, mul_add, sum_add_distrib]
lemma avg_smul (a f : V → ℝ) (c : ℝ) : avg a (fun i => c * f i) = c * avg a f := by
  simp [avg, mul_left_comm, mul_sum]
lemma pair_add (a : V → ℝ) (f g : V → V → ℝ) :
    pair a (fun i j => f i j + g i j) = pair a f + pair a g := by
  simp [pair, mul_add, sum_add_distrib]
lemma pair_smul (a : V → ℝ) (f : V → V → ℝ) (c : ℝ) :
    pair a (fun i j => c * f i j) = c * pair a f := by
  simp [pair, mul_left_comm, mul_sum, mul_assoc]
lemma pair_swap (a : V → ℝ) (f : V → V → ℝ) :
    pair a (fun i j => f j i) = pair a f := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring
lemma pair_mono {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) {f g : V → V → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : pair a f ≤ pair a g := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (ha i) (ha j))
lemma avg_nonneg {a f : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg a f := sum_nonneg fun i _ => mul_nonneg (ha i) (hf i)

/-- The hypotheses supplied by a finite graph front end. Zero-mass atoms are permitted. -/
structure Law (V : Type) [Fintype V] where
  mass : V → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  mass_sum : ∑ i, mass i = 1
  phase : V → ℝ
  link : V → V → ℝ
  symm : ∀ i j, link i j = link j i
  link_nonneg : ∀ i j, 0 ≤ link i j
  link_le_one : ∀ i j, link i j ≤ 1
  torque : ∀ i, ∑ j, mass j * link i j * Real.sin (phase j - phase i) = 0
  hess : ∀ f : V → ℝ,
    0 ≤ pair mass (fun i j => link i j * Real.cos (phase j - phase i) * (f i - f j)^2)

namespace Law
variable (s : Law V)
noncomputable def degree (i : V) : ℝ := ∑ j, s.mass j * s.link i j

/-- Euclidean vectors are represented by finitely many real coordinates. -/
noncomputable def kernel {D : Type} [Fintype D]
    (B T : V → ℝ) (v : D → V → ℝ) (i j : V) : ℝ :=
  B i + B j + (T i - T j) * Real.sin (s.phase j - s.phase i) +
    Real.cos (s.phase j - s.phase i) * ∑ k, (v k i - v k j)^2

lemma degree_identity (B : V → ℝ) :
    pair s.mass (fun i j => s.link i j * (B i + B j)) =
      2 * avg s.mass (fun i => B i * s.degree i) := by
  have h : pair s.mass (fun i j => s.link i j * B j) =
      pair s.mass (fun i j => s.link i j * B i) := by
    rw [← pair_swap]
    congr 1; funext i j; rw [s.symm j i]
  have h' : pair s.mass (fun i j => s.link i j * B i) =
      avg s.mass (fun i => B i * s.degree i) := by
    unfold pair avg degree
    apply sum_congr rfl; intro i _
    simp only [mul_sum]
    apply sum_congr rfl; intro j _; ring
  simp_rw [mul_add]
  rw [pair_add, h, h']; ring

lemma torque_identity (T : V → ℝ) :
    pair s.mass (fun i j => s.link i j *
      ((T i - T j) * Real.sin (s.phase j - s.phase i))) = 0 := by
  have h : pair s.mass (fun i j => s.link i j *
      (T i * Real.sin (s.phase j - s.phase i))) = 0 := by
    unfold pair
    have he : ∀ i, (∑ j, s.mass i * s.mass j *
        (s.link i j * (T i * Real.sin (s.phase j - s.phase i)))) =
        s.mass i * T i * ∑ j, s.mass j * s.link i j *
          Real.sin (s.phase j - s.phase i) := by
      intro i; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    simp_rw [he, s.torque, mul_zero]; simp
  have h' : pair s.mass (fun i j => s.link i j *
      (T j * Real.sin (s.phase j - s.phase i))) = 0 := by
    rw [← pair_swap]
    have he : (fun i j => s.link j i * (T i * Real.sin (s.phase i - s.phase j))) =
        (fun i j => -1 * (s.link i j * (T i * Real.sin (s.phase j - s.phase i)))) := by
      funext i j
      rw [s.symm j i, ← neg_sub (s.phase j), Real.sin_neg]; ring
    rw [he, pair_smul, h, mul_zero]
  calc
    _ = pair s.mass (fun i j => s.link i j *
        (T i * Real.sin (s.phase j - s.phase i))) +
        pair s.mass (fun i j => -1 * (s.link i j *
          (T j * Real.sin (s.phase j - s.phase i)))) := by
      rw [← pair_add]; congr 1; funext i j; ring
    _ = 0 := by rw [pair_smul, h, h']; ring

lemma vector_hess_nonneg {D : Type} [Fintype D] (v : D → V → ℝ) :
    0 ≤ pair s.mass (fun i j => s.link i j * Real.cos (s.phase j - s.phase i) *
      ∑ k, (v k i - v k j)^2) := by
  have he : pair s.mass (fun i j => s.link i j * Real.cos (s.phase j - s.phase i) *
      ∑ k, (v k i - v k j)^2) =
      ∑ k, pair s.mass (fun i j => s.link i j * Real.cos (s.phase j - s.phase i) *
        (v k i - v k j)^2) := by
    unfold pair
    simp only [mul_sum]
    calc
      _ = ∑ i, ∑ k, ∑ j, s.mass i * s.mass j *
          (s.link i j * Real.cos (s.phase j - s.phase i) * (v k i - v k j)^2) := by
        apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = _ := sum_comm
  rw [he]; exact sum_nonneg fun k _ => s.hess (v k)

/-- The analytic kernel theorem: degree + zero torque + Hessian PSD. -/
theorem common_inequality {D : Type} [Fintype D] {m : ℝ}
    (hm : ∀ i, m ≤ s.degree i) (B T : V → ℝ) (v : D → V → ℝ)
    (hB : ∀ i, 0 ≤ B i) :
    2 * m * avg s.mass B ≤
      pair s.mass (fun i j => s.link i j * s.kernel B T v i j) := by
  have hd : m * avg s.mass B ≤ avg s.mass (fun i => B i * s.degree i) := by
    rw [← avg_smul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by nlinarith [hm i, hB i]) (s.mass_nonneg i)
  have he : pair s.mass (fun i j => s.link i j * s.kernel B T v i j) =
      pair s.mass (fun i j => s.link i j * (B i + B j)) +
      pair s.mass (fun i j => s.link i j *
        ((T i - T j) * Real.sin (s.phase j - s.phase i))) +
      pair s.mass (fun i j => s.link i j * Real.cos (s.phase j - s.phase i) *
        ∑ k, (v k i - v k j)^2) := by
    rw [← pair_add, ← pair_add]; congr 1; funext i j; simp [kernel]; ring
  rw [he, s.degree_identity, s.torque_identity]
  linarith [s.vector_hess_nonneg v]

/-- Signed majorants are sound even where the kernel is negative. -/
lemma signed_majorant {p w R : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hR : 0 ≤ R) (hw : w ≤ R) : p * w ≤ R := by
  calc p * w ≤ p * R := mul_le_mul_of_nonneg_left hw hp
    _ ≤ 1 * R := mul_le_mul_of_nonneg_right hp1 hR
    _ = R := one_mul _

/-- Charges remain inside the linked product; the majorant uses the full product. -/
theorem majorant_inequality {D : Type} [Fintype D] {m : ℝ}
    (hm : ∀ i, m ≤ s.degree i) (B T : V → ℝ) (v : D → V → ℝ)
    (hB : ∀ i, 0 ≤ B i) (J R : V → V → ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hw : ∀ i j, s.kernel B T v i j + J i j ≤ R i j) :
    2 * m * avg s.mass B + pair s.mass (fun i j => s.link i j * J i j) ≤
      pair s.mass R := by
  have h1 := s.common_inequality hm B T v hB
  have h2 := pair_mono s.mass_nonneg (fun i j =>
    signed_majorant (s.link_nonneg i j) (s.link_le_one i j) (hR i j) (hw i j))
  have he : pair s.mass (fun i j => s.link i j * (s.kernel B T v i j + J i j)) =
      pair s.mass (fun i j => s.link i j * s.kernel B T v i j) +
      pair s.mass (fun i j => s.link i j * J i j) := by
    simp_rw [mul_add]; exact pair_add _ _ _
  rw [he] at h2; linarith

/-- A declared integral decomposition with a strictly positive residual is impossible. -/
theorem residual_contradiction {D : Type} [Fintype D] {m : ℝ}
    (hm : ∀ i, m ≤ s.degree i) (B T : V → ℝ) (v : D → V → ℝ)
    (hB : ∀ i, 0 ≤ B i) (J R : V → V → ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hw : ∀ i j, s.kernel B T v i j + J i j ≤ R i j)
    (residual : ℝ) (hpos : 0 < residual)
    (hdecomp : pair s.mass R ≤ 2 * m * avg s.mass B +
      pair s.mass (fun i j => s.link i j * J i j) - residual) : False := by
  have := s.majorant_inequality hm B T v hB J R hR hw
  linarith
end Law
end Kuramoto.Kernel
