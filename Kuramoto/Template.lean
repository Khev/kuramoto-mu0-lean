import Kuramoto.Blowup

/-!
# The split four-cluster template: equilibrium and stability

Clusters `0..6` are `Am, Ap, Bm, Bp, Cm, Cp, W` of the paper's Table II. The densities are taken
invariant under the reflection `Am ↔ Cp, Ap ↔ Cm, Bm ↔ Bp`. Everything here is exact algebra in
`ca = cos α, sa = sin α, cb = cos β, sb = sin β` and the densities `P₁ .. P₆`.
-/

open Finset

namespace Kuramoto

/-- Link densities. -/
def Pmat {K : Type} [Zero K] [One K] (P1 P2 P3 P4 P5 P6 : K) : Fin 7 → Fin 7 → K :=
  ![![1, 1, P1, P4, 0, 0, P5],
    ![1, 1, P2, P3, 0, 0, P6],
    ![P1, P2, 1, 1, P3, P4, 0],
    ![P4, P3, 1, 1, P2, P1, 0],
    ![0, 0, P3, P2, 1, 1, P6],
    ![0, 0, P4, P1, 1, 1, P5],
    ![P5, P6, 0, 0, P6, P5, 1]]

/-- Cosines of the phases. -/
def Cvec (ca sb : ℝ) : Fin 7 → ℝ := ![ca, ca, sb, -sb, -ca, -ca, 0]

/-- Sines of the phases. -/
def Svec (sa cb : ℝ) : Fin 7 → ℝ := ![-sa, sa, cb, cb, sa, -sa, -1]

/-- Relative sizes: six halves of size `1` and the whole cluster of size `X`. -/
def xvec {K : Type} [One K] (X : K) : Fin 7 → K := ![1, 1, 1, 1, 1, 1, X]

lemma exists_phase {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  have hn : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith
  have h0 : (⟨c, s⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero
  exact ⟨Complex.arg ⟨c, s⟩, by rw [Complex.cos_arg h0, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

/-- Sylvester's criterion for a ternary quadratic form. -/
lemma pd3 {a b c d e f : ℝ} (ha : 0 < a) (hab : 0 < a * b - d ^ 2)
    (hdet : 0 < a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) (x y z : ℝ) :
    0 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z ∧
    (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z ≤ 0 →
      x = 0 ∧ y = 0 ∧ z = 0) := by
  set q := a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z with hq
  set Δ := a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 with hΔ
  set m := a * b - d ^ 2 with hm
  have key : a * m * q = m * (a * x + d * y + e * z) ^ 2 + (m * y + (a * f - d * e) * z) ^ 2
      + a * Δ * z ^ 2 := by rw [hq, hΔ, hm]; ring
  have ham : 0 < a * m := mul_pos ha hab
  have t1 : 0 ≤ m * (a * x + d * y + e * z) ^ 2 := by positivity
  have t2 : 0 ≤ (m * y + (a * f - d * e) * z) ^ 2 := by positivity
  have t3 : 0 ≤ a * Δ * z ^ 2 := by positivity
  refine ⟨?_, fun hle => ?_⟩
  · by_contra h
    push Not at h
    nlinarith [mul_pos_of_neg_of_neg h (neg_neg_of_pos ham)]
  · have hle' : a * m * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ham.le hle
    have hz : z = 0 := by
      have : a * Δ * z ^ 2 = 0 := by linarith
      have haΔ : a * Δ ≠ 0 := (mul_pos ha hdet).ne'
      simpa [haΔ] using this
    have hy : y = 0 := by
      have : (m * y + (a * f - d * e) * z) ^ 2 = 0 := by linarith
      rw [hz] at this
      simpa [hab.ne'] using this
    have hx : x = 0 := by
      have : m * (a * x + d * y + e * z) ^ 2 = 0 := by linarith
      rw [hz, hy] at this
      simpa [hab.ne', ha.ne'] using this
    exact ⟨hx, hy, hz⟩

/-- The four equilibrium identities imply that all seven cluster fields vanish. -/
lemma template_equilibrium {ca sa cb sb X P1 P2 P3 P4 P5 P6 : ℝ}
    (E1 : 2 * sa * ca + P1 * (cb * ca + sb * sa) + P4 * (cb * ca - sb * sa) = X * P5 * ca)
    (E2 : -2 * sa * ca + P2 * (cb * ca - sb * sa) + P3 * (cb * ca + sb * sa) = X * P6 * ca)
    (E3 : P1 * (cb * ca + sb * sa) + P2 * (cb * ca - sb * sa) =
      2 * sb * cb + P3 * (cb * ca + sb * sa) + P4 * (cb * ca - sb * sa)) (c : Fin 7) :
    ∑ d, xvec X d * Pmat P1 P2 P3 P4 P5 P6 c d *
      (Svec sa cb d * Cvec ca sb c - Cvec ca sb d * Svec sa cb c) = 0 := by
  fin_cases c <;> simp [Fin.sum_univ_seven, xvec, Pmat, Svec, Cvec]
  · linear_combination E1
  · linear_combination E2
  · linear_combination -E3
  · linear_combination E3
  · linear_combination -E2
  · linear_combination -E1

/-- Positivity of the cluster-mode form from the two `3 × 3` determinant conditions. -/
lemma template_stable {ca sa cb sb X P1 P2 P3 P4 P5 P6 c0 c1 sp sm m1 m2 k1 k2 n1 n2 : ℝ}
    (hc0 : c0 = ca ^ 2 - sa ^ 2) (hc1 : c1 = cb ^ 2 - sb ^ 2)
    (hsp : sp = sb * ca + cb * sa) (hsm : sm = sb * ca - cb * sa)
    (hm1 : m1 = P1 * sm - P4 * sp) (hm2 : m2 = P2 * sp - P3 * sm)
    (hk1 : k1 = X * P5 * sa) (hk2 : k2 = X * P6 * sa)
    (hn1 : n1 = P1 * sm + P4 * sp) (hn2 : n2 = P2 * sp + P3 * sm)
    (e1 : 0 < m1 + m2) (e2 : 0 < k1 - k2)
    (e3 : 0 < (m1 + m2) * (k1 - k2) * (c0 + m1 + k1) - (m1 + m2) * k1 ^ 2 - (k1 - k2) * m1 ^ 2)
    (o1 : 0 < c0 + m1 + k1)
    (o2 : 0 < (c0 + m1 + k1) * (2 * c1 + (m1 + m2)) - n1 ^ 2)
    (o3 : 0 < (c0 + m1 + k1) * (2 * c1 + (m1 + m2)) * (m1 + m2 + (k1 - k2))
      + 2 * n1 * (m1 + k1) * (n1 + n2) - (c0 + m1 + k1) * (n1 + n2) ^ 2
      - (2 * c1 + (m1 + m2)) * (m1 + k1) ^ 2 - (m1 + m2 + (k1 - k2)) * n1 ^ 2)
    (y : Fin 7 → ℝ) (hy : ∃ c d, y c ≠ y d) :
    0 < ∑ c, xvec X c * ∑ d, xvec X d * Pmat P1 P2 P3 P4 P5 P6 c d *
      ((Cvec ca sb c * Cvec ca sb d + Svec sa cb c * Svec sa cb d) * (y c - y d) ^ 2) := by
  set z1 := (y 0 + y 5) / 2 with hz1
  set z2 := (y 1 + y 4) / 2 with hz2
  set z3 := (y 2 + y 3) / 2 with hz3
  set w1 := (y 0 - y 5) / 2 with hw1
  set w2 := (y 1 - y 4) / 2 with hw2
  set w3 := (y 2 - y 3) / 2 with hw3
  -- even sector, variables (z2 - z3, z2 - y 6, z1 - z2)
  have hE := pd3 (a := m1 + m2) (b := k1 - k2) (c := c0 + m1 + k1) (d := 0) (e := m1) (f := k1)
    e1 (by nlinarith [mul_pos e1 e2]) (by linarith) (z2 - z3) (z2 - y 6) (z1 - z2)
  -- odd sector, variables (w1 - w2, w3, w2)
  have hO := pd3 (a := c0 + m1 + k1) (b := 2 * c1 + (m1 + m2)) (c := m1 + m2 + (k1 - k2))
    (d := -n1) (e := m1 + k1) (f := -(n1 + n2)) o1 (by linarith) (by linarith)
    (w1 - w2) w3 w2
  set qE := (m1 + m2) * (z2 - z3) ^ 2 + (k1 - k2) * (z2 - y 6) ^ 2 + (c0 + m1 + k1) * (z1 - z2) ^ 2
    + 2 * 0 * (z2 - z3) * (z2 - y 6) + 2 * m1 * (z2 - z3) * (z1 - z2)
    + 2 * k1 * (z2 - y 6) * (z1 - z2) with hqE
  set qO := (c0 + m1 + k1) * (w1 - w2) ^ 2 + (2 * c1 + (m1 + m2)) * w3 ^ 2
    + (m1 + m2 + (k1 - k2)) * w2 ^ 2 + 2 * -n1 * (w1 - w2) * w3 + 2 * (m1 + k1) * (w1 - w2) * w2
    + 2 * -(n1 + n2) * w3 * w2 with hqO
  have id : ∑ c, xvec X c * ∑ d, xvec X d * Pmat P1 P2 P3 P4 P5 P6 c d *
      ((Cvec ca sb c * Cvec ca sb d + Svec sa cb c * Svec sa cb d) * (y c - y d) ^ 2)
      = 4 * (qE + qO) := by
    rw [hqE, hqO, hz1, hz2, hz3, hw1, hw2, hw3, hc0, hc1, hm1, hm2, hk1, hk2, hn1, hn2, hsp, hsm]
    simp [Fin.sum_univ_seven, xvec, Pmat, Svec, Cvec]
    ring
  rw [id]
  by_contra hcon
  push Not at hcon
  obtain ⟨hE0, hE1⟩ := hE
  obtain ⟨hO0, hO1⟩ := hO
  obtain ⟨a1, a2, a3⟩ := hE1 (by linarith)
  obtain ⟨b1, b2, b3⟩ := hO1 (by linarith)
  obtain ⟨c, d, hcd⟩ := hy
  apply hcd
  have all : ∀ c, y c = y 6 := by
    intro c
    fin_cases c <;> simp <;> linarith
  rw [all c, all d]

end Kuramoto
