import Kuramoto.Family

/-!
# Main theorem: `μ_c ≥ μ₀ = (4 + 2q*)/(7 + q*)`
-/

open Finset Filter Topology

namespace Kuramoto

open Fam

lemma cast_Pmat (a b c d e f : ℚ) (i j : Fin 7) :
    ((Pmat a b c d e f i j : ℚ) : ℝ) = Pmat (a : ℝ) b c d e f i j := by
  fin_cases i <;> fin_cases j <;> simp [Pmat]

lemma Pmat_symm {K : Type} [Zero K] [One K] (a b c d e f : K) (i j : Fin 7) :
    Pmat a b c d e f i j = Pmat a b c d e f j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma Pmat_diag {K : Type} [Zero K] [One K] (a b c d e f : K) (i : Fin 7) :
    Pmat a b c d e f i i = 1 := by
  fin_cases i <;> rfl

lemma Pmat_mem {a b c d e f : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) (i j : Fin 7) :
    0 ≤ Pmat a b c d e f i j ∧ Pmat a b c d e f i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [Pmat] <;> assumption

/-- All link cosines are at least `-1/9`. -/
lemma link_cos {ca sa cb sb a b c d e f : ℝ} (h1 : ca ^ 2 + sa ^ 2 = 1) (h2 : cb ^ 2 + sb ^ 2 = 1)
    (c0 : 0 < ca ^ 2 - sa ^ 2) (c1 : 0 < cb ^ 2 - sb ^ 2)
    (s1 : sb * ca + cb * sa < 1 / 9) (s2 : -(1 / 9) < sb * ca + cb * sa)
    (s3 : sb * ca - cb * sa < 1 / 9) (s4 : -(1 / 9) < sb * ca - cb * sa)
    (s5 : sa < 1 / 9) (s6 : -(1 / 9) < sa) (i j : Fin 7) (hP : Pmat a b c d e f i j ≠ 0) :
    -(1 / 9) ≤ Cvec ca sb i * Cvec ca sb j + Svec sa cb i * Svec sa cb j := by
  fin_cases i <;> fin_cases j <;> simp [Pmat, Cvec, Svec] at hP ⊢ <;> nlinarith

lemma exists_rat_of_eventually {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (0 : ℝ), p r) :
    ∃ r : ℚ, 0 < r ∧ p r := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨r, h0, h1⟩ := exists_rat_btwn hε
  refine ⟨r, by exact_mod_cast h0, hp ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact h1

set_option maxHeartbeats 2000000 in
/-- The graphs built from one good rational parameter. -/
theorem exists_graph_of_params {q w r : ℚ} {μ : ℝ} (hq0 : (1 / 2 : ℝ) < q) (hq1 : (q : ℝ) < 1)
    (hr : 0 < r) (hG : Good (q : ℝ) w (yOf (q : ℝ) w) r)
    (g1 : μ * (7 + q) < 3 + P1 (r : ℝ) + q + R5 (q : ℝ) w r - 1)
    (g2 : μ * (7 + q) < 2 + P2 (q : ℝ) (yOf (q : ℝ) w) r + P3 (w : ℝ) (yOf (q : ℝ) w) r
      + R6 (q : ℝ) w (yOf (q : ℝ) w) r)
    (g3 : μ * (7 + q) < 2 + P1 (r : ℝ) + P2 (q : ℝ) (yOf (q : ℝ) w) r
      + P3 (w : ℝ) (yOf (q : ℝ) w) r + q)
    (g4 : μ * (7 + q) < 2 * P5 (q : ℝ) w r + 2 * P6 (q : ℝ) w (yOf (q : ℝ) w) r + (1 + q))
    (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (θ : V → ℝ),
      M ≤ Fintype.card V ∧ ConnectivityGE G μ ∧ IsStrictlyStable G θ ∧ ¬ IsSync θ := by
  -- rational densities
  set y : ℚ := yOf q w with hy
  have hyc : ((y : ℚ) : ℝ) = yOf (q : ℝ) w := by rw [hy]; unfold yOf; push_cast; ring
  rw [← hyc] at hG g2 g3 g4
  set P : Fin 7 → Fin 7 → ℚ := Pmat (P1 r) (P2 q y r) (P3 w y r) q (P5 q w r) (P6 q w y r) with hPdef
  have hPR : ∀ c d, ((P c d : ℚ) : ℝ) = Pmat (P1 (r : ℝ)) (P2 (q : ℝ) y r) (P3 (w : ℝ) y r) (q : ℝ)
      (P5 (q : ℝ) w r) (P6 (q : ℝ) w y r) c d := by
    intro c d
    rw [hPdef, cast_Pmat]
    have e1 : ((P1 r : ℚ) : ℝ) = P1 (r : ℝ) := by unfold P1; push_cast; ring
    have e2 : ((P2 q y r : ℚ) : ℝ) = P2 (q : ℝ) y r := by unfold P2; push_cast; ring
    have e3 : ((P3 w y r : ℚ) : ℝ) = P3 (w : ℝ) y r := by
      simp only [P3, P1, xh, sB, cb, cp, ca, sA, cm]; push_cast; ring
    have e4 : ((P5 q w r : ℚ) : ℝ) = P5 (q : ℝ) w r := by
      simp only [P5, R5, P1, sB, cb, cp, ca, sA, cm]; push_cast; ring
    have e5 : ((P6 q w y r : ℚ) : ℝ) = P6 (q : ℝ) w y r := by
      simp only [P6, R6, P3, P2, P1, xh, sB, cb, cp, ca, sA, cm]; push_cast; ring
    rw [e1, e2, e3, e4, e5]
  clear_value P y
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  generalize hqq : (q : ℝ) = Q at *
  generalize (w : ℝ) = W at *
  generalize (r : ℝ) = R at *
  generalize (y : ℝ) = Y at *
  -- trigonometric identities
  have hD1 : (1 + R ^ 2) ≠ 0 := by positivity
  have hD2 : (1 + W ^ 2 * R ^ 2) ≠ 0 := by positivity
  have t1 : ca R ^ 2 + (R * sA R) ^ 2 = 1 := by unfold ca sA; field_simp; ring
  have t2 : cb W R ^ 2 + (R * sB W R) ^ 2 = 1 := by unfold cb sB; field_simp; ring
  have t3 : 1 - cb W R = R ^ 2 * (W * sB W R) := by unfold cb sB; field_simp; ring
  have hca := hG.ca_pos.ne'
  have hcm := hG.cm_pos.ne'
  have hX : (1 + Q) ≠ 0 := by linarith
  have hR5 : R5 Q W R * ca R = 2 * R * sA R * ca R + P1 R * cm W R + Q * cp W R := by
    unfold R5; field_simp
  have hR6 : R6 Q W Y R * ca R =
      -2 * R * sA R * ca R + P2 Q Y R * cp W R + P3 W Y R * cm W R := by
    unfold R6; field_simp
  have hP5 : (1 + Q) * P5 Q W R = R5 Q W R := by unfold P5; field_simp
  have hP6 : (1 + Q) * P6 Q W Y R = R6 Q W Y R := by unfold P6; field_simp
  have hxh : xh W Y R * cm W R = 2 * sB W R * cb W R - Y * cp W R := by unfold xh; field_simp
  have hP1 : P1 R = 1 - 10 * R := rfl
  have hP2 : P2 Q Y R = Q + R * Y := rfl
  have hP3 : P3 W Y R = P1 R - R * xh W Y R := rfl
  have hcp : cp W R = cb W R * ca R - R ^ 2 * (sB W R * sA R) := rfl
  have hcm' : cm W R = cb W R * ca R + R ^ 2 * (sB W R * sA R) := rfl
  have hsp : sp W R = sB W R * ca R + cb W R * sA R := rfl
  have hsm : sm W R = sB W R * ca R - cb W R * sA R := rfl
  have hMh : Mh W Y R = xh W Y R * sm W R + Y * sp W R := rfl
  have hKh : Kh W Y R * ca R = sA R * (4 * sA R * ca R + xh W Y R * cm W R - Y * cp W R) := by
    unfold Kh; field_simp
  have hM1h : M1h Q W R = P1 R * sm W R - Q * sp W R := rfl
  have hN1h : N1h Q W R = P1 R * sm W R + Q * sp W R := rfl
  have hN2h : N2h Q W Y R = P2 Q Y R * sp W R + P3 W Y R * sm W R := rfl
  have hK1h : K1h Q W R = R5 Q W R * sA R := rfl
  have hC0 : C0 R = ca R ^ 2 - (R * sA R) ^ 2 := rfl
  have hC1 : C1 W R = cb W R ^ 2 - (R * sB W R) ^ 2 := rfl
  -- phases
  have hunit : ∀ c, Cvec (ca R) (R * sB W R) c ^ 2 + Svec (R * sA R) (cb W R) c ^ 2 = 1 := by
    intro c
    fin_cases c <;> simp [Cvec, Svec] <;> linarith
  choose φ hφc hφs using fun c => exists_phase (hunit c)
  have hcosd : ∀ c d, Real.cos (φ c - φ d) =
      Cvec (ca R) (R * sB W R) c * Cvec (ca R) (R * sB W R) d
        + Svec (R * sA R) (cb W R) c * Svec (R * sA R) (cb W R) d := by
    intro c d; rw [Real.cos_sub, hφc, hφc, hφs, hφs]
  -- sizes
  have hqpos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hqq]; linarith
    exact_mod_cast this
  let x : Fin 7 → ℕ := ![q.den, q.den, q.den, q.den, q.den, q.den, q.den + q.num.toNat]
  set δ : ℝ := (q.den : ℝ) with hδ
  have hδpos : 0 < δ := by rw [hδ]; exact_mod_cast q.den_pos
  have hnum : ((q.num.toNat : ℕ) : ℝ) = δ * Q := by
    have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hqpos.le)
    have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
    rw [h2, hδ, ← hqq]
    have := Rat.mul_den_eq_num q
    have h3 : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) this
    linarith
  have hx : ∀ c, (x c : ℝ) = δ * xvec (1 + Q) c := by
    intro c
    fin_cases c <;> simp [x, xvec, hδ]
    rw [hnum, hδ]; ring
  have hxsum : ∑ d, (x d : ℝ) = δ * (7 + Q) := by
    simp only [hx, ← mul_sum]
    simp [Fin.sum_univ_seven, xvec]; left; ring
  -- bounds on densities
  have b1 : 0 ≤ P1 R ∧ P1 R ≤ 1 := ⟨hG.P1_pos.le, by rw [hP1]; linarith⟩
  have b2 : 0 ≤ P2 Q Y R ∧ P2 Q Y R ≤ 1 := ⟨hG.P2_pos.le, hG.P2_lt.le⟩
  have b3 : 0 ≤ P3 W Y R ∧ P3 W Y R ≤ 1 := by
    refine ⟨hG.P3_pos.le, ?_⟩
    rw [hP3, hP1]
    have := mul_pos hrR hG.P3_lt
    have e : R * (10 + xh W Y R) = 10 * R + R * xh W Y R := by ring
    linarith
  have b4 : 0 ≤ Q ∧ Q ≤ 1 := ⟨by linarith, hq1.le⟩
  have hXpos : 0 < 1 + Q := by linarith
  have b5 : 0 ≤ P5 Q W R ∧ P5 Q W R ≤ 1 := by
    refine ⟨div_nonneg hG.R5_pos.le hXpos.le, ?_⟩
    rw [P5, div_le_one hXpos]
    refine le_of_mul_le_mul_right ?_ hG.ca_pos
    have := mul_pos hrR hG.R5_lt
    rw [hR5, hP1]
    have e : (1 + Q) * ca R - (2 * R * sA R * ca R + (1 - 10 * R) * cm W R + Q * cp W R)
        = R * (R * (W * sB W R * ca R - sB W R * sA R) + Q * R * (W * sB W R * ca R + sB W R * sA R)
          + 10 * cm W R - 2 * sA R * ca R) := by
      rw [hcp, hcm']
      linear_combination (1 + Q) * ca R * t3
    linarith
  have b6 : 0 ≤ P6 Q W Y R ∧ P6 Q W Y R ≤ 1 := by
    refine ⟨div_nonneg hG.R6_pos.le hXpos.le, ?_⟩
    rw [P6, div_le_one hXpos]
    refine le_of_mul_le_mul_right ?_ hG.ca_pos
    have := mul_pos hrR hG.R6_lt
    rw [hR6, hP3, hP2, hP1]
    have e : (1 + Q) * ca R - (-2 * R * sA R * ca R + (Q + R * Y) * cp W R
          + (1 - 10 * R - R * xh W Y R) * cm W R)
        = R * (R * (W * sB W R * ca R - sB W R * sA R) + Q * R * (W * sB W R * ca R + sB W R * sA R)
          + 2 * sA R * ca R - Y * cp W R + 10 * cm W R + xh W Y R * cm W R) := by
      rw [hcp, hcm']
      linear_combination (1 + Q) * ca R * t3
    linarith
  have hPmem : ∀ c d, 0 ≤ P c d ∧ P c d ≤ 1 := by
    intro c d
    have := Pmat_mem b1 b2 b3 b4 b5 b6 c d
    rw [← hPR] at this
    exact_mod_cast this
  -- apply the realization theorem
  refine realize x P φ (1 / 9) μ ?_ (fun c d => (hPmem c d).1) (fun c d => (hPmem c d).2) ?_ ?_ ?_
    (by norm_num) ?_ ?_ ?_ ?_ M
  · intro c d
    have : (P c d : ℝ) = P d c := by rw [hPR, hPR, Pmat_symm]
    exact_mod_cast this
  · intro c
    have : (P c c : ℝ) = 1 := by rw [hPR, Pmat_diag]
    exact_mod_cast this
  · -- equilibrium
    intro c
    have key := template_equilibrium (ca := ca R) (sa := R * sA R) (cb := cb W R) (sb := R * sB W R)
      (X := 1 + Q) (P1 := P1 R) (P2 := P2 Q Y R) (P3 := P3 W Y R) (P4 := Q) (P5 := P5 Q W R)
      (P6 := P6 Q W Y R)
      (by rw [hP5, hR5, hcp, hcm']; ring) (by rw [hP6, hR6, hcp, hcm']; ring)
      (by
        rw [hP2]
        have e : P3 W Y R * cm W R = P1 R * cm W R - R * (2 * sB W R * cb W R - Y * cp W R) := by
          rw [← hxh, hP3]; ring
        rw [hcp, hcm'] at e
        linear_combination -e) c
    calc _ = δ * ∑ d, xvec (1 + Q) d * Pmat (P1 R) (P2 Q Y R) (P3 W Y R) Q (P5 Q W R) (P6 Q W Y R) c d *
          (Svec (R * sA R) (cb W R) d * Cvec (ca R) (R * sB W R) c
            - Cvec (ca R) (R * sB W R) d * Svec (R * sA R) (cb W R) c) := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [hx, hPR, Real.sin_sub, hφc, hφc, hφs, hφs]; ring
      _ = 0 := by rw [key, mul_zero]
  · -- stability
    intro y' hy'
    have hR2 : 0 < R ^ 2 := by positivity
    have hR4 : 0 < R ^ 4 := by positivity
    have hm12 : R * M1h Q W R + (P2 Q Y R * (R * sp W R) - P3 W Y R * (R * sm W R))
        = R ^ 2 * Mh W Y R := by rw [hM1h, hMh, hP3, hP2]; ring
    have hk12 : R * K1h Q W R - (1 + Q) * P6 Q W Y R * (R * sA R) = R ^ 2 * Kh W Y R := by
      refine mul_right_cancel₀ hca ?_
      rw [hP6, hK1h]
      calc (R * (R5 Q W R * sA R) - R6 Q W Y R * (R * sA R)) * ca R
          = R * sA R * (R5 Q W R * ca R - R6 Q W Y R * ca R) := by ring
        _ = R ^ 2 * (Kh W Y R * ca R) := by rw [hR5, hR6, hKh, hP3, hP2]; ring
        _ = _ := by ring
    have key := template_stable (ca := ca R) (sa := R * sA R) (cb := cb W R) (sb := R * sB W R)
      (X := 1 + Q) (P1 := P1 R) (P2 := P2 Q Y R) (P3 := P3 W Y R) (P4 := Q) (P5 := P5 Q W R)
      (P6 := P6 Q W Y R) (c0 := C0 R) (c1 := C1 W R) (sp := R * sp W R) (sm := R * sm W R)
      (m1 := R * M1h Q W R) (m2 := P2 Q Y R * (R * sp W R) - P3 W Y R * (R * sm W R))
      (k1 := R * K1h Q W R) (k2 := (1 + Q) * P6 Q W Y R * (R * sA R))
      (n1 := R * N1h Q W R) (n2 := R * N2h Q W Y R)
      hC0 hC1 (by rw [hsp]; ring) (by rw [hsm]; ring) (by rw [hM1h]; ring) rfl
      (by rw [hP5, hK1h]; ring) rfl (by rw [hN1h]; ring) (by rw [hN2h]; ring)
      (by rw [hm12]; exact mul_pos hR2 hG.M_pos)
      (by rw [hk12]; exact mul_pos hR2 hG.K_pos)
      (by
        rw [hm12, hk12]
        refine lt_of_lt_of_eq (mul_pos hR4 hG.even_det) ?_
        ring)
      hG.odd1
      (by
        rw [hm12]
        refine lt_of_lt_of_eq hG.odd2 ?_
        ring)
      (by
        rw [hm12, hk12]
        refine lt_of_lt_of_eq (mul_pos hR2 hG.odd3) ?_
        ring)
      y' hy'
    calc (0 : ℝ) < δ ^ 2 * _ := mul_pos (by positivity) key
      _ = _ := by
        simp only [mul_sum]
        refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
        rw [hx, hx, hPR, hcosd]; ring
  · -- link cosines
    intro c d hP
    rw [hcosd]
    refine link_cos (a := P1 R) (b := P2 Q Y R) (c := P3 W Y R) (d := Q) (e := P5 Q W R)
      (f := P6 Q W Y R) t1 t2 hG.c0_pos hG.c1_pos ?_ ?_ ?_ ?_ hG.small5 hG.small6 c d ?_
    · have := hG.small1; rw [hsp] at this; linarith
    · have := hG.small2; rw [hsp] at this; linarith
    · have := hG.small3; rw [hsm] at this; linarith
    · have := hG.small4; rw [hsm] at this; linarith
    · rw [← hPR]; exact_mod_cast hP
  · -- size margin
    intro c
    rw [hxsum, hx]
    have : 1 ≤ xvec (1 + Q) c := by
      fin_cases c <;> simp [xvec]
      linarith
    have h1 : δ * 1 ≤ δ * xvec (1 + Q) c := mul_le_mul_of_nonneg_left this hδpos.le
    have h2 : δ * Q < δ * 1 := mul_lt_mul_of_pos_left hq1 hδpos
    linarith
  · -- degrees
    intro c
    rw [hxsum]
    simp only [hx, hPR, mul_assoc, ← mul_sum]
    rw [mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ hδpos
    fin_cases c <;> simp [Fin.sum_univ_seven, xvec, Pmat] <;> linarith
  · -- not all phases equal
    refine ⟨0, 2, ?_⟩
    rw [hcosd]
    have h3 := hG.small3
    rw [hsm] at h3
    simp [Cvec, Svec]
    intro h
    linarith

/-- **Main construction.** For `q*` the root of `qPoly` in `(0,1)` and every
`μ < (4 + 2q*)/(7 + q*)` there are arbitrarily large graphs with connectivity at least `μ` and a
strictly stable fixed point that is not synchronous. -/
theorem exists_nonsync_graph {qs μ : ℝ} (h0 : 0 < qs) (h1 : qs < 1) (hqs : qPoly qs = 0)
    (hμ : μ < (4 + 2 * qs) / (7 + qs)) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (θ : V → ℝ),
      M ≤ Fintype.card V ∧ ConnectivityGE G μ ∧ IsStrictlyStable G θ ∧ ¬ IsSync θ := by
  obtain ⟨q, w, hq0, hq1, hw0, hw1, hO, hE, hμq⟩ := exists_rational_params h0 h1 hqs hμ
  rw [lt_div_iff₀ (by linarith)] at hμq
  have hgood := eventually_good hq0 hq1 hw0 hw1 hO hE
  set y := yOf (q : ℝ) w
  have i1 := c_P1; have i2 := c_P2 (q : ℝ) y; have i3 := c_P3 (w : ℝ) y
  have i4 := c_R5 (q : ℝ) w; have i5 := c_R6 (q : ℝ) w y
  have lo : ∀ f : ℝ → ℝ, ContinuousAt f 0 → ∀ a, a < f 0 → ∀ᶠ r in 𝓝 (0 : ℝ), a < f r :=
    fun f hf a ha => hf.eventually (lt_mem_nhds ha)
  have g1 := lo (fun r => 3 + P1 r + q + R5 (q : ℝ) w r - 1)
    (((((continuousAt_const.add i1).add continuousAt_const).add i4)).sub continuousAt_const)
    (μ * (7 + q)) (by simp only [z_P1, z_R5]; linarith)
  have g2 := lo (fun r => 2 + P2 (q : ℝ) y r + P3 (w : ℝ) y r + R6 (q : ℝ) w y r)
    (((continuousAt_const.add i2).add i3).add i5)
    (μ * (7 + q)) (by simp only [z_P2, z_P3, z_R6]; linarith)
  have g3 := lo (fun r => 2 + P1 r + P2 (q : ℝ) y r + P3 (w : ℝ) y r + q)
    (((((continuousAt_const.add i1).add i2).add i3)).add continuousAt_const)
    (μ * (7 + q)) (by simp only [z_P1, z_P2, z_P3]; linarith)
  have g4 := lo (fun r => 2 * P5 (q : ℝ) w r + 2 * P6 (q : ℝ) w y r + (1 + q))
    (((continuousAt_const.mul (i4.div_const _)).add
      (continuousAt_const.mul (i5.div_const _))).add continuousAt_const)
    (μ * (7 + q)) (by
      have : (1 + (q : ℝ)) ≠ 0 := by linarith
      simp only [P5, P6, z_R5, z_R6]
      rw [add_comm (q : ℝ) 1, div_self this]
      linarith)
  obtain ⟨r, hr, hG, k1, k2, k3, k4⟩ :=
    exists_rat_of_eventually (hgood.and (g1.and (g2.and (g3.and g4))))
  exact exists_graph_of_params hq0 hq1 hr hG k1 k2 k3 k4 M

/-- **Theorem 1** (lower bound on the critical connectivity): if `q*` is the root in `(0,1)` of
`9q⁸ + 72q⁷ + 288q⁶ + 448q⁵ + 470q⁴ + 88q³ - 208q² - 128q - 15`, then
`(4 + 2q*)/(7 + q*) ≤ μ_c`. -/
theorem mu0_le_muC {qs : ℝ} (h0 : 0 < qs) (h1 : qs < 1) (hqs : qPoly qs = 0) :
    (4 + 2 * qs) / (7 + qs) ≤ muC := by
  refine le_csInf ⟨2, ?_⟩ ?_
  · -- `μ = 2` forces sync (vacuously, or on at most one vertex)
    intro V _ G _ hconn θ _ u v
    by_cases hV : Fintype.card V ≤ 1
    · have := Fintype.card_le_one_iff.1 hV u v
      exact ⟨0, by rw [this]; simp⟩
    · exfalso
      push Not at hV
      unfold ConnectivityGE at hconn
      have hlt : G.minDegree < Fintype.card V := by
        have : Nonempty V := ⟨u⟩
        exact G.minDegree_lt_card
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      have h3 : (G.minDegree : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hlt
      linarith
  · intro μ hμ
    by_contra hlt
    push Not at hlt
    obtain ⟨V, _, G, _, θ, _, hconn, hst, hns⟩ := exists_nonsync_graph h0 h1 hqs hlt 0
    exact hns (hμ V G hconn θ (hst.isLocalMin G))

/-- The root `q*`. -/
noncomputable def qStar : ℝ := existsUnique_qStar.choose

/-- `μ₀ = (4 + 2q*)/(7 + q*)`. -/
noncomputable def mu0 : ℝ := (4 + 2 * qStar) / (7 + qStar)

lemma qStar_spec : (0 < qStar ∧ qStar < 1) ∧ qPoly qStar = 0 := existsUnique_qStar.choose_spec.1

theorem main_theorem : mu0 ≤ muC :=
  mu0_le_muC qStar_spec.1.1 qStar_spec.1.2 qStar_spec.2

lemma qStar_bounds : 0.65056916694 < qStar ∧ qStar < 0.65056916695 := by
  obtain ⟨⟨h0, h1⟩, h⟩ := qStar_spec
  constructor
  · exact root_gt_of_neg h0 h (by unfold qPoly; norm_num) (by norm_num)
  · exact lt_root_of_pos h0 h (by unfold qPoly; norm_num) (by norm_num)

theorem mu0_bounds : 0.6929077063 < mu0 ∧ mu0 < 0.6929077064 := by
  obtain ⟨h1, h2⟩ := qStar_bounds
  unfold mu0
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- In particular `μ_c > 0.6929077063 > 11/16`. -/
theorem muC_gt : 0.6929077063 < muC := mu0_bounds.1.trans_le main_theorem

end Kuramoto
