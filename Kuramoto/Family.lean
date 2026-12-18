import Kuramoto.Template
import Kuramoto.Algebra

/-!
# The family of templates with splitting parameter `r`

The half-splittings of the outer and middle clusters are `α = 2 arctan r`, `β = 2 arctan (w r)`, so all
sines and cosines are rational in `r`. The densities solve the equilibrium equations exactly and are
rational functions of `(q, w, y, r)`. All conditions of `realize` hold for small `r > 0`.
-/

open Filter Topology

namespace Kuramoto.Fam

section defs
variable {K : Type} [Field K]

/-- `cos α` -/
def ca (r : K) : K := (1 - r ^ 2) / (1 + r ^ 2)
/-- `sin α / r` -/
def sA (r : K) : K := 2 / (1 + r ^ 2)
/-- `cos β` -/
def cb (w r : K) : K := (1 - w ^ 2 * r ^ 2) / (1 + w ^ 2 * r ^ 2)
/-- `sin β / r` -/
def sB (w r : K) : K := 2 * w / (1 + w ^ 2 * r ^ 2)
/-- `cos (β + α)` -/
def cp (w r : K) : K := cb w r * ca r - r ^ 2 * (sB w r * sA r)
/-- `cos (β - α)` -/
def cm (w r : K) : K := cb w r * ca r + r ^ 2 * (sB w r * sA r)
/-- `sin (β + α) / r` -/
def sp (w r : K) : K := sB w r * ca r + cb w r * sA r
/-- `sin (β - α) / r` -/
def sm (w r : K) : K := sB w r * ca r - cb w r * sA r
/-- `(P₁ - P₃) / r` -/
def xh (w y r : K) : K := (2 * sB w r * cb w r - y * cp w r) / cm w r
/-- Density Am-Bm, Bp-Cp. -/
def P1 (r : K) : K := 1 - 10 * r
/-- Density Ap-Bm, Bp-Cm. -/
def P2 (q y r : K) : K := q + r * y
/-- Density Ap-Bp, Bm-Cm. -/
def P3 (w y r : K) : K := P1 r - r * xh w y r
/-- `X P₅` -/
def R5 (q w r : K) : K := (2 * r * sA r * ca r + P1 r * cm w r + q * cp w r) / ca r
/-- `X P₆` -/
def R6 (q w y r : K) : K :=
  (-2 * r * sA r * ca r + P2 q y r * cp w r + P3 w y r * cm w r) / ca r
/-- Density of Am-W, Cp-W. -/
def P5 (q w r : K) : K := R5 q w r / (1 + q)
/-- Density of Ap-W, Cm-W. -/
def P6 (q w y r : K) : K := R6 q w y r / (1 + q)
/-- `(P₁ - P₃) sin(β-α) + (P₂ - P₄) sin(β+α)`, over `r²` -/
def Mh (w y r : K) : K := xh w y r * sm w r + y * sp w r
/-- `X (P₅ - P₆) sin α`, over `r²` -/
def Kh (w y r : K) : K := sA r * (4 * sA r * ca r + xh w y r * cm w r - y * cp w r) / ca r
def M1h (q w r : K) : K := P1 r * sm w r - q * sp w r
def N1h (q w r : K) : K := P1 r * sm w r + q * sp w r
def N2h (q w y r : K) : K := P2 q y r * sp w r + P3 w y r * sm w r
def K1h (q w r : K) : K := R5 q w r * sA r
/-- `cos 2α` -/
def C0 (r : K) : K := ca r ^ 2 - (r * sA r) ^ 2
/-- `cos 2β` -/
def C1 (w r : K) : K := cb w r ^ 2 - (r * sB w r) ^ 2

end defs

/-- All the strict inequalities needed, scaled by powers of `r`. -/
structure Good (q w y r : ℝ) : Prop where
  ca_pos : 0 < ca r
  cm_pos : 0 < cm w r
  P1_pos : 0 < P1 r
  P2_pos : 0 < P2 q y r
  P2_lt : P2 q y r < 1
  P3_pos : 0 < P3 w y r
  P3_lt : 0 < 10 + xh w y r
  R5_pos : 0 < R5 q w r
  R6_pos : 0 < R6 q w y r
  R5_lt : 0 < r * (w * sB w r * ca r - sB w r * sA r) + q * r * (w * sB w r * ca r + sB w r * sA r)
    + 10 * cm w r - 2 * sA r * ca r
  R6_lt : 0 < r * (w * sB w r * ca r - sB w r * sA r) + q * r * (w * sB w r * ca r + sB w r * sA r)
    + 2 * sA r * ca r - y * cp w r + 10 * cm w r + xh w y r * cm w r
  -- smallness of the link cosines
  small1 : r * sp w r < 1 / 9
  small2 : -(1 / 9) < r * sp w r
  small3 : r * sm w r < 1 / 9
  small4 : -(1 / 9) < r * sm w r
  small5 : r * sA r < 1 / 9
  small6 : -(1 / 9) < r * sA r
  c0_pos : 0 < C0 r
  c1_pos : 0 < C1 w r
  -- even sector
  M_pos : 0 < Mh w y r
  K_pos : 0 < Kh w y r
  even_det : 0 <
    Mh w y r * Kh w y r
      * (C0 r + r * M1h q w r + r * K1h q w r)
    - Mh w y r * K1h q w r ^ 2
    - Kh w y r
      * M1h q w r ^ 2
  -- odd sector
  odd1 : 0 < C0 r + r * M1h q w r + r * K1h q w r
  odd2 : 0 < (C0 r + r * M1h q w r + r * K1h q w r)
      * (2 * C1 w r + r ^ 2 * Mh w y r)
    - r ^ 2 * N1h q w r ^ 2
  odd3 : 0 < (C0 r + r * M1h q w r + r * K1h q w r)
      * (2 * C1 w r + r ^ 2 * Mh w y r)
      * (Mh w y r
        + Kh w y r)
    + 2 * r * N1h q w r * (M1h q w r + K1h q w r)
      * (N1h q w r + N2h q w y r)
    - (C0 r + r * M1h q w r + r * K1h q w r)
      * (N1h q w r + N2h q w y r) ^ 2
    - (2 * C1 w r + r ^ 2 * Mh w y r)
      * (M1h q w r + K1h q w r) ^ 2
    - r ^ 2 * (Mh w y r
        + Kh w y r)
      * N1h q w r ^ 2

section continuity
variable (q w y : ℝ)

lemma c_ca : ContinuousAt (fun r : ℝ => ca r) 0 := by unfold ca; fun_prop (disch := simp)
lemma c_sA : ContinuousAt (fun r : ℝ => sA r) 0 := by unfold sA; fun_prop (disch := simp)
lemma c_cb : ContinuousAt (fun r : ℝ => cb w r) 0 := by unfold cb; fun_prop (disch := simp)
lemma c_sB : ContinuousAt (fun r : ℝ => sB w r) 0 := by unfold sB; fun_prop (disch := simp)
lemma z_ca : ca (0 : ℝ) = 1 := by simp [ca]
lemma z_sA : sA (0 : ℝ) = 2 := by simp [sA]
lemma z_cb : cb w (0 : ℝ) = 1 := by simp [cb]
lemma z_sB : sB w (0 : ℝ) = 2 * w := by simp [sB]
lemma z_cm : cm w (0 : ℝ) = 1 := by simp [cm, z_ca, z_cb]
lemma z_cp : cp w (0 : ℝ) = 1 := by simp [cp, z_ca, z_cb]
lemma z_sm : sm w (0 : ℝ) = 2 * w - 2 := by simp [sm, z_ca, z_cb, z_sA, z_sB]
lemma z_sp : sp w (0 : ℝ) = 2 * w + 2 := by simp [sp, z_ca, z_cb, z_sA, z_sB]
lemma z_xh : xh w y (0 : ℝ) = 4 * w - y := by simp [xh, z_cb, z_sB, z_cp, z_cm]; ring
lemma z_P1 : P1 (0 : ℝ) = 1 := by simp [P1]
lemma z_P2 : P2 q y (0 : ℝ) = q := by simp [P2]
lemma z_P3 : P3 w y (0 : ℝ) = 1 := by simp [P3, P1]
lemma z_R5 : R5 q w (0 : ℝ) = 1 + q := by simp [R5, z_P1, z_cm, z_cp, z_ca]
lemma z_R6 : R6 q w y (0 : ℝ) = q + 1 := by simp [R6, z_P2, z_P3, z_cm, z_cp, z_ca]
lemma c_cp : ContinuousAt (fun r : ℝ => cp w r) 0 := by
  have := c_ca; have := c_sA; have := c_cb w; have := c_sB w; unfold cp; fun_prop
lemma c_cm : ContinuousAt (fun r : ℝ => cm w r) 0 := by
  have := c_ca; have := c_sA; have := c_cb w; have := c_sB w; unfold cm; fun_prop
lemma c_sp : ContinuousAt (fun r : ℝ => sp w r) 0 := by
  have := c_ca; have := c_sA; have := c_cb w; have := c_sB w; unfold sp; fun_prop
lemma c_sm : ContinuousAt (fun r : ℝ => sm w r) 0 := by
  have := c_ca; have := c_sA; have := c_cb w; have := c_sB w; unfold sm; fun_prop
lemma c_xh : ContinuousAt (fun r : ℝ => xh w y r) 0 := by
  have := c_cb w; have := c_sB w; have := c_cp w; have := c_cm w
  unfold xh
  fun_prop (disch := simp [z_cm])
lemma c_P1 : ContinuousAt (fun r : ℝ => P1 r) 0 := by unfold P1; fun_prop
lemma c_P2 : ContinuousAt (fun r : ℝ => P2 q y r) 0 := by unfold P2; fun_prop
lemma c_P3 : ContinuousAt (fun r : ℝ => P3 w y r) 0 := by
  have := c_P1; have := c_xh w y; unfold P3; fun_prop
lemma c_R5 : ContinuousAt (fun r : ℝ => R5 q w r) 0 := by
  have := c_ca; have := c_sA; have := c_cp w; have := c_cm w; have := c_P1
  unfold R5
  fun_prop (disch := simp [z_ca])
lemma c_R6 : ContinuousAt (fun r : ℝ => R6 q w y r) 0 := by
  have := c_ca; have := c_sA; have := c_cp w; have := c_cm w; have := c_P2 q y; have := c_P3 w y
  unfold R6
  fun_prop (disch := simp [z_ca])
lemma c_Mh : ContinuousAt (fun r : ℝ => Mh w y r) 0 := by
  have := c_xh w y; have := c_sm w; have := c_sp w; unfold Mh; fun_prop
lemma c_Kh : ContinuousAt (fun r : ℝ => Kh w y r) 0 := by
  have := c_ca; have := c_sA; have := c_xh w y; have := c_cm w; have := c_cp w
  unfold Kh
  fun_prop (disch := simp [z_ca])
lemma c_M1h : ContinuousAt (fun r : ℝ => M1h q w r) 0 := by
  have := c_P1; have := c_sm w; have := c_sp w; unfold M1h; fun_prop
lemma c_N1h : ContinuousAt (fun r : ℝ => N1h q w r) 0 := by
  have := c_P1; have := c_sm w; have := c_sp w; unfold N1h; fun_prop
lemma c_N2h : ContinuousAt (fun r : ℝ => N2h q w y r) 0 := by
  have := c_P2 q y; have := c_P3 w y; have := c_sm w; have := c_sp w; unfold N2h; fun_prop
lemma c_K1h : ContinuousAt (fun r : ℝ => K1h q w r) 0 := by
  have := c_R5 q w; have := c_sA; unfold K1h; fun_prop
lemma c_C0 : ContinuousAt (fun r : ℝ => C0 r) 0 := by
  have := c_ca; have := c_sA; unfold C0; fun_prop
lemma c_C1 : ContinuousAt (fun r : ℝ => C1 w r) 0 := by
  have := c_cb w; have := c_sB w; unfold C1; fun_prop
lemma z_Mh : Mh w y (0 : ℝ) = (4 * w - y) * (2 * w - 2) + y * (2 * w + 2) := by
  simp only [Mh, z_xh, z_sm, z_sp]
lemma z_Kh : Kh w y (0 : ℝ) = 2 * (8 + 4 * w - 2 * y) := by
  simp only [Kh, z_xh, z_sA, z_ca, z_cm, z_cp]; ring
lemma z_M1h : M1h q w (0 : ℝ) = (2 * w - 2) - q * (2 * w + 2) := by
  simp only [M1h, z_P1, z_sm, z_sp]; ring
lemma z_N1h : N1h q w (0 : ℝ) = (2 * w - 2) + q * (2 * w + 2) := by
  simp only [N1h, z_P1, z_sm, z_sp]; ring
lemma z_N2h : N2h q w y (0 : ℝ) = q * (2 * w + 2) + (2 * w - 2) := by
  simp only [N2h, z_P2, z_P3, z_sm, z_sp]; ring
lemma z_K1h : K1h q w (0 : ℝ) = 2 * (1 + q) := by simp only [K1h, z_R5, z_sA]; ring
lemma z_C0 : C0 (0 : ℝ) = 1 := by simp [C0, z_ca]
lemma z_C1 : C1 w (0 : ℝ) = 1 := by simp [C1, z_cb]

end continuity

attribute [local irreducible] ca sA cb sB cp cm sp sm xh P1 P2 P3 R5 R6 Mh Kh M1h N1h N2h K1h C0 C1

section aux
variable {C D M K M1 N1 N2 K1 : ℝ → ℝ} (hC : ContinuousAt C 0) (hD : ContinuousAt D 0)
  (hM : ContinuousAt M 0) (hK : ContinuousAt K 0) (hM1 : ContinuousAt M1 0)
  (hN1 : ContinuousAt N1 0) (hN2 : ContinuousAt N2 0) (hK1 : ContinuousAt K1 0)
include hC hM1 hK1
lemma aux1 : ContinuousAt (fun r => C r + r * M1 r + r * K1 r) 0 := by fun_prop
include hM hK
lemma aux2 : ContinuousAt (fun r => M r * K r * (C r + r * M1 r + r * K1 r)
    - M r * K1 r ^ 2 - K r * M1 r ^ 2) 0 := by
  have := aux1 hC hM1 hK1
  fun_prop
include hD hN1
omit hK in
lemma aux3 : ContinuousAt (fun r => (C r + r * M1 r + r * K1 r) * (2 * D r + r ^ 2 * M r)
    - r ^ 2 * N1 r ^ 2) 0 := by fun_prop
include hN2
lemma aux4 : ContinuousAt (fun r => (C r + r * M1 r + r * K1 r)
      * (2 * D r + r ^ 2 * M r) * (M r + K r)
    + 2 * r * N1 r * (M1 r + K1 r) * (N1 r + N2 r)
    - (C r + r * M1 r + r * K1 r) * (N1 r + N2 r) ^ 2
    - (2 * D r + r ^ 2 * M r) * (M1 r + K1 r) ^ 2
    - r ^ 2 * (M r + K r) * N1 r ^ 2) 0 := by fun_prop
end aux

/-- The choice of `y`. -/
def yOf {K : Type} [Field K] (q w : K) : K :=
  (4 + 2 * w ^ 2) * (q * (1 + w) - (w - 1)) / (2 + 2 * q - (1 - q) * w) - 2 * w * (w - 1)

set_option maxHeartbeats 1000000 in
theorem eventually_good {q w : ℝ} (hq0 : 1 / 2 < q) (hq1 : q < 1) (hw0 : 1 < w) (hw1 : w < 3 / 2)
    (hO : 0 < condO q w) (hE : 0 < condE q w) : ∀ᶠ r in 𝓝 (0 : ℝ), Good q w (yOf q w) r := by
  set y := yOf q w with hy
  set A : ℝ := q * (1 + w) - (w - 1) with hA
  set H : ℝ := 4 + 2 * w ^ 2 with hH
  have hAr : 2 + 2 * q - (1 - q) * w = A + (1 + q) := by rw [hA]; ring
  have hApos : 0 < A := by rw [hA]; nlinarith
  have hHpos : 0 < H := by positivity
  have hsum : 0 < A + (1 + q) := by linarith
  -- `u` and `H - u`
  set u : ℝ := H * A / (A + (1 + q)) with hu
  have hyu : y = u - 2 * w * (w - 1) := by rw [hy, yOf, hAr]
  have hu0 : 0 < u := by positivity
  have huH : H - u = H * (1 + q) / (A + (1 + q)) := by rw [hu]; field_simp; ring
  have hu1 : 0 < H - u := by rw [huH]; positivity
  have hEven : u * (1 + q) ^ 2 + (H - u) * A ^ 2 < u * (H - u) := by
    have hE' : (A + (1 + q)) ^ 2 < H := by
      unfold condE at hE; rw [hAr] at hE; rw [hH]; linarith
    have e1 : u * (1 + q) ^ 2 + (H - u) * A ^ 2 = H * A * (1 + q) := by
      rw [huH, hu]; field_simp; ring
    have e2 : u * (H - u) = H * A * (1 + q) * (H / (A + (1 + q)) ^ 2) := by
      rw [huH, hu]; field_simp
    rw [e1, e2]
    have : 1 < H / (A + (1 + q)) ^ 2 := by rw [one_lt_div (by positivity)]; exact hE'
    have hp : 0 < H * A * (1 + q) := by positivity
    nlinarith
  have hyH : y < 4 + 2 * w := by rw [hyu]; nlinarith
  clear_value y A
  have i1 := c_ca; have i2 := c_sA; have i3 := c_cb w; have i4 := c_sB w
  have i5 := c_cp w; have i6 := c_cm w; have i7 := c_sp w; have i8 := c_sm w
  have i9 := c_xh w y; have i10 := c_P1; have i11 := c_P2 q y; have i12 := c_P3 w y
  have j1 := c_Mh w y; have j2 := c_Kh w y; have j3 := c_M1h q w; have j4 := c_N1h q w
  have j5 := c_N2h q w y; have j6 := c_K1h q w; have j7 := c_C0; have j8 := c_C1 w
  have i13 := c_R5 q w; have i14 := c_R6 q w y
  have lo : ∀ f : ℝ → ℝ, ContinuousAt f 0 → ∀ a, a < f 0 → ∀ᶠ r in 𝓝 (0 : ℝ), a < f r :=
    fun f hf a ha => hf.eventually (lt_mem_nhds ha)
  have hi : ∀ f : ℝ → ℝ, ContinuousAt f 0 → ∀ a, f 0 < a → ∀ᶠ r in 𝓝 (0 : ℝ), f r < a :=
    fun f hf a ha => hf.eventually (gt_mem_nhds ha)
  have hz : (fun r : ℝ => ca r) 0 ≠ 0 := by simp [z_ca]
  have e1 := lo _ i1 0 (by simp [z_ca])
  have e2 := lo _ i6 0 (by simp [z_cm])
  have e3 := lo _ i10 0 (by simp [z_P1])
  have e4 := lo _ i11 0 (by simp only [z_P2]; linarith)
  have e5 := hi _ i11 1 (by simp only [z_P2]; linarith)
  have e6 := lo _ i12 0 (by simp [z_P3])
  have e7 := lo (fun r => 10 + xh w y r) (by fun_prop) 0 (by simp only [z_xh]; linarith)
  have e8 := lo _ i13 0 (by simp only [z_R5]; linarith)
  have e9 := lo _ i14 0 (by simp only [z_R6]; linarith)
  have e10 := lo (fun r => r * (w * sB w r * ca r - sB w r * sA r)
    + q * r * (w * sB w r * ca r + sB w r * sA r) + 10 * cm w r - 2 * sA r * ca r)
    (by fun_prop) 0 (by simp [z_cm, z_sA, z_ca]; norm_num)
  have e11 := lo (fun r => r * (w * sB w r * ca r - sB w r * sA r)
    + q * r * (w * sB w r * ca r + sB w r * sA r)
    + 2 * sA r * ca r - y * cp w r + 10 * cm w r + xh w y r * cm w r)
    (by fun_prop) 0 (by simp [z_cm, z_cp, z_sA, z_ca, z_xh]; linarith)
  have s1 := hi (fun r => r * sp w r) (by fun_prop) (1 / 9) (by simp)
  have s2 := lo (fun r => r * sp w r) (by fun_prop) (-(1 / 9)) (by simp)
  have s3 := hi (fun r => r * sm w r) (by fun_prop) (1 / 9) (by simp)
  have s4 := lo (fun r => r * sm w r) (by fun_prop) (-(1 / 9)) (by simp)
  have s5 := hi (fun r => r * sA r) (by fun_prop) (1 / 9) (by simp)
  have s6 := lo (fun r => r * sA r) (by fun_prop) (-(1 / 9)) (by simp)
  have s7 := lo _ j7 0 (by simp [z_C0])
  have s8 := lo _ j8 0 (by simp [z_C1])
  have v1 : Mh w y 0 = 4 * u := by rw [z_Mh, hyu]; ring
  have v2 : Kh w y 0 = 4 * (H - u) := by rw [z_Kh, hyu, hH]; ring
  have v3 : M1h q w 0 = -2 * A := by rw [z_M1h, hA]; ring
  have v4 := z_N1h q w
  have v5 := z_N2h q w y
  have v6 := z_K1h q w
  have v7 := z_C0
  have v8 := z_C1 w
  have t1 := lo _ j1 0 (by simp only [v1]; linarith)
  have t2 := lo _ j2 0 (by simp only [v2]; linarith)
  have t3 := lo (fun r => Mh w y r * Kh w y r * (C0 r + r * M1h q w r + r * K1h q w r)
    - Mh w y r * K1h q w r ^ 2 - Kh w y r * M1h q w r ^ 2) (aux2 j7 j1 j2 j3 j6) 0 (by
    simp only [v1, v2, v3, v6, v7]; nlinarith)
  have t4 := lo (fun r => C0 r + r * M1h q w r + r * K1h q w r) (aux1 j7 j3 j6) 0 (by simp [v7])
  have t5 := lo (fun r => (C0 r + r * M1h q w r + r * K1h q w r)
      * (2 * C1 w r + r ^ 2 * Mh w y r) - r ^ 2 * N1h q w r ^ 2) (aux3 j7 j8 j1 j3 j4 j6) 0 (by
    simp [v7, v8])
  have t6 := lo (fun r => (C0 r + r * M1h q w r + r * K1h q w r)
      * (2 * C1 w r + r ^ 2 * Mh w y r) * (Mh w y r + Kh w y r)
    + 2 * r * N1h q w r * (M1h q w r + K1h q w r) * (N1h q w r + N2h q w y r)
    - (C0 r + r * M1h q w r + r * K1h q w r) * (N1h q w r + N2h q w y r) ^ 2
    - (2 * C1 w r + r ^ 2 * Mh w y r) * (M1h q w r + K1h q w r) ^ 2
    - r ^ 2 * (Mh w y r + Kh w y r) * N1h q w r ^ 2) (aux4 j7 j8 j1 j2 j3 j4 j5 j6) 0 (by
    simp only [v1, v2, v3, v4, v5, v6, v7, v8]
    refine lt_of_lt_of_eq (mul_pos (by norm_num : (0 : ℝ) < 8) hO) ?_
    rw [hA, hH, condO]
    ring)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, s1, s2, s3, s4, s5, s6, s7, s8,
    t1, t2, t3, t4, t5, t6] with r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8
    d1 d2 d3 d4 d5 d6
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8,
    d1, d2, d3, d4, d5, d6⟩

end Kuramoto.Fam
