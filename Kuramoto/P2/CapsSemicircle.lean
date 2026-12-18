import Kuramoto.P2.CapsAnalytic

open Finset
namespace Kuramoto.P2.Caps.Model
variable {V : Type} [Fintype V] (m : Model V)

lemma missing_coordinate_sq (u : V) :
    (avg (m.missing u) m.c) ^ 2 + (avg (m.missing u) m.s) ^ 2 ≤ m.q u ^ 2 := by
  have hc := weighted_cs (m.missing_nonneg u) m.c
  have hs := weighted_cs (m.missing_nonneg u) m.s
  have he : avg (m.missing u) (fun v => m.c v ^ 2) +
      avg (m.missing u) (fun v => m.s v ^ 2) = m.q u := by
    rw [← avg_add]; simp_rw [m.unit]; simp [avg_const, q]
  change _ ≤ m.q u * _ at hc
  change _ ≤ m.q u * _ at hs
  nlinarith only [hc, hs, congrArg (fun z => m.q u * z) he]

lemma missing_coordinates (u : V) :
    ∃ d : ℝ, 0 ≤ d ∧ avg (m.missing u) m.c = m.r - d * m.c u ∧
      avg (m.missing u) m.s = -d * m.s u := by
  let C := avg m.x (fun v => m.P u v * m.c v)
  let S := avg m.x (fun v => m.P u v * m.s v)
  have ht : m.c u * S - m.s u * C = 0 := by
    dsimp [C, S]; rw [← avg_mul, ← avg_mul, ← avg_sub]
    convert m.torque u using 1
    unfold avg; apply sum_congr rfl; intros; ring
  have hd : 0 ≤ m.c u * C + m.s u * S := by
    dsimp [C, S]; rw [← avg_mul, ← avg_mul, ← avg_add]
    convert m.diag u using 1
    unfold avg; apply sum_congr rfl; intros; ring
  have hC : (m.c u * C + m.s u * S) * m.c u = C := by
    linear_combination C * m.unit u + m.s u * ht
  have hS : (m.c u * C + m.s u * S) * m.s u = S := by
    linear_combination S * m.unit u - m.c u * ht
  refine ⟨m.c u * C + m.s u * S, hd, ?_, ?_⟩
  · rw [hC, ← m.mean_c, ← avg_sub]
    unfold avg missing; apply sum_congr rfl; intros; ring
  · rw [neg_mul, hS]
    have he : avg (m.missing u) m.s = avg m.x m.s - S := by
      dsimp [S]; rw [← avg_sub]
      unfold avg missing; apply sum_congr rfl; intros; ring
    rw [he, m.mean_s]; ring

/-- A first moment beyond the missing-degree radius puts all phases in an open semicircle. -/
lemma cos_pos {a : ℝ} (ha : 0 ≤ a) (hdeg : ∀ u, m.q u ≤ a) (hr : a < m.r) :
    ∀ u, 0 < m.c u := by
  intro u
  obtain ⟨d, hd, hc, hs⟩ := m.missing_coordinates u
  have hh := m.missing_coordinate_sq u
  rw [hc, hs] at hh
  have hq0 : 0 ≤ m.q u := sum_nonneg fun v _ => m.missing_nonneg u v
  have hqa : m.q u ^ 2 ≤ a ^ 2 := by nlinarith only [hq0, hdeg u, ha]
  by_contra hn
  have hcu : m.c u ≤ 0 := le_of_not_gt hn
  have hprod : 0 ≤ - (m.r * d * m.c u) := by
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg m.rnonneg hd) hcu
    linarith
  have hu := m.unit u
  have hid : (m.r - d * m.c u) ^ 2 + (-d * m.s u) ^ 2 =
      m.r ^ 2 - 2 * (m.r * d * m.c u) + d ^ 2 := by
    linear_combination d ^ 2 * hu
  rw [hid] at hh
  nlinarith only [hh, hqa, hprod, sq_nonneg d, hr, ha]

lemma degree_complement (u : V) : m.q u = 1 - avg m.x (m.P u) := by
  dsimp [q, missing, avg]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, m.mass]

/-- Weighted degree above one half supplies a common positive link, loops allowed. -/
lemma common_neighbor {a : ℝ} (ha : a < 1 / 2) (hdeg : ∀ u, m.q u ≤ a) (u v : V) :
    ∃ w, 0 < m.P u w ∧ 0 < m.P v w := by
  by_contra hn
  push Not at hn
  have hp (w : V) : m.P u w + m.P v w ≤ 1 := by
    by_cases h : 0 < m.P u w
    · have := hn w h
      linarith [m.Ple u w]
    · linarith [m.Ple v w]
  have hh := avg_mono m.xnonneg hp
  rw [avg_add, avg_const, m.mass, mul_one] at hh
  have hu := hdeg u
  have hv := hdeg v
  rw [m.degree_complement] at hu hv
  linarith

lemma maximal_slope_links (hc : ∀ u, 0 < m.c u) (u : V)
    (hmax : ∀ v, m.s v / m.c v ≤ m.s u / m.c u) (v : V) (hp : 0 < m.P u v) :
    m.s v / m.c v = m.s u / m.c u := by
  have hcross (w : V) : m.cross u w ≤ 0 := by
    have hh := (div_le_div_iff₀ (hc w) (hc u)).mp (hmax w)
    dsimp [cross]; nlinarith only [hh]
  have ht := m.torque u
  change ∑ w, m.x w * (m.P u w * m.cross u w) = 0 at ht
  have he := (sum_eq_zero_iff_of_nonpos (fun w (_ : w ∈ (univ : Finset V)) =>
    mul_nonpos_of_nonneg_of_nonpos (m.xnonneg w)
      (mul_nonpos_of_nonneg_of_nonpos (m.Pnonneg u w) (hcross w)))).mp ht v (mem_univ v)
  have hz : m.cross u v = 0 := by
    rcases mul_eq_zero.mp he with hx | hx
    · exact False.elim ((ne_of_gt (m.xpos v)) hx)
    · exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hp)
  apply (div_eq_div_iff (ne_of_gt (hc v)) (ne_of_gt (hc u))).mpr
  dsimp [cross] at hz
  nlinarith only [hz]

/-- Unit-circle points in the right half-plane with equal slope are equal. -/
lemma eq_of_slope (hc : ∀ u, 0 < m.c u) {u v : V}
    (h : m.s u / m.c u = m.s v / m.c v) : m.c u = m.c v ∧ m.s u = m.s v := by
  have he := (div_eq_div_iff (ne_of_gt (hc u)) (ne_of_gt (hc v))).mp h
  have hsq : m.c u ^ 2 = m.c v ^ 2 := by
    have h1 := congrArg (fun z => z * m.c v ^ 2) (m.unit u)
    have h2 := congrArg (fun z => z * m.c u ^ 2) (m.unit v)
    nlinarith only [h1, h2, congrArg (fun z => z ^ 2) he]
  have hec : m.c u = m.c v := by nlinarith only [hsq, hc u, hc v]
  refine ⟨hec, ?_⟩
  rw [hec] at he
  exact (mul_right_cancel₀ (ne_of_gt (hc v))) he

/-- Semicircle rigidity, with no phase representatives or inverse trigonometric functions. -/
theorem semicircle {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 1 / 2)
    (hdeg : ∀ u, m.q u ≤ a) (hr : a < m.r) :
    ∀ u v, m.c u = m.c v ∧ m.s u = m.s v := by
  intro u v
  have hc := m.cos_pos ha hdeg hr
  obtain ⟨w, _, hw⟩ := univ.exists_max_image (fun z => m.s z / m.c z) ⟨u, mem_univ u⟩
  have hmax : ∀ z, m.s z / m.c z ≤ m.s w / m.c w := fun z => hw z (mem_univ z)
  have allmax (z : V) : m.s z / m.c z = m.s w / m.c w := by
    obtain ⟨t, hwt, hzt⟩ := m.common_neighbor ha2 hdeg w z
    have ht := m.maximal_slope_links hc w hmax t hwt
    have htmax : ∀ b, m.s b / m.c b ≤ m.s t / m.c t := by intro b; rw [ht]; exact hmax b
    have htz : 0 < m.P t z := by rw [m.Psymm]; exact hzt
    exact (m.maximal_slope_links hc t htmax z htz).trans ht

  exact m.eq_of_slope hc ((allmax u).trans (allmax v).symm)

end Kuramoto.P2.Caps.Model
