import Kuramoto.Far.CapR1
import Kuramoto.Far.Bd45
import Kuramoto.Far.Bd50
import Kuramoto.Far.Bd60
import Kuramoto.Far.Bd784
import Kuramoto.Far.Bd87
import Kuramoto.Far.Bd93

/-!
# The far region `1/2 ≤ D4 ≤ 24/25`

`far_region`: in a finite simple graph of connectivity at least `0.6929`, no local minimum of the
Kuramoto potential has `D4 = 1 - |ρ_4|²` in `[1/2, 24/25]`.
-/

namespace Kuramoto.Far

variable {V : Type} [Fintype V]

theorem no_Bd45 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 1/2 ≤ D4 θ) (h2 : D4 θ ≤ 11/20) : False := by
  refine excludeParts G hG θ hθ Bd45.hyps Bd45.Ls Bd45.sum_ok Bd45.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd45.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

theorem no_Bd50 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 11/20 ≤ D4 θ) (h2 : D4 θ ≤ 3/5) : False := by
  refine excludeParts G hG θ hθ Bd50.hyps Bd50.Ls Bd50.sum_ok Bd50.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd50.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

theorem no_Bd60 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 3/5 ≤ D4 θ) (h2 : D4 θ ≤ 7/10) : False := by
  refine excludeParts G hG θ hθ Bd60.hyps Bd60.Ls Bd60.sum_ok Bd60.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd60.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

theorem no_Bd784 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 98/125 ≤ D4 θ) (h2 : D4 θ ≤ 87/100) : False := by
  refine excludeParts G hG θ hθ Bd784.hyps Bd784.Ls Bd784.sum_ok Bd784.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd784.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

theorem no_Bd87 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 87/100 ≤ D4 θ) (h2 : D4 θ ≤ 93/100) : False := by
  refine excludeParts G hG θ hθ Bd87.hyps Bd87.Ls Bd87.sum_ok Bd87.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd87.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

theorem no_Bd93 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hR : ‖orderParam θ 1‖ ^ 2 < 1 / 50) (h1 : 93/100 ≤ D4 θ) (h2 : D4 θ ≤ 24/25) : False := by
  refine excludeParts G hG θ hθ Bd93.hyps Bd93.Ls Bd93.sum_ok Bd93.parts_ok fun r hr r0 r1 x hx => ?_
  unfold D4 at h1 h2
  rw [← hr] at hR h1 h2
  simp only [Bd93.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;>
    linarith [r0 1, r0 2, r1 2, r0 3, r1 3, r0 4, r0 5, r1 5, r0 6, r1 6, r0 7, r1 7]

/-- **The far region.**  In a graph of connectivity at least `0.6929` no local minimum of the
Kuramoto potential has `D4` in `[1/2, 24/25]`. -/
theorem far_region (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ConnectivityGE G 0.6929)
    (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) : ¬ (1 / 2 ≤ D4 θ ∧ D4 θ ≤ 24 / 25) := by
  rintro ⟨h1, h2⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [D4, orderParam] at h2
    norm_num at h2
  have hR := R1_lt G hG θ hθ (by norm_num at h1 ⊢; linarith)
  rcases le_total (D4 θ) (11 / 20) with a | a
  · exact no_Bd45 G hG θ hθ hR h1 a
  rcases le_total (D4 θ) (3 / 5) with b | b
  · exact no_Bd50 G hG θ hθ hR a b
  rcases le_total (D4 θ) (7 / 10) with c | c
  · exact no_Bd60 G hG θ hθ hR b c
  rcases le_total (D4 θ) (98 / 125) with d | d
  · exact far_band G hG θ hθ ⟨by norm_num at c ⊢; exact c, by norm_num at d ⊢; exact d⟩
  rcases le_total (D4 θ) (87 / 100) with e | e
  · exact no_Bd784 G hG θ hθ hR d e
  rcases le_total (D4 θ) (93 / 100) with f | f
  · exact no_Bd87 G hG θ hθ hR e f
  · exact no_Bd93 G hG θ hθ hR f h2

end Kuramoto.Far
