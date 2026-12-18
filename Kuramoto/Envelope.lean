import Kuramoto.Mu0.Kernel
import Kuramoto.Near.M1Bilinear

/-! PROVED. Shared reduction from arithmetic on polynomial columns to the two
pointwise bounds. The scale need only be positive at the requested pair. -/
namespace Kuramoto.Envelope
open Kuramoto.Near Near.Central.Certificate RPoly Finset

variable {R K J d f g P₀ : ℝ}

/-- The first product is the denominator-cleared independent majorant. -/
theorem free (hd : 0 < d) (hf : f = d * R) (hs : 0 ≤ f) : 0 ≤ R :=
  nonneg_of_mul_nonneg_right (hf ▸ hs : 0 ≤ d * R) hd

/-- The second product includes both the signed kernel and the linked charge. -/
theorem linked (hd : 0 < d) (hg : g = d * (R - K - J)) (hs : 0 ≤ g) :
    K + J ≤ R := by
  have h := free hd hg hs
  linarith only [h]

theorem weighted (hp : 0 ≤ P₀) (hu : P₀ ≤ 1)
    (hd : 0 < d) (hf : f = d * R) (hg : g = d * (R - K - J))
    (hs : 0 ≤ f) (ht : 0 ≤ g) : P₀ * (K + J) ≤ R :=
  Mu0.link_majorant hp hu (free hd hf hs) (linked hd hg ht)

/-- Dot product of the first n univariate columns, in packet order. -/
noncomputable def product (n : ℕ) (l r : List P) (x y : ℝ) :=
  ∑ i ∈ range n, ev (l.getD i []) x * ev (r.getD i []) y

/-- One positive denominator per endpoint. Degree, all coefficients and the
denominator sign are checked by the same predicate as for M1. -/
structure Matched (N : ℕ) (polys : List P) where
  D : ℤ
  cols : Bilinear.Factors
  ok : ∀ i : Fin N, Bilinear.coeffCheck (polys.getD i.val []) (cols i.val) D = true

namespace Matched
variable {N n : ℕ} {l r : List P} (a : Matched N l) (b : Matched N r)

lemma positive (h : 0 < N) : (0:ℝ) < a.D := by
  exact_mod_cast (of_decide_eq_true (a.ok ⟨0,h⟩)).1

lemma scaled (hn : n ≤ N) (x y : ℝ) :
    Bilinear.value n a.cols b.cols x y = (a.D:ℝ)*b.D*product n l r x y := by
  unfold Bilinear.value product
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  let k : Fin N := ⟨i,lt_of_lt_of_le (mem_range.mp hi) hn⟩
  rw [← Bilinear.coeff_sound (a.ok k),← Bilinear.coeff_sound (b.ok k)]
  dsimp only [k]
  ring

lemma sign (hN : 0 < N) (hn : n ≤ N) {x y : ℝ}
    (h : 0 ≤ Bilinear.value n a.cols b.cols x y) : 0 ≤ product n l r x y :=
  free (mul_pos (a.positive hN) (b.positive hN)) (a.scaled b hn x y) h

end Matched
end Kuramoto.Envelope
