import Kuramoto.Near.Ultra
namespace Kuramoto.Near.Ultra
open Mu0
noncomputable section
def Span (l u x : ℝ) := l ≤ x ∧ x ≤ u

namespace Span
variable {l u a b x y L H : ℝ}
lemma pure (x : ℝ) : Span x x x := ⟨le_rfl,le_rfl⟩
lemma add (s : Span l u x) (t : Span a b y) (h : L ≤ l+a ∧ u+b ≤ H) :
    Span L H (x+y) :=
  ⟨h.1.trans (add_le_add s.1 t.1), (add_le_add s.2 t.2).trans h.2⟩
lemma sub (s : Span l u x) (t : Span a b y) (h : L ≤ l-b ∧ u-a ≤ H) :
    Span L H (x-y) :=
  ⟨h.1.trans (sub_le_sub s.1 t.2), (sub_le_sub s.2 t.1).trans h.2⟩
lemma lin (s : Span l u x) (h : L ≤ l*y ∧ L ≤ u*y) : L ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · exact h.1.trans (mul_le_mul_of_nonneg_right s.1 hy)
  · exact h.2.trans (mul_le_mul_of_nonpos_right s.2 hy)
lemma top (s : Span l u x) (h : l*y ≤ H ∧ u*y ≤ H) : x*y ≤ H := by
  rcases le_total 0 y with hy|hy
  · exact (mul_le_mul_of_nonneg_right s.2 hy).trans h.2
  · exact (mul_le_mul_of_nonpos_right s.1 hy).trans h.1
lemma mul (s : Span l u x) (t : Span a b y)
    (h : (L ≤ a*l ∧ L ≤ b*l) ∧ (L ≤ a*u ∧ L ≤ b*u) ∧
          (a*l ≤ H ∧ b*l ≤ H) ∧ (a*u ≤ H ∧ b*u ≤ H)) : Span L H (x*y) := by
  constructor
  · apply s.lin; constructor
    · rw [mul_comm]; exact t.lin h.1
    · rw [mul_comm]; exact t.lin h.2.1
  · apply s.top; constructor
    · rw [mul_comm]; exact t.top h.2.2.1
    · rw [mul_comm]; exact t.top h.2.2.2
lemma div (s : Span l u x) (t : Span a b y)
    (h : 0 < a ∧ (a*L ≤ l ∧ b*L ≤ l) ∧ (u ≤ a*H ∧ u ≤ b*H)) : Span L H (x/y) := by
  have hy := h.1.trans_le t.1
  constructor
  · rw [le_div_iff₀ hy,mul_comm]; exact (t.top h.2.1).trans s.1
  · rw [div_le_iff₀ hy,mul_comm]; exact s.2.trans (t.lin h.2.2)

lemma near (s : Span l u x) (hy : |y| ≤ 1) (m r : ℝ)
    (h : m-r ≤ l ∧ u ≤ m+r) : x*y ≤ m*y + r := by
  have h0 : |x-m| ≤ r := abs_le.mpr (by constructor <;> linarith [s.1,s.2])
  have ht := mul_le_mul h0 hy (abs_nonneg _) ((abs_nonneg _).trans h0)
  rw [← abs_mul,mul_one] at ht
  linarith only [(le_abs_self _).trans ht]
end Span
end
end Kuramoto.Near.Ultra
