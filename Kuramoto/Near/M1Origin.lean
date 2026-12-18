import Kuramoto.Kernel.RationalChecker
/-! PROVED. The limiting quadratic and dropped radial row used by weak origin checks. -/
namespace Kuramoto.Near.Central.Certificate.Origin
open Finset Kuramoto.Kernel.Bernstein

lemma quadratic_nonneg {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 0 ≤ b ∨ b^2 ≤ 4*a*c) (ht : 0 ≤ t) : 0 ≤ a+b*t+c*t^2 := by
  rcases h with hb|hd
  · positivity
  · by_cases hz : c = 0
    · rw [hz] at hd ⊢
      have hb : b = 0 := by nlinarith only [hd,sq_nonneg b]
      simp [hb,ha]
    · have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
      have he : 0 ≤ 4*c*(a+b*t+c*t^2) := by
        nlinarith only [sq_nonneg (2*c*t+b),hd]
      exact nonneg_of_mul_nonneg_right he (by positivity : 0 < 4*c)

def quadraticCheck (a b c : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b*b ≤ 4*a*c))

lemma quadraticCheck_sound {a b c : ℤ} (h : quadraticCheck a b c = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (a:ℝ)+b*t+c*t^2 := by
  have hq := of_decide_eq_true h
  apply quadratic_nonneg (by exact_mod_cast hq.1) (by exact_mod_cast hq.2.1) _ ht
  rcases hq.2.2 with hb|hd
  · exact Or.inl (by exact_mod_cast hb)
  · right
    have he : (b:ℝ)*b ≤ 4*a*c := by exact_mod_cast hd
    nlinarith only [he]

noncomputable def dropRow (b : ℕ → ℕ → ℝ) (i j : ℕ) := if i = 0 then 0 else b i j

/-- A proved nonnegative limiting row may be removed for a sufficient sign test.
This remains valid on both closed radial endpoints. -/
theorem restore_row (n m : ℕ) (b : ℕ → ℕ → ℝ) {r s : ℝ}
    (hr : r ∈ Set.Icc 0 1) (hrow : 0 ≤ eval m (b 0) s)
    (hdrop : 0 ≤ tensorEval n m (dropRow b) r s) :
    0 ≤ tensorEval n m b r s := by
  apply hdrop.trans
  rw [tensor_rows,tensor_rows]
  apply sum_le_sum
  intro i hi
  by_cases hz : i = 0
  · subst i
    simp only [dropRow,ite_true,eval,zero_mul,sum_const_zero,mul_zero]
    exact mul_nonneg (basis_nonneg n 0 hr) hrow
  · have he : dropRow b i = b i := by funext j; simp only [dropRow,hz,ite_false]
    simpa only [he] using (le_refl (basis n i r*eval m (b i) s))
end Kuramoto.Near.Central.Certificate.Origin
