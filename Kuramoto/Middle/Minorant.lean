import Kuramoto.Middle.Charged
import Kuramoto.Kernel.RationalChecker
/-! PROVED. Checkable quartic incident multipliers for the heavy packets. -/
namespace Kuramoto.Middle.Heavy
open Kuramoto.Near Mu0 Finset Kernel.Bernstein
structure Minorant where
  lo : ℚ
  hi : ℚ
  y : List ℚ
  gap : List ℚ

def coefficients (xs : List ℚ) (i j : ℕ) : ℚ := if j = 0 then xs.getD i 0 else 0
def good (p : Minorant) (yt gt : SignTree) : Bool :=
  check false 12 0 (ratTensorConvert 12 0 (coefficients p.y)) yt &&
  check false 12 0 (ratTensorConvert 12 0 (coefficients p.gap)) gt
noncomputable section
def poly (xs : List ℚ) (t : ℝ) := ∑ i ∈ range 13, (xs.getD i 0:ℝ)*t^i
def location (p : Minorant) (t : ℝ) := (p.lo:ℝ)+((p.hi:ℝ)-p.lo)*t
def qAt (x : ℝ) := chartC x^2*x^2/chartD x^4

def Matches (p : Minorant) : Prop := ∀ t : ℝ,
  poly p.gap t = chartC (location p t)^2-chartD (location p t)^4*poly p.y t

lemma poly_nonneg {xs : List ℚ} {tr : SignTree}
    (h : check false 12 0 (ratTensorConvert 12 0 (coefficients xs)) tr = true)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ poly xs t := by
  have hp := check_polynomial_sound false 12 0 (coefficients xs) tr h ht
    (s:=t) (t:=0) ⟨le_rfl,zero_le_one⟩
  simpa [Signed,coefficients,poly] using hp

/-- Both signs are checked on closed intervals, with no loss at zero. -/
theorem bound {p : Minorant} {yt gt : SignTree} (h : good p yt gt = true)
    (hm : Matches p) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ location p t^2*poly p.y t ∧
      location p t^2*poly p.y t ≤ qAt (location p t) := by
  simp only [good,Bool.and_eq_true] at h
  have hy := poly_nonneg h.1 ht
  have hg := poly_nonneg h.2 ht
  rw [hm] at hg
  refine ⟨mul_nonneg (sq_nonneg _) hy,?_⟩
  unfold qAt
  rw [le_div_iff₀ (pow_pos (chartD_pos _) 4)]
  nlinarith only [mul_nonneg (sq_nonneg (location p t)) hg]

variable {V : Type} [Fintype V] [Nonempty V]
/-- The actual mean of a minorant is at most one after division by H². -/
theorem mean_le_one {θ : V → ℝ} (P : FullSheets θ) {H : ℝ} (hH : 0 < H)
    (hz : P.z ≤ H^2) (r : V → ℝ) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ P.q v) :
    (∀ v, 0 ≤ r v/H^2) ∧ avg (fun v => r v/H^2) ≤ 1 := by
  refine ⟨fun v => div_nonneg (hr v).1 (sq_nonneg _),?_⟩
  have hb : avg r ≤ P.z := (avg_mono fun v => (hr v).2).trans_eq P.mean_q
  have he : avg (fun v => r v/H^2) = avg r/H^2 := by
    simp only [div_eq_mul_inv,mul_comm _ (H^2)⁻¹,avg_mul]
  rw [he,div_le_one (pow_pos hH 2)]
  exact hb.trans hz
end
end Kuramoto.Middle.Heavy
