import Kuramoto.Mu0.Law
import Kuramoto.P2.NearMainPartitionTrig

/-! PROVED: full closed sheets, exact moments and dihedral ordering.
Unlike Paper 2's narrow main/stray partition, here h=π/4 in PhasePartition,
so every atom belongs to a sheet. The certificate width is `width`, not h. -/
open Finset
namespace Kuramoto.Mu0
open P2.NearMain
variable {V : Type} [Fintype V]

abbrev FullSheets (θ : V → ℝ) := PhasePartition θ (Real.pi/4)

namespace FullSheets
variable {θ : V → ℝ} (P : FullSheets θ)

lemma all_main : P.main = univ := by
  classical
  ext i
  simp only [PhasePartition.mem_main, mem_univ, iff_true]
  exact P.abs_u i
lemma no_stray : P.stray = ∅ := by
  classical
  simp [PhasePartition.stray, P.all_main]
lemma no_dust : P.b = 0 := by simp [PhasePartition.b, P.no_stray]
lemma mass_one [Nonempty V] : ∑ j, P.X j = 1 := by rw [P.mass_groups, P.no_dust]; ring

lemma weighted_eq_avg (f : V → ℝ) : (∑ i, P.x i*f i) = avg f := by
  simp only [PhasePartition.x, avg, ← mul_sum]
  ring
lemma mass_indicator (j : Fin 4) :
    P.X j = avg (fun i => if P.corner i=j then 1 else 0) := by
  classical
  rw [← P.weighted_eq_avg]
  simp [PhasePartition.X, PhasePartition.group, P.all_main, sum_filter, mul_ite]

lemma mean_sin : avg (fun i => Real.sin (4*P.u i)) = 0 := by
  rw [← P.weighted_eq_avg]; exact P.fourth_sine
lemma mean_cos : avg (fun i => Real.cos (4*P.u i)) = ‖orderParam θ 4‖ := by
  rw [← P.weighted_eq_avg]; exact P.fourth_cosine

noncomputable def p (i : V) : ℝ := Real.sin (4*P.u i)/4
noncomputable def q (i : V) : ℝ := (1-Real.cos (4*P.u i))/8
noncomputable def z (_P : FullSheets θ) : ℝ := (1-‖orderParam θ 4‖)/8
noncomputable def width : ℝ := Real.sqrt P.z

lemma mean_p : avg P.p = 0 := by
  have he : P.p = fun i => (1/4:ℝ)*Real.sin (4*P.u i) := by funext i; unfold p; ring
  rw [he, avg_mul, P.mean_sin, mul_zero]
lemma mean_q [Nonempty V] : avg P.q = P.z := by
  have he : P.q = fun i => (1/8:ℝ)*1+(-(1/8:ℝ))*Real.cos (4*P.u i) := by
    funext i; unfold q; ring
  rw [he, avg_add, avg_mul, avg_mul, avg_const, P.mean_cos]
  unfold z; ring
lemma q_eq (i : V) : P.q i = (Real.sin (P.u i))^2*(Real.cos (P.u i))^2 := by
  have h1 := Real.cos_two_mul (2*P.u i)
  have h2 := Real.sin_two_mul (P.u i)
  have h3 := Real.sin_sq_add_cos_sq (2*P.u i)
  rw [show 2*(2*P.u i)=4*P.u i by ring] at h1
  have h4 : (Real.sin (2*P.u i))^2 = 4*(Real.sin (P.u i))^2*(Real.cos (P.u i))^2 := by rw [h2]; ring
  unfold q
  nlinarith only [h1, h3, h4]
lemma q_nonneg (i : V) : 0 ≤ P.q i := by rw [P.q_eq]; positivity
lemma z_nonneg [Nonempty V] : 0 ≤ P.z := by
  unfold z; have := P2.norm_orderParam_le θ 4; linarith
lemma z_le [Nonempty V] : P.z ≤ 1/8 := by
  unfold z; have := norm_nonneg (orderParam θ 4); linarith
lemma width_nonneg : 0 ≤ P.width := Real.sqrt_nonneg _
lemma width_sq [Nonempty V] : P.width^2 = P.z := Real.sq_sqrt P.z_nonneg
lemma defect_width [Nonempty V] : D4 θ = 16*P.width^2-64*P.width^4 := by
  have he := P.width_sq
  unfold z at he
  unfold D4
  nlinarith [sq_nonneg (P.width^2)]
lemma width_pos [Nonempty V] (hD : 0 < D4 θ) : 0 < P.width := by
  have he := P.defect_width
  have hp := P.width_nonneg
  by_contra h
  have hz : P.width = 0 := le_antisymm (not_lt.mp h) hp
  rw [hz] at he
  norm_num at he
  linarith

end FullSheets

/-- A dihedral reindexing transports tags, including ties at closed boundaries. -/
def axes (b : Fin 4) (r : Bool) : Fin 4 ≃ Fin 4 where
  toFun j := if r then b-j else b+j
  invFun j := if r then b-j else j-b
  left_inv := by intro j; cases r <;> simp
  right_inv := by intro j; cases r <;> simp

/-- Ordered masses W,A,B,C, with no support or link-pattern assumption. -/
structure OrderedSheets (θ : V → ℝ) where
  sheets : FullSheets θ
  base : Fin 4
  reflect : Bool
  lightest : ∀ j, sheets.X ((axes base reflect) 0) ≤ sheets.X ((axes base reflect) j)
  adjacent : sheets.X ((axes base reflect) 3) ≤ sheets.X ((axes base reflect) 1)

namespace OrderedSheets
variable {θ : V → ℝ} (O : OrderedSheets θ)
noncomputable def label (i : V) : Fin 4 := (axes O.base O.reflect).symm (O.sheets.corner i)
noncomputable def offset (i : V) : ℝ := if O.reflect then -O.sheets.u i else O.sheets.u i
noncomputable def X (j : Fin 4) : ℝ := O.sheets.X ((axes O.base O.reflect) j)
lemma mass_indicator (j : Fin 4) : O.X j = avg (fun i => if O.label i=j then 1 else 0) := by
  classical
  rw [X, O.sheets.mass_indicator]
  congr 1
  funext i
  simp only [label, Equiv.symm_apply_eq]

lemma label_transport (i : V) : (axes O.base O.reflect) (O.label i) = O.sheets.corner i :=
  Equiv.apply_symm_apply _ _
/-- The transported tags still describe the actual graph phases. -/
lemma phase_exp (i : V) :
    Complex.exp (((θ i-O.sheets.shift:ℝ):ℂ)*Complex.I) =
      Complex.I^((axes O.base O.reflect) (O.label i):ℕ)*
        Complex.exp ((((if O.reflect then -O.offset i else O.offset i):ℝ):ℂ)*Complex.I) := by
  rw [O.label_transport]
  have he := O.sheets.exp_phase i 0
  simp only [sub_zero] at he
  cases hr : O.reflect <;> simpa [offset, hr] using he

lemma offset_abs (i : V) : |O.offset i| ≤ Real.pi/4 := by
  cases hr : O.reflect <;> simpa [offset, hr] using O.sheets.abs_u i
lemma mass_nonneg (j : Fin 4) : 0 ≤ O.X j := O.sheets.X_nonneg _
lemma mass_one [Nonempty V] : ∑ j, O.X j = 1 := by
  unfold X
  rw [Equiv.sum_comp, O.sheets.mass_one]
lemma W_le (j : Fin 4) : O.X 0 ≤ O.X j := O.lightest j
lemma C_le_A : O.X 3 ≤ O.X 1 := O.adjacent
lemma heaviest : (∀ j, O.X j ≤ O.X 1) ∨ (∀ j, O.X j ≤ O.X 2) := by
  by_cases h : O.X 2 ≤ O.X 1
  · left; intro j; fin_cases j
    · exact O.W_le 1
    · exact le_refl _
    · exact h
    · exact O.C_le_A
  · right; intro j; fin_cases j
    · exact O.W_le 2
    · exact le_of_lt (lt_of_not_ge h)
    · exact le_refl _
    · exact O.C_le_A.trans (le_of_lt (lt_of_not_ge h))
lemma mean_p : avg (fun i => Real.sin (4*O.offset i)/4) = 0 := by
  cases hr : O.reflect
  · have h := O.sheets.mean_p
    change avg (fun i => Real.sin (4*O.sheets.u i)/4) = 0 at h
    simpa [offset, hr] using h
  · have he : (fun i => Real.sin (4*O.offset i)/4) = fun i => (-1:ℝ)*O.sheets.p i := by
      funext i; simp only [offset, hr, ite_true, mul_neg, Real.sin_neg, FullSheets.p]; ring
    rw [he, avg_mul, O.sheets.mean_p, mul_zero]
lemma mean_q [Nonempty V] :
    avg (fun i => (1-Real.cos (4*O.offset i))/8) = O.sheets.z := by
  have h := O.sheets.mean_q
  change avg (fun i => (1-Real.cos (4*O.sheets.u i))/8) = O.sheets.z at h
  cases hr : O.reflect <;> simpa [offset, hr] using h
end OrderedSheets

/-- Frame selection uses every atom and only finite dihedral symmetries. -/
theorem orderedSheets_exists (θ : V → ℝ) : Nonempty (OrderedSheets θ) := by
  classical
  let P : FullSheets θ := phasePartition θ (Real.pi/4)
  obtain ⟨b, _, hb⟩ := exists_min_image (univ : Finset (Fin 4)) P.X (by simp)
  by_cases h : P.X (b-1) ≤ P.X (b+1)
  · exact ⟨⟨P, b, false, by
      intro j; simpa [axes] using hb (b+j) (mem_univ _), by
      simpa [axes, show b+(3:Fin 4)=b-1 by omega] using h⟩⟩
  · exact ⟨⟨P, b, true, by
      intro j; simpa [axes] using hb (b-j) (mem_univ _), by
      simpa [axes, show b-(3:Fin 4)=b+1 by omega] using (le_of_lt (lt_of_not_ge h))⟩⟩

end Kuramoto.Mu0
