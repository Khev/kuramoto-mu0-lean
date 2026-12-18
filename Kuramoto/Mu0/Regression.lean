import Kuramoto.Mu0.Assembly

/-! PROVED: statement-fidelity regression checks for the two FRONTEND caveats. -/
open Finset
namespace Kuramoto.Mu0.Regression

/-- A literal seven-place decimal cannot supply the packets' rational floor. -/
theorem literal_decimal_normalization_fails :
    (6929077/10^7:ℝ)*(1000000000-1) ≤ 692907700 ∧
    ((692907700:ℝ)+1)/1000000000 < 6929077063695863/10^16 := by norm_num

abbrev Vertex := Fin 4 × Fin 2

def squareGraph : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧ (v.1=w.1 ∨ v.1=w.1+1 ∨ w.1=v.1+1)
  symm := ⟨by intro v w h; aesop⟩
  loopless := ⟨by intro v; simp⟩
instance : DecidableRel squareGraph.Adj := fun v w => inferInstanceAs
  (Decidable (v ≠ w ∧ (v.1=w.1 ∨ v.1=w.1+1 ∨ w.1=v.1+1)))

noncomputable def phase (v : Vertex) : ℝ := (v.1:ℕ)*Real.pi/2
noncomputable def C (j : Fin 4) : ℝ := if j=0 then 1 else if j=2 then -1 else 0
noncomputable def S (j : Fin 4) : ℝ := if j=1 then 1 else if j=3 then -1 else 0

lemma corner_cos (j : Fin 4) : Real.cos ((j:ℕ)*Real.pi/2) = C j := by
  fin_cases j <;> norm_num [C]
  · rw [show (3:ℝ)*Real.pi/2 = Real.pi+Real.pi/2 by ring, Real.cos_add]
    simp
lemma corner_sin (j : Fin 4) : Real.sin ((j:ℕ)*Real.pi/2) = S j := by
  fin_cases j <;> norm_num [S]
  · rw [show (3:ℝ)*Real.pi/2 = Real.pi+Real.pi/2 by ring, Real.sin_add]
    simp
lemma cos_diff (v w : Vertex) :
    Real.cos (phase v-phase w) = C v.1*C w.1+S v.1*S w.1 := by
  simp only [Real.cos_sub, phase, corner_cos, corner_sin]
lemma sin_diff (v w : Vertex) :
    Real.sin (phase v-phase w) = S v.1*C w.1-C v.1*S w.1 := by
  simp only [Real.sin_sub, phase, corner_cos, corner_sin]

lemma degree_five (v : Vertex) : squareGraph.degree v = 5 := by
  fin_cases v <;> decide +kernel
lemma dense : ConnectivityGE squareGraph mu0 := by
  have he : squareGraph.minDegree = 5 := by
    apply le_antisymm
    · exact (squareGraph.minDegree_le_degree (0,0)).trans_eq (degree_five _)
    · exact squareGraph.le_minDegree_of_forall_le_degree 5 (by intro v; rw [degree_five])
  unfold ConnectivityGE
  rw [he]
  norm_num [Vertex]
  linarith [mu0_bounds.2]
lemma stationary : ∀ v, field squareGraph phase v = 0 := by
  intro v
  unfold field
  simp_rw [sin_diff]
  fin_cases v <;> norm_num [squareGraph, C, S, Fintype.sum_prod_type, Fin.sum_univ_succ]
lemma psd : ∀ f : Vertex → ℝ, 0 ≤ hessForm squareGraph phase f := by
  intro f
  unfold hessForm
  apply mul_nonneg (by norm_num)
  apply sum_nonneg; intro v _
  apply sum_nonneg; intro w _
  split_ifs with h
  · have hc : 0 ≤ Real.cos (phase v-phase w) := by
      rw [cos_diff]
      obtain ⟨v, vi⟩ := v
      obtain ⟨w, wi⟩ := w
      fin_cases v <;> fin_cases w <;>
        (norm_num [C, S, squareGraph] at h) <;> norm_num [C, S]
    exact mul_nonneg hc (sq_nonneg _)
  · rfl
lemma nonsync : ¬ IsSync phase := by
  intro h
  obtain ⟨k, hk⟩ := h (0,0) (1,0)
  have hcos : Real.cos (phase (0,0)-phase (1,0)) = 1 := by
    rw [hk]; exact Real.cos_int_mul_two_pi k
  norm_num [cos_diff, C, S] at hcos
lemma defect_zero : D4 phase = 0 := by
  have he (v : Vertex) : Complex.exp (((4*phase v:ℝ):ℂ)*Complex.I) = 1 := by
    have hh : Complex.exp (((4*phase v:ℝ):ℂ)*Complex.I) = Complex.exp 0 := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨(v.1:ℕ), ?_⟩
      unfold phase
      push_cast
      ring
    simpa using hh
  unfold D4 orderParam
  simp only [Int.cast_ofNat, he, sum_const, card_univ, nsmul_eq_mul, mul_one]
  norm_num [Vertex]

lemma not_local_minimum : ¬ IsLocalMin (potential squareGraph) phase := by
  intro h
  have hs : ∀ v w, Real.sin (phase v-phase w)*Real.cos (phase v-phase w) = 0 := by
    intro v w
    rw [cos_diff, sin_diff]
    obtain ⟨v, vi⟩ := v
    obtain ⟨w, wi⟩ := w
    fin_cases v <;> fin_cases w <;> norm_num [C, S]
  have he := P2.square_links squareGraph h hs (u := (0,0)) (v := (1,0)) (by decide +kernel)
  norm_num [cos_diff, C, S] at he

/-- The PSD-only replacement of the main theorem is false at this threshold. -/
theorem psd_only_counterexample :
    ConnectivityGE squareGraph mu0 ∧ (∀ v, field squareGraph phase v = 0) ∧
    (∀ f, 0 ≤ hessForm squareGraph phase f) ∧ ¬ IsSync phase ∧
    ¬ IsLocalMin (potential squareGraph) phase ∧ D4 phase = 0 :=
  ⟨dense, stationary, psd, nonsync, not_local_minimum, defect_zero⟩

end Kuramoto.Mu0.Regression
