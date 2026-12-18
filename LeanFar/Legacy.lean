import Kuramoto.Mu0.Assembly
import Kuramoto.Far.Region

/-! PROVED: existing Paper-2 certificates lifted to arbitrary fractional-link
states, at the exact Mu0 FarExclusion degree normalization. -/
open Finset
namespace Kuramoto.Mu0.LeanFar
open Kuramoto.Far
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma degree_sum (hd : DegreeGE s (6929/10000 : ℝ)) :
    ∀ u, (6929/10000 : ℝ) * Fintype.card V ≤ ∑ v, s.A u v := by
  intro u
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hn).mp (hd u)

lemma rho_order (k : ℤ) : s.rho k = orderParam s.θ k := rfl
lemma R4_defect : R s 36 = 1-D4 s.θ := by
  rw [R_eq, rho_order]
  norm_num [D4]

/-- Generic moment relaxation and checked split dual certificate imply exclusion. -/
theorem exclude_parts (hd : DegreeGE s (6929/10000 : ℝ))
    (hyps : List (Int × Int × Nat)) (Ls : List (List (Int × Nat)))
    (hs : checkSum Ls = true)
    (hc : ∀ L ∈ Ls, ∃ items, checkPart 6929 10000 hyps L items = true)
    (hh : ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * R s h.2.2) : False := by
  apply checkSum_sound s Ls hs
  intro L hL
  obtain ⟨items,hi⟩ := hc L hL
  exact checkPart_sound s (by norm_num) hyps L items hi (degree_sum s hd) hh

/-- The old cap certificate needs only torque/PSD, not local minimality. -/
theorem R1_lt (hd : DegreeGE s (6929/10000 : ℝ))
    (hD : (1/5:ℝ) ≤ D4 s.θ) : R s 33 < 1/50 := by
  by_contra h
  have hR : 1/50 ≤ R s 33 := le_of_not_gt h
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine check_sound s (by norm_num) CapR1Cert.hyps CapR1Cert.items CapR1Cert.ok
    (degree_sum s hd) ?_
  intro x hx
  simp only [CapR1Cert.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r1 33,r0 34,r1 34,r0 35,r1 35,r0 36,r0 37,r1 37])

/-- PROVED: the entire closed band [1/2,11/20], including both endpoints. -/
theorem no_Bd45 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (1/2:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (11/20:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd45.hyps Bd45.Ls Bd45.sum_ok Bd45.parts_ok ?_
  intro x hx
  simp only [Bd45.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: the entire closed band [11/20,3/5], including both endpoints. -/
theorem no_Bd50 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (11/20:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (3/5:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd50.hyps Bd50.Ls Bd50.sum_ok Bd50.parts_ok ?_
  intro x hx
  simp only [Bd50.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: the entire closed band [3/5,7/10], including both endpoints. -/
theorem no_Bd60 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (3/5:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (7/10:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd60.hyps Bd60.Ls Bd60.sum_ok Bd60.parts_ok ?_
  intro x hx
  simp only [Bd60.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: the entire closed band [98/125,87/100], including both endpoints. -/
theorem no_Bd784 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (98/125:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (87/100:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd784.hyps Bd784.Ls Bd784.sum_ok Bd784.parts_ok ?_
  intro x hx
  simp only [Bd784.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: the entire closed band [87/100,93/100], including both endpoints. -/
theorem no_Bd87 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (87/100:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (93/100:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd87.hyps Bd87.Ls Bd87.sum_ok Bd87.parts_ok ?_
  intro x hx
  simp only [Bd87.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: the entire closed band [93/100,24/25], including both endpoints. -/
theorem no_Bd93 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (93/100:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (24/25:ℝ)) : False := by
  have hR := R1_lt s hd (by linarith)
  have h4 := R4_defect s
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine exclude_parts s hd Bd93.hyps Bd93.Ls Bd93.sum_ok Bd93.parts_ok ?_
  intro x hx
  simp only [Bd93.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

theorem no_Bd70 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (7/10:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (98/125:ℝ)) : False := by
  have h4 := R4_defect s
  have hR := (R1_lt s hd (by linarith)).le
  have r0 := R_nonneg s
  have r1 := R_le_one s
  refine check_sound s (by norm_num) LeafA.hyps LeafA.items LeafA.ok (degree_sum s hd) ?_
  intro x hx
  simp only [LeafA.hyps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast; linarith [r0 33,r0 34,r1 34,r0 35,r1 35,r0 37,r1 37,r0 38,r1 38,r0 39,r1 39])

/-- PROVED: a genuine subregion of the exact FarExclusion interface. -/
theorem exclude_half_to_24_25 (hd : DegreeGE s (6929/10000 : ℝ))
    (hlo : (1/2:ℝ) ≤ D4 s.θ) (hhi : D4 s.θ ≤ (24/25:ℝ)) : False := by
  rcases le_total (D4 s.θ) (11/20) with h | h
  · exact no_Bd45 s hd hlo h
  rcases le_total (D4 s.θ) (3/5) with h' | h'
  · exact no_Bd50 s hd h h'
  rcases le_total (D4 s.θ) (7/10) with h | h
  · exact no_Bd60 s hd h' h
  rcases le_total (D4 s.θ) (98/125) with h' | h'
  · exact no_Bd70 s hd h h'
  rcases le_total (D4 s.θ) (87/100) with h | h
  · exact no_Bd784 s hd h' h
  rcases le_total (D4 s.θ) (93/100) with h' | h'
  · exact no_Bd87 s hd h h'
  · exact no_Bd93 s hd h' hhi

#print axioms exclude_parts
#print axioms R1_lt
#print axioms exclude_half_to_24_25
end Kuramoto.Mu0.LeanFar
