import Kuramoto.Near.U1Frame
import Kuramoto.Near.U1PaidBudget
import Kuramoto.Near.U1AdjacentSingular
import Kuramoto.Near.U1AdjacentRegular
import Kuramoto.Envelope
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def canonicalKernel (V r t : ℝ) (i : Fin 4) (u : ℝ) (j : Fin 4) (v : ℝ) :=
  beta V r t i (chart u)+beta V r t j (chart v)+
  (torque V r t i (chart u)-torque V r t j (chart v))*phaseS i u j v+
  (∑ k, (member V i (chart u) k-member V j (chart v) k)^2)*phaseC i u j v

lemma canonical_kernel_same (V r t : ℝ) (i : Fin 4) (u v : ℝ) :
    canonicalKernel V r t i u i v = sameKernel V r t i u v := by
  unfold canonicalKernel sameKernel
  rw [(phase_same i u v).1,(phase_same i u v).2]
lemma canonical_kernel_adjacent (V r t : ℝ) (i : Fin 4) (u v : ℝ) :
    canonicalKernel V r t i u (i+1) v = adjacentKernel V r t i u v := by
  unfold canonicalKernel adjacentKernel
  rw [(phase_adjacent i u v).1,(phase_adjacent i u v).2]
lemma canonical_kernel_opposite (V r t : ℝ) (i : Fin 4) (u v : ℝ) :
    canonicalKernel V r t i u (i+2) v = oppositeKernel V r t i u v := by
  unfold canonicalKernel oppositeKernel
  rw [(phase_opposite i u v).1,(phase_opposite i u v).2]

lemma canonical_kernel_swap (V r t : ℝ) (i j : Fin 4) (u v : ℝ) :
    canonicalKernel V r t j v i u=canonicalKernel V r t i u j v := by
  unfold canonicalKernel phaseS phaseC
  simp_rw [sub_sq_comm (member V j (chart v) _) (member V i (chart u) _)]
  ring
lemma canonical_bound_swap (V r t : ℝ) (i j : Fin 4) (u v : ℝ) :
    canonicalBound V r t j v i u=canonicalBound V r t i u j v := by
  have hg : (∑ k, gramFactor V r t j k*gramFactor V r t i k)=
      ∑ k, gramFactor V r t i k*gramFactor V r t j k := by
    apply sum_congr rfl;intro k _;ring
  have hi : (if j=i then Real.sin v*Real.sin u else 0)=
      (if i=j then Real.sin u*Real.sin v else 0) := by
    by_cases h : i=j <;> simp [h,eq_comm,mul_comm]
  unfold canonicalBound
  rw [hg,hi]
  ring

lemma adjacent_nonnegative {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    0 ≤ adjacentKernel V r t i u v := by
  obtain ⟨hU,hZ⟩ := parameter_weights hh
  have hU' : 0<a+V := lt_of_lt_of_le (by norm_num) hU.1
  have hZ' : 0<b-V := lt_of_lt_of_le (by norm_num) hZ.1
  have he := adjacent_kernel_polynomial (r:=r) (t:=t) hU' hZ' i hu0 hv0
  have hy := small_coord hu0 hu
  have hz := small_coord hv0 hv
  have hp : 0 ≤ adjPoly V r t i (chart u) (chart v) := by
    fin_cases i
    · exact adjacent0_nonnegative hh hy hz
    · exact adjacent1_nonnegative hh hy hz
    · exact adjacent2_nonnegative hh hy hz
    · exact adjacent3_nonnegative hh hy hz
  rw [←he] at hp
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hp (chartD_pos _)) (chartD_pos _)

lemma canonical_adjacent_nonnegative {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    0 ≤ canonicalBound V r t i u (i+1) v :=
  (adjacent_nonnegative hh i hu0 hv0 hu hv).trans (canonical_adj_upper hh i hu0 hv0 hu hv)

lemma four_cases (i j : Fin 4) : j=i ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem canonical_envelopes {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    0 ≤ canonicalBound V r t i u j v ∧
    canonicalKernel V r t i u j v ≤ canonicalBound V r t i u j v := by
  rcases four_cases i j with he|he|he|he
  · subst j
    rw [canonical_kernel_same]
    exact ⟨canonical_same_nonnegative hh i hu0 hv0 hu hv,canonical_same_upper hh i hu0 hv0 hu hv⟩
  · subst j
    rw [canonical_kernel_adjacent]
    exact ⟨canonical_adjacent_nonnegative hh i hu0 hv0 hu hv,canonical_adj_upper hh i hu0 hv0 hu hv⟩
  · subst j
    rw [canonical_kernel_opposite]
    exact ⟨canonical_opposite_nonnegative hh i,canonical_opposite_upper hh i hu0 hv0 hu hv⟩
  · rw [he,canonical_bound_swap,canonical_kernel_swap,canonical_kernel_adjacent]
    exact ⟨canonical_adjacent_nonnegative hh j hv0 hu0 hv hu,canonical_adj_upper hh j hv0 hu0 hv hu⟩

variable {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)

def Compatible (V r t : ℝ) (f : Test W) : Prop :=
  ∀ u, |O.offset u| ≤ 60/500000 →
    f.β u=beta V r t (O.label u) (chart (O.offset u)) ∧
    f.τ u=orient O.reflect*torque V r t (O.label u) (chart (O.offset u)) ∧
    f.v u=embed (member V (O.label u) (chart (O.offset u)))

lemma compatible_kernel {V r t : ℝ} {f : Test W} (hf : Compatible O V r t f) (u v : W)
    (hu : |O.offset u| ≤ 60/500000) (hv : |O.offset v| ≤ 60/500000) :
    f.K s u v = canonicalKernel V r t (O.label u) (O.offset u) (O.label v) (O.offset v) := by
  obtain ⟨hβu,hτu,hvu⟩ := hf u hu
  obtain ⟨hβv,hτv,hvv⟩ := hf v hv
  have he := frame_differences O u v
  unfold Test.K kernel canonicalKernel
  rw [hβu,hβv,hτu,hτv,hvu,hvv,embed_distance,he.2]
  linear_combination (torque V r t (O.label u) (chart (O.offset u))-
    torque V r t (O.label v) (chart (O.offset v)))*he.1

/-- Both denominator-cleared signs, hence the actual free and linked envelopes. -/
theorem compatible_envelopes {V r t : ℝ} (hh : Assumptions V r t) {f : Test W}
    (hf : Compatible O V r t f) (u v : W) :
    0 ≤ (majorant O V r t).bound O u v ∧
    inside 60 (O.offset u) (O.offset v)*f.K s u v ≤ (majorant O V r t).bound O u v := by
  by_cases h : |O.offset u| ≤ 60/500000 ∧ |O.offset v| ≤ 60/500000
  · obtain ⟨hfree,hlinked⟩ := canonical_envelopes hh (O.label u) (O.label v)
      (O.offset_abs u) (O.offset_abs v) h.1 h.2
    have hd := mul_pos (chartD_pos (chart (O.offset u))) (chartD_pos (chart (O.offset v)))
    have hs := mul_nonneg hd.le hfree
    have ht := mul_nonneg hd.le (sub_nonneg.mpr hlinked)
    have hp : 0 ≤ canonicalBound V r t (O.label u) (O.offset u) (O.label v) (O.offset v) :=
      Kuramoto.Envelope.free hd rfl hs
    have hq : canonicalKernel V r t (O.label u) (O.offset u) (O.label v) (O.offset v)+0 ≤
        canonicalBound V r t (O.label u) (O.offset u) (O.label v) (O.offset v) :=
      Kuramoto.Envelope.linked
        (g := (chartD (chart (O.offset u))*chartD (chart (O.offset v)))*
          (canonicalBound V r t (O.label u) (O.offset u) (O.label v) (O.offset v)-
           canonicalKernel V r t (O.label u) (O.offset u) (O.label v) (O.offset v)))
        hd (by ring) (by simpa only [sub_zero] using ht)
    rw [bound_on_inner O V r t u v h.1 h.2,compatible_kernel O hf u v h.1 h.2]
    simpa [inside,maskI,h.1,h.2] using And.intro hp (by simpa using hq)
  · have hp := bound_with_outer O hh u v h
    refine ⟨hp,?_⟩
    unfold inside maskI
    split_ifs <;> simp_all

variable [Nonempty W]

theorem paid_inner {A B C σ : ℝ} (hp : Paid O A B C σ)
    (ht : Kuramoto.Near.Central.Tight O) {f : Test W}
    (hf : Compatible O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) f) :
    Inner O f (majorant O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ)) := by
  have hh := assumptions hp.hA hp.hB hp.hC hp.hl hp.hu
  refine ⟨?_,majorant_small O hh,fun u v => (compatible_envelopes O hh hf u v).1,
    fun u v => (compatible_envelopes O hh hf u v).2⟩
  intro u
  have hβ : insideB O f u=insideBeta O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) u := by
    by_cases hu : |O.offset u| ≤ 60/500000
    · simp only [insideB,insideBeta,maskI,ite_eq_left hu,(hf u hu).1]
    · simp [insideB,insideBeta,maskI,hu]
  rw [hβ]
  exact paid_majorant_one O hp ht u
end
end Kuramoto.Near.Ultra.AngularData
