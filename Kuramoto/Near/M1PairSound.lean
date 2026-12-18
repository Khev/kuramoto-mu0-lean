import Kuramoto.Near.M1Factors
import Kuramoto.Near.M1Bilinear
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace Kuramoto.Near.Central.Certificate
open RPoly Mu0 Finset

structure FactorCertificate (d : Fin 15) (p : Fin 42) where
  dl : ℤ
  dr : ℤ
  left : Bilinear.Factors
  right : Bilinear.Factors
  left_match : ∀ k : Fin 33, Bilinear.coeffCheck ((Factor.left d p).getD k.val []) (left k.val) dl = true
  right_match : ∀ k : Fin 33, Bilinear.coeffCheck ((Factor.right d p).getD k.val []) (right k.val) dr = true

noncomputable section
variable {d : Fin 15} {p r : Fin 42}
lemma FactorCertificate.dl_pos (c : FactorCertificate d p) : (0:ℝ)<c.dl := by
  exact_mod_cast (of_decide_eq_true (c.left_match 0)).1
lemma FactorCertificate.dr_pos (c : FactorCertificate d p) : (0:ℝ)<c.dr := by
  exact_mod_cast (of_decide_eq_true (c.right_match 0)).1

lemma FactorCertificate.scaled (c : FactorCertificate d p) (b : FactorCertificate d r)
    {n : ℕ} (hn : n ≤ 33) (u v : ℝ) :
    Bilinear.value n c.left b.right u v = (c.dl:ℝ)*b.dr*Factor.value n d p r u v := by
  unfold Bilinear.value Factor.value
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hli := Bilinear.coeff_sound (c.left_match ⟨i,lt_of_lt_of_le (mem_range.mp hi) hn⟩) u
  have hri := Bilinear.coeff_sound (b.right_match ⟨i,lt_of_lt_of_le (mem_range.mp hi) hn⟩) v
  rw [← hli,← hri]
  ring

/-- The arithmetic signs refer to the very same fields, prices and Gram form
as the finite-law construction. Both signs are required. -/
theorem FactorCertificate.pair_sound (c : FactorCertificate d p) (b : FactorCertificate d r)
    {u v : ℝ} (hc : 0 ≤ Bilinear.value 15 c.left b.right u v)
    (hl : 0 ≤ Bilinear.value 33 c.left b.right u v) :
    0 ≤ localCap d p r u v ∧ localKernel d p r u v+14/10000*localOpp p r ≤ localCap d p r u v := by
  rw [c.scaled b (by decide),Factor.cap_identity] at hc
  rw [c.scaled b (by decide),Factor.linked_identity] at hl
  have hp : 0 < (c.dl:ℝ)*b.dr*ev (Factor.omega p) u*ev (Factor.omega r) v := by
    rw [Factor.ev_omega,Factor.ev_omega]
    exact mul_pos (mul_pos (mul_pos c.dl_pos b.dr_pos) (pow_pos (chartD_pos _) 4))
      (pow_pos (chartD_pos _) 4)
  have hcap : 0 ≤ localCap d p r u v := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [hc]
  have hlink : 0 ≤ localCap d p r u v-localKernel d p r u v-14/10000*localOpp p r := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [hl]
  exact ⟨hcap,by linarith only [hlink]⟩

lemma swap_pair {d : Fin 15} {p r : Fin 42} {u v : ℝ}
    (h : 0 ≤ localCap d r p v u ∧
      localKernel d r p v u+14/10000*localOpp r p ≤ localCap d r p v u) :
    0 ≤ localCap d p r u v ∧
      localKernel d p r u v+14/10000*localOpp p r ≤ localCap d p r u v := by
  have hg : Gram.form (freeGram d) (localY d r v) (localY d p u) =
      Gram.form (freeGram d) (localY d p u) (localY d r v) := by
    rw [Gram.product (freeGram_checked d),Gram.product (freeGram_checked d)]
    apply sum_congr rfl;intro i hi;ring
  have hi : inn (localY d r v) (localY d p u)=inn (localY d p u) (localY d r v) := by
    unfold inn;apply sum_congr rfl;intro i hi;ring
  have hc : localCap d r p v u=localCap d p r u v := by
    unfold localCap;rw [hg,hi];ring
  have hk : localKernel d r p v u=localKernel d p r u v := by
    unfold localKernel
    simp_rw [sub_sq_comm (localVector d r v _) (localVector d p u _)]
    ring
  have ho : localOpp r p=localOpp p r := by
    unfold localOpp
    generalize (segments p).j=j
    generalize (segments r).j=k
    fin_cases j <;> fin_cases k <;> norm_num [Bounds.opp,Fin.sub_def] <;> decide
  rwa [hc,hk,ho] at h

end
end Kuramoto.Near.Central.Certificate
