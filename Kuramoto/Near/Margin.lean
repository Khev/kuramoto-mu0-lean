import Kuramoto.Near.Local
namespace Kuramoto.Near.Central
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}

def Card.n (c : Card) (i : Fin c.vs.length) : ℝ := ∑ d, (c.weight i d:ℝ)
lemma Card.n0 (c : Card) (i : Fin c.vs.length) : 0 ≤ c.n i := by unfold n; positivity

/-- At ordinary vertex pairs keep half of the 10^-7 allowance. -/
def Strong (c : Card) (f : Fin 15 → Field V) (P : FullSheets θ) :=
  ∀ i j, ∃ k : ℝ,
    (∀ a, k*(P.q a-P.z)+(c.n i+c.n j)*(5/10^8*(X P a)^2) ≤
      c.test f P i j a+c.test f P j i a) ∨
    (c.pt i = 0 ∧ c.pt j = 0 ∧ P.width ≤ 6/1000 ∧
      ∀ a, k*(P.q a-P.z)-(c.n i+c.n j)*bonus P a ≤
        c.test f P i j a+c.test f P j i a)

omit [Nonempty V] in
lemma Strong.weak {c : Card} {f : Fin 15 → Field V} {P : FullSheets θ}
    (h : Strong c f P) : Pointwise c f P := by
  intro i j
  obtain ⟨k,hk⟩ := h i j
  have hn := add_nonneg (c.n0 i) (c.n0 j)
  rcases hk with h'|⟨_,_,ht,h'⟩
  · refine ⟨k,0,le_rfl,Or.inl rfl,fun a => le_trans ?_ (h' a)⟩
    rw [zero_mul,sub_zero]; exact le_add_of_nonneg_right (mul_nonneg hn (by positivity))
  · exact ⟨k,_,hn,Or.inr ht,h'⟩

lemma small_bonus (P : FullSheets θ) (hh : P.width ≤ 1/10^8) :
    avg (bonus P) ≤ 4/10^12*S P := by
  have h := moments P
  have hz : P.z ≤ (1/10^8)^2 := by
    rw [← P.width_sq]; exact pow_le_pow_left₀ P.width_nonneg hh 2
  have ht := mul_le_mul_of_nonneg_right hz (P.z_nonneg.trans h.low)
  have hv := h.v3
  have hv0 := h.vpos
  have hs := P.z_nonneg.trans h.low
  unfold bonus; simp only [avg_add,avg_sub,avg_mul]
  unfold S V4 T at *
  linarith only [ht,hv,hv0,hs]

def adjust (P : FullSheets θ) (q p : Bill) : Bill :=
  ⟨p.base+S P*(q.base+23/100*P.z*q.J),p.a+S P*q.a,p.b+S P*q.b,p.d+S P*q.d⟩

omit [Nonempty V] in
lemma adjust_eq (P : FullSheets θ) (q p : Bill) (x : Vec) :
    (adjust P q p).score P x = p.score P x+S P*q.eval x := by
  unfold Bill.score Bill.eval adjust Bill.J; dsimp; ring

omit [Nonempty V] in
lemma adjust_total (P : FullSheets θ) (q : Bill) (p : Fin 15 → Bill) (c : Card)
    (i : Fin c.vs.length) (x : Vec) :
    c.total (fun d => adjust P q (p d)) P i x = c.total p P i x+c.n i*(S P*q.eval x) := by
  simp only [Card.total,Card.n,adjust_eq,mul_add,sum_add_distrib,← sum_mul]

theorem margin {c : Card} {f : Fin 15 → Field V} {P : FullSheets θ}
    (hh : P.width ≤ 1/10^8) (h : Strong c f P) (q : Bill)
    (h0 : q.eval 0 = 4/10^12) (hv : ∀ i, -(5/10^8) ≤ q.eval (c.pt i)) :
    c.polar (fun d => adjust P q (f d).bill) P := by
  intro i j
  rw [adjust_total P q (fun d => (f d).bill),adjust_total P q (fun d => (f d).bill)]
  obtain ⟨k,hk⟩ := h i j
  have hs := P.z_nonneg.trans (moments P).low
  rcases hk with ha|⟨hi,hj,_,ha⟩
  · have he := avg_mono ha
    rw [avg_add,avg_mul,avg_sub,P.mean_q,avg_const,sub_self,mul_zero,zero_add,avg_mul,avg_mul,
      avg_add,test_mean,test_mean] at he
    unfold S
    unfold S at hs
    linarith only [he,mul_le_mul_of_nonneg_left (hv j) (mul_nonneg (c.n0 i) hs),
      mul_le_mul_of_nonneg_left (hv i) (mul_nonneg (c.n0 j) hs)]
  · have he := avg_mono ha
    rw [avg_sub,avg_mul,avg_sub,P.mean_q,avg_const,sub_self,mul_zero,avg_mul,
      avg_add,test_mean,test_mean] at he
    have hb := mul_le_mul_of_nonneg_left (small_bonus P hh) (add_nonneg (c.n0 i) (c.n0 j))
    rw [hj,hi,h0] at *
    linarith only [he,hb]
end
end Kuramoto.Near.Central
