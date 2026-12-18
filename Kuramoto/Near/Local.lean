import Kuramoto.Near.Envelope
namespace Kuramoto.Near.Central
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}

def raw (f : Field V) (P : FullSheets θ) (x : Vec) (a : V) :=
  (f.p a).eval x - (23/100*P.z*(f.p a).J + 4/1000*(X P a)^4 + 2*(1/10^12)*(X P a)^2)
def bonus (P : FullSheets θ) (a : V) :=
  23/100*P.z*8*(X P a)^2 + 4/1000*(X P a)^4 + 3*(1/10^12)*(X P a)^2 -
    16/1000*(X P a)^3
def Card.test (c : Card) (f : Fin 15 → Field V) (P : FullSheets θ) (i j : Fin c.vs.length)
    (a : V) := ∑ d, (c.weight i d:ℝ)*raw (f d) P (c.pt j) a

/-- Multipliers are local to the vertex pair, and constant across the angular law.
    g can pay for the exceptional pair only on the first band. -/
def Pointwise (c : Card) (f : Fin 15 → Field V) (P : FullSheets θ) :=
  ∀ i j, ∃ k g : ℝ, 0 ≤ g ∧ (g = 0 ∨ P.width ≤ 6/1000) ∧
    ∀ a, k*(P.q a-P.z)-g*bonus P a ≤ c.test f P i j a + c.test f P j i a

omit [Nonempty V] in
lemma raw_mean (f : Field V) (P : FullSheets θ) (x : Vec) :
    avg (raw f P x) = f.bill.score P x := by
  unfold raw
  simp only [avg_sub,avg_add,avg_mul,bill_mean,Bill.J,Bill.score,Field.bill,V4,S]

omit [Nonempty V] in
lemma test_mean (c : Card) (f : Fin 15 → Field V) (P : FullSheets θ) (i j : Fin c.vs.length) :
    avg (c.test f P i j) = c.total (fun d => (f d).bill) P i (c.pt j) := by
  unfold Card.test
  rw [avg_sum (fun d a => (c.weight i d:ℝ)*raw (f d) P (c.pt j) a)]
  simp only [avg_mul,raw_mean,Card.total]

theorem integrate {c : Card} {f : Fin 15 → Field V} {P : FullSheets θ}
    (hp : 1/10^8 ≤ P.width) (h : Pointwise c f P) :
    c.polar (fun d => (f d).bill) P := by
  intro i j
  obtain ⟨k,g,hg,hh,ht⟩ := h i j
  have hb : g*avg (bonus P) ≤ 0 := by
    rcases hh with hh|hh
    · rw [hh,zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hg
    unfold bonus
    simp only [avg_add,avg_sub,avg_mul]
    have he := exceptional P hp hh
    unfold S T V4 at he
    linarith only [he]
  have he := avg_mono ht
  rw [avg_sub,avg_mul,avg_sub,P.mean_q,avg_const,sub_self,mul_zero,avg_mul,avg_add,
    test_mean,test_mean] at he
  linarith only [hb,he]

/-- Remaining M1 obligations are pointwise fields and angular inequalities. -/
def Tests : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 1/10^8 ≤ O.sheets.width → O.sheets.width ≤ 101/10000 →
      deviation O ≤ 61/10000 → ∃ f : Fin 15 → Field V,
        (∀ d, Fits O (f d)) ∧ (∀ c ∈ cards, c.band O.sheets.width → Pointwise c f O.sheets)

theorem reduce (t : Tests) : M1 := by
  intro V _ _ s hd O hp hh hs
  obtain ⟨f,hf,ht⟩ := t V s hd O hp hh hs
  exact finish hd O (by linarith) hh hs (fun d => (f d).bill)
    (fun d => ⟨J_bound O (hf d),upper hd O hh (hf d)⟩)
    (fun c hc hb => integrate hp (ht c hc hb))
end
end Kuramoto.Near.Central
