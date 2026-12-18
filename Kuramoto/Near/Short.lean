import Kuramoto.Near.Tight
import Kuramoto.Near.E3
/-! An alternative near assembly. Additional margin on the ordinary M1 pairs
    lets us omit the exterior U1 packet and shrink the central mass box. -/
namespace Kuramoto.Near.Central
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

def StrongTests : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      deviation O ≤ 61/10000 → ∃ f : Fin 15 → Field V,
        (∀ d, Fits O (f d)) ∧ (∀ c ∈ cards, c.band O.sheets.width → Strong c f O.sheets)

theorem StrongTests.weaken (h : StrongTests) : Tests := by
  intro V _ _ s hd O hp hh hs
  obtain ⟨f,hf,ht⟩ := h V s hd O (by linarith) hh hs
  exact ⟨f,hf,fun c hc hb => (ht c hc hb).weak⟩

theorem concentrate (t : StrongTests) (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.width) (hh : O.sheets.width ≤ 1/10^8)
    (hs : deviation O ≤ 61/10000) : Tight O := by
  by_contra hn
  have hH : O.sheets.width ≤ 101/10000 := by linarith
  obtain ⟨f,hf,ht⟩ := t V s hd O hp hH hs
  let u := shift (S O.sheets) (opp s O) (reserve O.sheets)
  have hu := offset_tiny hd O hp hh hs
  have hx : ¬Pinned (r O+u,v O-u,e O) := fun h => hn (from_pin O u hu.1 hu.2 h)
  obtain ⟨q,hq,hq',hv⟩ := choose _ hx
  have hc := cuts hd O hs
  obtain ⟨c,hm,hb,he⟩ := covered (project hd O hp hH hs hc) hp hH
  obtain ⟨d,hy⟩ := select hm O.sheets he
    (margin hh (ht c hm hb) q hq (fun i => hv _ (vertices_small hm i)))
  have h := moments O.sheets
  have hz : 0 < O.sheets.z := by rw [← O.sheets.width_sq]; positivity
  have hw : O.sheets.z ≤ (101/10000)^2 := by
    rw [← O.sheets.width_sq]; exact pow_le_pow_left₀ hp.le hH 2
  obtain ⟨ho,ho'⟩ := opposite hd O hp hH hs
  apply cancel (hz.trans_le h.low) (boundS O hH) h.low hw h.vpos h.gap ho ho' hc.nonneg
    le_rfl (J_bound O (hf d)) (upper hd O hH (hf d))
  rw [adjust_eq] at hy
  have hy' := hy.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (hz.le.trans h.low) hq'))
  simp only [Bill.score,Bill.eval,Bill.J] at hy' ⊢
  linarith only [hy']

def Core : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 1/10^8 →
      0 < O.sheets.radianSq → O.sheets.radianSq ≤ (1/500000:ℝ)^2 →
        Ultra.Input O → Tight O → Ultra.CentralDomain O → Ultra.Central O

theorem short (t : StrongTests) (u : Core) : NearExclusion := by
  intro V _ _ s hd O hp hh
  by_cases hs : deviation O ≤ 61/10000
  · rcases le_total O.sheets.width (1/10^8) with ht|ht
    · have hr := O.sheets.radianSq_bounds
      rw [← O.sheets.width_sq] at hr
      have hl := (pow_pos hp 2).trans_le hr.1
      have hu : O.sheets.radianSq ≤ (1/500000:ℝ)^2 := by
        apply hr.2.trans
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have hpi : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
        linarith [mul_le_mul_of_nonneg_right hpi.le hp.le]
      have h := concentrate t hd O hp ht hs
      have hb : Ultra.Center O := fun i => le_trans (h i) (by norm_num)
      exact Ultra.central_close hd O hl hu
        (u V s hd O hp ht hl hu (Ultra.input hd O hl hu) h (Ultra.central_face O hb))
    · exact reduce t.weaken V s hd O ht hh hs
  · exact Cone.complete V s hd O hp hh (by linarith)
end
end Kuramoto.Near.Central
