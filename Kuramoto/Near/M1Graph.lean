import Kuramoto.Near.M1Schema
import Kuramoto.Near.Short
namespace Kuramoto.Near.Central.Certificate
open RPoly Kuramoto.Near.Poly Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}

/-- One chart coordinate per atom, shared by all fifteen fields. -/
structure Realization (packets : Fin 42 → Packet) (O : OrderedSheets θ) (f : Fin 15 → Field V) where
  piece : V → Fin 42
  coordinate : V → ℝ
  unit : ∀ a, coordinate a ∈ UnitI
  radius : ∀ a, ev (packets (piece a)).radius (coordinate a) = X O.sheets a
  price : ∀ d a, (f d).p a = (packets (piece a)).bill O.sheets.z (coordinate a) d

lemma q_radius (O : OrderedSheets θ) (a : V) : O.sheets.q a = q (X O.sheets a) := by
  rw [O.sheets.q_eq,chart_q (O.sheets.abs_u a)]
  unfold q X chartC chartD
  rw [sq_abs]

lemma value_realized {packets : Fin 42 → Packet} {O : OrderedSheets θ} {f : Fin 15 → Field V}
    (h : Realization packets O f) (c : Card) (i j : Fin c.vs.length) (a : V) :
    c.test f O.sheets i j a =
      value (packets (h.piece a)) c i j O.sheets.z (h.coordinate a) := by
  unfold Card.test raw value
  simp only [h.price,h.radius]
  apply sum_congr rfl; intro d hd; ring

lemma extra_radius (O : OrderedSheets θ) (a : V) :
    extra O.sheets.z (X O.sheets a) = bonus O.sheets a := by unfold extra bonus; ring

lemma good_strong {packets : Fin 42 → Packet} (hg : ∀ p, Good (packets p))
    {O : OrderedSheets θ} {f : Fin 15 → Field V} (h : Realization packets O f)
    {c : Card} (hc : c ∈ cards) (hb : c.band O.sheets.width) : Strong c f O.sheets := by
  have hz : O.sheets.z ∈ Set.Icc (lower c:ℝ) (upper c:ℝ) := by
    rw [← O.sheets.width_sq]
    constructor
    · have h0 : (0:ℝ) ≤ (c.lo:ℝ)/10000 := by positivity
      convert pow_le_pow_left₀ h0 hb.1 2 using 1 <;>
        simp [lower,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
    · convert pow_le_pow_left₀ O.sheets.width_nonneg hb.2 2 using 1 <;>
        simp [upper,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
  intro i j
  by_cases hs : Card.special c i j = true
  · obtain ⟨hi,hj,_⟩ := special_zero hs
    refine ⟨0,Or.inr ⟨hi,hj,?_,?_⟩⟩
    · have hh : (c.hi:ℝ) ≤ 60 := by exact_mod_cast special_hi c hc i j hs
      linarith [hb.2]
    intro a
    have he := (hg (h.piece a)).2 c hc O.sheets.z hz (h.coordinate a) (h.unit a) i j
    simp only [hs,Bool.true_eq,if_true,Exceptional] at he
    rw [← value_realized h,← value_realized h,h.radius,extra_radius] at he
    simpa using he
  · refine ⟨(Card.mult c i j:ℝ),Or.inl ?_⟩
    intro a
    have he := (hg (h.piece a)).2 c hc O.sheets.z hz (h.coordinate a) (h.unit a) i j
    simp only [hs,Bool.false_eq_true,ite_false,Normal] at he
    rw [← value_realized h,← value_realized h,h.radius,← q_radius O] at he
    exact he

/-- The remaining M1 field obligation has no polarization premises. -/
def Fields (packets : Fin 42 → Packet) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      deviation O ≤ 61/10000 → ∃ f : Fin 15 → Field V,
        (∀ d, Fits O (f d)) ∧ Nonempty (Realization packets O f)

theorem strongTests_of_fields {packets : Fin 42 → Packet} (hg : ∀ p, Good (packets p))
    (hf : Fields packets) : StrongTests := by
  intro V _ _ s hd O hp hh hs
  obtain ⟨f,hf,⟨hr⟩⟩ := hf V s hd O hp hh hs
  exact ⟨f,hf,fun c hc hb => good_strong hg hr hc hb⟩
end
end Kuramoto.Near.Central.Certificate
