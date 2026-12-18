import Kuramoto.Near.W5
import Kuramoto.Mu0.Assembly
/-! PROVED conditional assembly. Every remaining premise is an explicit
    finite-law proposition. The rational constants are those of route.rows
    for W14 + U106. The W5 premise has been discharged. -/
namespace Kuramoto.Near
open Mu0
noncomputable section
def nominal : ℝ := 2/(7+650569166944799/10^15)
def deviation {V : Type} [Fintype V] {θ : V → ℝ} (O : OrderedSheets θ) :=
  max |O.X 1-nominal| (max |O.X 2-nominal| |O.X 3-nominal|)

def U1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.radianSq → O.sheets.radianSq ≤ (1/500000:ℝ)^2 → False
def M1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 1/10^8 ≤ O.sheets.width → O.sheets.width ≤ 101/10000 →
      deviation O ≤ 61/10000 → False
def E3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      6/1000 ≤ deviation O → False

theorem near_assembly (u : U1) (c : M1) (e : E3) : NearExclusion := by
  intro V _ _ s hd O hp hh
  rcases le_total O.sheets.width (1/10^8) with ht|ht
  · have hr := O.sheets.radianSq_bounds
    rw [← O.sheets.width_sq] at hr
    apply u V s hd O ((pow_pos hp 2).trans_le hr.1)
    apply hr.2.trans
    rw [← mul_pow]
    have hpi : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hpi.le hp.le]
  rcases le_total (deviation O) (61/10000) with hs|hs
  · exact c V s hd O ht hh hs
  · exact e V s hd O hp hh (by linarith)

def Zone (j : Fin 4) (lo hi a b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ), (∀ i, O.X i ≤ O.X j) →
      lo ≤ O.sheets.width → O.sheets.width ≤ hi → a ≤ O.X j → O.X j ≤ b → False

def Width : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, 101/10000 ≤ O.sheets.width → O.sheets.width ≤ 53/500 →
      ∀ i, O.X i ≤ 37/100

lemma Zone.mass {j : Fin 4} {l h a b c : ℝ} (x : Zone j l h a b) (y : Zone j l h b c) :
    Zone j l h a c := by
  intro V _ _ s hd O hm hl hh ha hc
  rcases le_total (O.X j) b with hb | hb
  · exact x V s hd O hm hl hh ha hb
  · exact y V s hd O hm hl hh hb hc

lemma Zone.width {j : Fin 4} {l h t a b : ℝ} (x : Zone j l t a b) (y : Zone j t h a b) :
    Zone j l h a b := by
  intro V _ _ s hd O hm hl hh ha hb
  rcases le_total O.sheets.width t with ht | ht
  · exact x V s hd O hm hl ht ha hb
  · exact y V s hd O hm ht hh ha hb

lemma Zone.weaken {j : Fin 4} {l h a b l' h' a' b' : ℝ} (x : Zone j l h a b)
    (hl : l ≤ l') (hh : h' ≤ h) (ha : a ≤ a') (hb : b' ≤ b) : Zone j l' h' a' b' := by
  intro V _ _ s hd O hm h1 h2 h3 h4
  exact x V s hd O hm (hl.trans h1) (h2.trans hh) (ha.trans h3) (h4.trans hb)

lemma first (j : Fin 4) : Zone j (101/10000) (53/500) (1/4) (26142/100000) := by
  intro V _ _ s hd O hm ha hb _ hm'
  obtain ⟨i,hi⟩ := W5 hd O (by linarith) hb
  exact hi.not_ge ((hm i).trans hm')

lemma quarter {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} (O : OrderedSheets θ)
    {j : Fin 4} (h : ∀ i, O.X i ≤ O.X j) : 1/4 ≤ O.X j := by
  have he := O.mass_one
  rw [Fin.sum_univ_four] at he
  linarith [h 0,h 1,h 2,h 3]
end
end Kuramoto.Near
