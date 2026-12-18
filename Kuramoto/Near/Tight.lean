import Kuramoto.Near.Margin
import Kuramoto.Near.Rays
namespace Kuramoto.Near.Central
open Mu0 Finset Kuramoto.Near.Poly
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}

def tiny (p : Point) := decide (0 < p.d ∧ 100*|p.x| ≤ p.d ∧ 100*|p.y| ≤ p.d ∧ 100*|p.z| ≤ p.d)
lemma all_tiny : ∀ c ∈ cards, ∀ i, tiny (c.vs.get i) = true := by decide +kernel
def Small (x : Vec) := |x.1| ≤ 1/100 ∧ |x.2.1| ≤ 1/100 ∧ |x.2.2| ≤ 1/100

lemma vertices_small {c : Card} (hc : c ∈ cards) (i : Fin c.vs.length) : Small (c.pt i) := by
  have hv := all_tiny c hc i
  simp only [tiny,decide_eq_true_eq] at hv
  let p := c.vs.get i
  have hd : 0 < (p.d:ℝ) := by exact_mod_cast hv.1
  have aux (u : ℤ) (h : 100*|u| ≤ p.d) : |(u:ℝ)/p.d| ≤ 1/100 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have h' : 100*|(u:ℝ)| ≤ p.d := by exact_mod_cast h
    linarith
  exact ⟨aux p.x hv.2.1,aux p.y hv.2.2.1,aux p.z hv.2.2.2⟩

def Pinned (x : Vec) := |x.1| ≤ 1/10^6 ∧ |x.2.1| ≤ 1/10^6 ∧ |x.2.2| ≤ 1/10^6
lemma choose (x : Vec) (hn : ¬Pinned x) :
    ∃ q : Bill, q.eval 0 = 4/10^12 ∧ q.eval x ≤ 0 ∧
      ∀ y : Vec, Small y → -(5/10^8) ≤ q.eval y := by
  simp only [Pinned,abs_le] at hn
  by_cases h : x.1 < -(1/10^6)
  · refine ⟨⟨4/10^12,4/10^6,0,0⟩,?_,?_,?_⟩
    all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith
  by_cases h' : 1/10^6 < x.1
  · refine ⟨⟨4/10^12,-4/10^6,0,0⟩,?_,?_,?_⟩
    all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith
  by_cases k : x.2.1 < -(1/10^6)
  · refine ⟨⟨4/10^12,0,4/10^6,0⟩,?_,?_,?_⟩
    all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith
  by_cases k' : 1/10^6 < x.2.1
  · refine ⟨⟨4/10^12,0,-4/10^6,0⟩,?_,?_,?_⟩
    all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith
  by_cases l : x.2.2 < -(1/10^6)
  · refine ⟨⟨4/10^12,0,0,4/10^6⟩,?_,?_,?_⟩
    all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith
  have l' : 1/10^6 < x.2.2 := lt_of_not_ge fun hl =>
    hn ⟨⟨le_of_not_gt h,le_of_not_gt h'⟩,⟨le_of_not_gt k,le_of_not_gt k'⟩,le_of_not_gt l,hl⟩
  refine ⟨⟨4/10^12,0,0,-4/10^6⟩,?_,?_,?_⟩
  all_goals simp [Bill.eval,Small,abs_le] <;> intros <;> linarith

def Tight (O : OrderedSheets θ) := ∀ i, |O.X i-Ultra.base i| ≤ 1/10^5
lemma from_pin (O : OrderedSheets θ) (u : ℝ) (hu : 0 ≤ u) (ht : u ≤ 1/10^10)
    (h : Pinned (r O+u,v O-u,e O)) : Tight O := by
  have hw := O.mass_one
  rw [Fin.sum_univ_four] at hw
  have ha : |nominal - Ultra.x| ≤ 1/10^12 := by
    have h1 := Ultra.close 1
    norm_num [Ultra.base,Ultra.approx,Ultra.xt,abs_lt] at h1
    rw [abs_le]; unfold nominal; constructor <;> linarith
  rw [abs_le] at ha
  simp only [Pinned,r,v,e,abs_le] at h
  intro i
  fin_cases i <;> norm_num [Ultra.base,Ultra.z,abs_le] <;> constructor <;> linarith

lemma offset_tiny (hd : DegreeGE s mu0) (O : OrderedSheets s.θ) (hp : 0 < O.sheets.width)
    (hh : O.sheets.width ≤ 1/10^8) (hs : deviation O ≤ 61/10000) :
    let u := shift (S O.sheets) (opp s O) (reserve O.sheets)
    0 ≤ u ∧ u ≤ 1/10^10 := by
  obtain ⟨ho,ho'⟩ := opposite hd O hp (by linarith) hs
  have h := moments O.sheets
  have he := h.high
  rw [← O.sheets.width_sq] at he
  have hg := (cuts hd O hs).nonneg
  have hz := O.sheets.z_nonneg.trans h.low
  dsimp only [shift]
  constructor
  · positivity
  · linarith only [pow_le_pow_left₀ hp.le hh 2,he,ho',min_le_left
      (33/100*S O.sheets) (23/100*S O.sheets+165/100*reserve O.sheets)]
end
end Kuramoto.Near.Central
