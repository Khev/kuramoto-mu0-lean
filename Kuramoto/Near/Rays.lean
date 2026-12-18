import Kuramoto.Near.Close
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}
def xt : ℝ := 1000000000000000/3825284583472399
def zt : ℝ := 825284583472399/3825284583472399
def base (j : Fin 4) := if j=0 then z else x
def approx (j : Fin 4) := if j=0 then zt else xt
def Center (O : OrderedSheets θ) := ∀ j, |O.X j-base j| ≤ 1/400

lemma base_eq : ∑ j, base j = 1 := by norm_num [Fin.sum_univ_four,base,z]; ring
lemma approx_eq : ∑ j, approx j = 1 := by norm_num [Fin.sum_univ_four,approx,zt,xt]
lemma close (j : Fin 4) : |base j-approx j| < 1/10^13 := by
  have h0 := qStar_spec.1.1
  obtain ⟨h1,h2⟩ := q_bounds
  unfold base approx
  split <;> simp only [z,x,xt,zt] <;> rw [abs_lt] <;> constructor <;> field_simp <;> linarith

lemma w_unique {u : ℝ} (hu : 0 < u)
    (he : (1-(1-qStar)^2/2)*u^2+2*(1-qStar^2)*u+2-2*(1+qStar)^2 = 0) : u = w := by
  have h0 := qStar_spec.1.1
  have h1 := qStar_spec.1.2
  have ha : 0 < 1-(1-qStar)^2/2 := by nlinarith
  have hb : 0 < 2*(1-qStar^2) := by nlinarith
  have hw := wp
  have hc : (1-(1-qStar)^2/2)*(u+w)+2*(1-qStar^2) ≠ 0 := by positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u-w)*((1-(1-qStar)^2/2)*(u+w)+2*(1-qStar^2)) = 0 from
    by linarith only [he,quadratic])).resolve_right hc

def Face (O : OrderedSheets θ) (p : Fin 4 → ℝ) (l h : ℝ) (tag : Fin 4 → Prop) :=
  ∃ (u : ℝ) (d : Fin 4 → ℝ), l ≤ u ∧ u ≤ h ∧ ∑ i, d i = 0 ∧
    (∀ i, O.X i = p i + u*d i) ∧
    (∀ i, tag i → |d i| ≤ 1) ∧ ∃ i, tag i ∧ (d i = 1 ∨ d i = -1)
def CentralDomain (O : OrderedSheets θ) :=
  (∀ j, O.X j = base j) ∨ Face O base 0 (1/400) (fun j => j ≠ 0)
def OuterDomain (O : OrderedSheets θ) :=
  Face O approx (2499999/10^9) (4/5) (fun _ => True)

lemma ray (O : OrderedSheets θ) (p : Fin 4 → ℝ) (hs : ∑ j, p j = 1)
    {l h : ℝ} (tag : Fin 4 → Prop) (j : Fin 4) (hj : tag j)
    (hm : ∀ i, tag i → |O.X i-p i| ≤ |O.X j-p j|)
    (hz : 0 < |O.X j-p j|) (hl : l ≤ |O.X j-p j|) (hh : |O.X j-p j| ≤ h) :
    Face O p l h tag := by
  let u := |O.X j-p j|
  refine ⟨u,fun i => (O.X i-p i)/u,hl,hh,?_,?_,?_,j,hj,?_⟩
  · rw [← sum_div,sum_sub_distrib,O.mass_one,hs]; simp
  · intro i; rw [mul_div_cancel₀ _ hz.ne']; ring
  · intro i hi; rw [abs_div,abs_of_pos hz,div_le_one hz]; exact hm i hi
  · apply abs_eq (by norm_num : (0:ℝ)≤1) |>.mp
    rw [abs_div,abs_of_pos hz]; exact div_self hz.ne'

lemma central_face (O : OrderedSheets θ) (h : Center O) : CentralDomain O := by
  let S : Finset (Fin 4) := {1,2,3}
  obtain ⟨j,hj,hm⟩ := S.exists_max_image (fun i => |O.X i-base i|) (by unfold S; decide)
  have ht : ∀ k, k ∈ S ↔ k ≠ 0 := by decide
  have he (i) (hi : i ≠ 0) := hm i ((ht i).mpr hi)
  rcases (abs_nonneg (O.X j-base j)).eq_or_lt with hz|hz
  · left
    have ha (i) (hi : i ≠ 0) : O.X i = base i := sub_eq_zero.mp
      (abs_eq_zero.mp (((he i hi).trans_eq hz.symm).antisymm (abs_nonneg _)))
    intro i; by_cases hi : i=0
    · subst i
      have hc := O.mass_one.trans base_eq.symm
      rw [Fin.sum_univ_four,Fin.sum_univ_four,ha 1 (by decide),ha 2 (by decide),ha 3 (by decide)] at hc
      linarith
    · exact ha i hi
  · right; exact ray O base base_eq _ j ((ht j).mp hj) he hz hz.le (h _)

lemma outer_face (O : OrderedSheets s.θ) (e : Input O) (h : ¬Center O) : OuterDomain O := by
  obtain ⟨j,_,hm⟩ := univ.exists_max_image (fun i => |O.X i-approx i|) univ_nonempty
  unfold Center at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hl : 2499999/10^9 ≤ |O.X j-approx j| := by
    have hu := abs_sub_le (O.X i) (approx i) (base i)
    rw [abs_sub_comm (approx i)] at hu
    linarith only [hi,hu,close i,hm i (mem_univ _)]
  have hh : |O.X j-approx j| ≤ 4/5 := by
    rw [abs_le]
    unfold approx; split <;> norm_num [zt,xt] <;> constructor <;> linarith [e.lower j,e.upper j]
  exact ray O approx approx_eq _ j trivial (fun k _ => hm k (mem_univ _)) (by linarith) hl hh

def Tests : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
  ∀ O : OrderedSheets s.θ, 0 < O.sheets.radianSq → O.sheets.radianSq ≤ (1/500000:ℝ)^2 →
    Input O → deviation O ≤ 61/10000 →
    (Center O → CentralDomain O → Central O) ∧ (¬Center O → OuterDomain O → ExteriorTests O)

theorem reduce (e : E3) (t : Tests) : U1 := by
  intro V _ _ s hd O hp hh
  have hi := input hd O hp hh
  by_cases hs : deviation O ≤ 61/10000
  · have hb := t V s hd O hp hh hi hs
    by_cases h : Center O
    · exact central_close hd O hp hh (hb.1 h (central_face O h))
    · exact exterior_close hd O hp hh (hb.2 h (outer_face O hi h))
  · have hl : 0 < O.sheets.width := by
      apply Real.sqrt_pos_of_pos; by_contra! h
      exact (not_le.mpr hp) (O.sheets.radianSq_bounds.2.trans
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
    have hu : O.sheets.width ≤ 101/10000 := by
      nlinarith [O.sheets.width_sq,O.sheets.radianSq_bounds.1]
    exact e V s hd O hl hu (by linarith)
end
end Kuramoto.Near.Ultra
