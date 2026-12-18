import Kuramoto.Mu0.Assembly
import Kuramoto.P3.Defs

/-! ms_lean Part B (CoS GO 2026-12-17). PROVED: the three region exclusions
need only zero torque and a PSD Hessian, so they exclude every flat, non-square,
non-sync equilibrium. Text below is copied from `Far.stOf`, `Mu0.Law` and
`Mu0.upper_bound` with the local-minimum hypothesis replaced by `P3.IsFlat`. -/
open Finset
namespace Kuramoto.Mu0
variable {V : Type} [Fintype V]

open Classical in
/-- The state data of a flat equilibrium (copy of `Far.stOf`). -/
noncomputable def stOfFlat (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (h : P3.IsFlat G θ) : Far.St V where
  θ := θ
  A := fun u v => if u = v then 1 else if G.Adj u v then 1 else 0
  symm := fun u v => by simp only [eq_comm, G.adj_comm]
  nonneg := fun u v => by split_ifs <;> norm_num
  le_one := fun u v => by split_ifs <;> norm_num
  torque := fun u => by
    refine Eq.trans ?_ (h.1 u)
    unfold field
    refine sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  hess := fun η => by
    have := h.2 η
    have e : ∑ u, ∑ v, (if u = v then (1 : ℝ) else if G.Adj u v then 1 else 0)
        * Real.cos (θ u - θ v) * (η u - η v) ^ 2 = 2 * hessForm G θ η := by
      unfold hessForm
      rw [← mul_assoc]
      norm_num
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [e]; linarith

lemma graph_degree_flat (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ)
    (hθ : P3.IsFlat G θ) (i : V) :
    degree (stOfFlat G θ hθ) i = ((G.degree i : ℝ)+1)/Fintype.card V := by
  classical
  unfold degree avg
  congr 1
  have he : ∀ j, (stOfFlat G θ hθ).A i j =
      (if i = j then (1:ℝ) else 0)+(if G.Adj i j then 1 else 0) := by
    intro j
    by_cases hij : i = j
    · subst j; simp [stOfFlat]
    · simp [stOfFlat, hij]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq]
  simp only [mem_univ, ite_true, sum_boole]
  rw [← G.card_neighborFinset_eq_degree i, G.neighborFinset_eq_filter]
  ring

/-- Exact finite-n surplus, including the loop of weight 1/n. -/
lemma graph_degree_surplus_flat [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : P3.IsFlat G θ) (i : V) :
    mu0 + (1-mu0)/(Fintype.card V : ℝ) ≤ degree (stOfFlat G θ hθ) i := by
  rw [graph_degree_flat]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : (G.minDegree : ℝ) ≤ G.degree i := by exact_mod_cast G.minDegree_le_degree i
  unfold ConnectivityGE at hG
  apply (le_div_iff₀ hn).mpr
  field_simp
  nlinarith

lemma graph_degree_gt_flat [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : P3.IsFlat G θ) (i : V) :
    mu0 < degree (stOfFlat G θ hθ) i := by
  have hs := graph_degree_surplus_flat G hG θ hθ i
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : 0 < (1-mu0)/(Fintype.card V : ℝ) := div_pos (by linarith [mu0_lt_one]) hn
  linarith

/-- Flat exclusion at mu0: a flat equilibrium that is not sync is a square (D4 = 0). -/
theorem flat_exclusion (near : NearExclusion) (middle : MiddleExclusion) (far : FarExclusion)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ConnectivityGE G mu0)
    (θ : V → ℝ) (hθ : P3.IsFlat G θ) (hns : ¬IsSync θ) : P3.IsSquare θ := by
  by_contra hzero
  change ¬ D4 θ = 0 at hzero
  apply hns
  by_cases hn : 2 ≤ Fintype.card V
  swap
  · intro u v
    have huv : u = v := (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim u v
    subst v
    exact ⟨0, by simp⟩
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exfalso
  have hD := P2.D4_bounds θ
  have hpos : 0 < D4 θ := lt_of_le_of_ne hD.1 (Ne.symm hzero)
  let s := stOfFlat G θ hθ
  have hd : DegreeGE s mu0 := fun i => (graph_degree_gt_flat G hG θ hθ i).le
  have hdm : DegreeGE s (6929077063695863/10^16 : ℝ) := fun i =>
    packet_floor_lt_mu0.le.trans (hd i)
  have hdu : DegreeGE s (6929/10000 : ℝ) := fun i =>
    far_floor_lt_mu0.le.trans (hd i)
  obtain ⟨O⟩ := orderedSheets_exists s.θ
  have hp : 0 < O.sheets.width := O.sheets.width_pos hpos
  by_cases hnear : O.sheets.width ≤ (101/10000 : ℝ)
  · exact (near V s hd O hp hnear).elim
  by_cases hmiddle : O.sheets.width ≤ (53/500 : ℝ)
  · exact (middle V s hdm O (le_of_lt (lt_of_not_ge hnear)) hmiddle).elim
  have hz : (53/500:ℝ)^2 ≤ O.sheets.z := by
    have he := O.sheets.width_sq
    have hw := O.sheets.width_nonneg
    nlinarith [lt_of_not_ge hmiddle]
  have hm := defect_mono hz O.sheets.z_le
  have he : D4 θ = 16*O.sheets.z-64*O.sheets.z^2 := by
    change 1-‖orderParam θ 4‖^2 = 16*((1-‖orderParam θ 4‖)/8)-64*((1-‖orderParam θ 4‖)/8)^2
    ring
  have hfar : (17/100:ℝ) ≤ D4 θ := by
    rw [he]
    nlinarith only [hm, middle_far_overlap]
  exact (far V s hdu hfar hD.2).elim

end Kuramoto.Mu0
