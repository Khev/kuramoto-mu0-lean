import Kuramoto.Mu0.Sheets
import Kuramoto.Mu0.Kernel
import Kuramoto.Mu0.Rotation

/-! PROVED, conditional on exactly three named region exclusions.
The hypotheses below are proof obligations, not axioms or checked certificates.
In particular no near/middle/far certificate payload is asserted by this file. -/
namespace Kuramoto.Mu0

/-- Joined near packets U1/M1/E3, including every mass and every finite law. -/
def NearExclusion : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ,
      0 < O.sheets.width → O.sheets.width ≤ (101/10000 : ℝ) → False

/-- Joined middle cover, including its mass ordering and all boundary ties. -/
def MiddleExclusion : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V),
    DegreeGE s (6929077063695863/10^16 : ℝ) →
    ∀ O : OrderedSheets s.θ,
      (101/10000 : ℝ) ≤ O.sheets.width → O.sheets.width ≤ (53/500 : ℝ) → False

/-- Joined 23 far bands. This interface uses no sheet frame at D4=1. -/
def FarExclusion : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V),
    DegreeGE s (6929/10000 : ℝ) → (17/100 : ℝ) ≤ D4 s.θ → D4 s.θ ≤ 1 → False

lemma defect_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1/8) :
    16*a-64*a^2 ≤ 16*b-64*b^2 := by
  have hfac : 0 ≤ 16-64*(b+a) := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hfac]

/-- The middle endpoint lies strictly above the first far endpoint. -/
lemma middle_far_overlap :
    (17/100 : ℝ) < 16*(53/500:ℝ)^2-64*(53/500:ℝ)^4 := by norm_num

variable {V : Type} [Fintype V]

/-- PROOF_MAP §1, modulo only the three explicit region exclusions.
The hypothesis is the actual local-minimum definition from Paper 1. -/
theorem upper_bound (near : NearExclusion) (middle : MiddleExclusion) (far : FarExclusion)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) :
    IsSync θ := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hzero : D4 θ = 0
  · exact P2.sync_of_D4_zero G half_lt_mu0 hG θ hθ hzero
  have hD := P2.D4_bounds θ
  have hpos : 0 < D4 θ := lt_of_le_of_ne hD.1 (Ne.symm hzero)
  let s := Far.stOf G θ hθ
  have hd : DegreeGE s mu0 := fun i => (graph_degree_gt G hG θ hθ i).le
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

/-- The equivalent rotation-slice form of the theorem. -/
theorem upper_bound_mod_rotation
    (near : NearExclusion) (middle : MiddleExclusion) (far : FarExclusion)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (a : V)
    (hθ : LocalMinModRotation G θ a) : IsSync θ :=
  upper_bound near middle far G hn hG θ ((localMinModRotation_iff G θ a).mp hθ)

/-- Include n=0 and n=1, where synchrony is immediate. -/
theorem forcesSync (near : NearExclusion) (middle : MiddleExclusion) (far : FarExclusion) :
    ForcesSync mu0 := by
  intro V _ G _ hG θ hθ
  by_cases hn : 2 ≤ Fintype.card V
  · exact upper_bound near middle far G hn hG θ hθ
  · intro u v
    have huv : u = v := (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim u v
    subst v
    exact ⟨0, by simp⟩

end Kuramoto.Mu0

namespace Kuramoto.Mu0
/-- Combine this upper bound with Paper 1's existing lower bound. -/
theorem critical_connectivity_eq
    (near : NearExclusion) (middle : MiddleExclusion) (far : FarExclusion) : muC = mu0 := by
  have hb : BddBelow {μ : ℝ | ForcesSync μ} := by
    refine ⟨mu0, ?_⟩
    intro μ hμ
    by_contra hn
    have hlt : μ < mu0 := lt_of_not_ge hn
    obtain ⟨V, _, G, _, θ, _, hconn, hst, hns⟩ :=
      exists_nonsync_graph qStar_spec.1.1 qStar_spec.1.2 qStar_spec.2 hlt 0
    exact hns (hμ V G hconn θ (hst.isLocalMin G))
  exact le_antisymm (csInf_le hb (forcesSync near middle far)) main_theorem
end Kuramoto.Mu0
