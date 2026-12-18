import Kuramoto.P3.AsmKLCompact
import Kuramoto.P3.Dependence
import Kuramoto.P3.Assembly

/-! PROVED: convergence of the actual real-lift Kuramoto flow from exactly
`Lojasiewicz1963`. No bounded-lift or convergence assumption is made. -/
open Filter Set Metric Finset
open scoped Topology
set_option maxHeartbeats 1000000
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma asm_field_coord_le_speed (p : V → ℝ) (u : V) :
    |field G p u| ≤ asmSpeed G p := by
  apply (sq_le_sq₀ (abs_nonneg _) (asmSpeed_nonneg G p)).mp
  rw [sq_abs,asmSpeed_sq]
  exact single_le_sum (fun v _ => sq_nonneg (field G p v)) (mem_univ u)

/-- A convergent actual trajectory has an equilibrium endpoint, by the flow
law and continuity of every fixed-time map. -/
lemma asm_equilibrium_of_tendsto {θ p : V → ℝ}
    (hlim : Tendsto (flow G θ) atTop (𝓝 p)) : IsEquilibrium G p := by
  have hfixed (s : ℝ) : flow G p s = p := by
    have h1 := (flow_time_continuous G s).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun t => flow G θ (t+s)) atTop (𝓝 p) :=
      hlim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have heq : (fun t => flow G (flow G θ t) s) = (fun t => flow G θ (t+s)) := by
      funext t
      rw [add_comm t s,flow_add]
    change Tendsto (fun t => flow G (flow G θ t) s) atTop (𝓝 (flow G p s)) at h1
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hd := flow_hasDerivAt G p 0
  have heq : flow G p = fun _ => p := funext hfixed
  rw [heq] at hd
  have hz : field G p = 0 := hd.unique (hasDerivAt_const 0 p)
  intro u
  exact congrFun hz u

/-- A vanishing scalar tail budget controls distances and gives convergence.
This is a metric completeness statement, independent of Łojasiewicz. -/
lemma asm_converges_of_tail_budget {γ : ℝ → V → ℝ} {H : ℝ → ℝ} {T : ℝ}
    (hH : Tendsto H atTop (𝓝 0))
    (hbound : ∀ s t, T ≤ s → s ≤ t → dist (γ t) (γ s) ≤ H s) :
    ∃ p, Tendsto γ atTop (𝓝 p) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hH).2 ε hε)
  refine ⟨γ '' Ici (max T N),?_,?_⟩
  · change γ ⁻¹' (γ '' Ici (max T N)) ∈ atTop
    exact Filter.mem_of_superset (Ici_mem_atTop (max T N)) (fun t ht => ⟨t,ht,rfl⟩)
  · rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩
    have hsT := (le_max_left T N).trans hs
    have htT := (le_max_left T N).trans ht
    have hsN := (le_max_right T N).trans hs
    have htN := (le_max_right T N).trans ht
    rcases le_total s t with hst | hts
    · rw [dist_comm]
      exact (hbound s t hsT hst).trans_lt (hN s hsN)
    · exact (hbound t s htT hts).trans_lt (hN t htN)

/-- Łojasiewicz's power supplies a scalar finite-length budget. -/
lemma asm_kl_tail_budget (θ : V → ℝ) {L c α T : ℝ}
    (hc : 0 < c) (ha : 0 < α) (ha1 : α < 1)
    (hpos : ∀ t, 0 < potential G (flow G θ t)-L)
    (hlim : Tendsto (fun t => potential G (flow G θ t)-L) atTop (𝓝 0))
    (hKL : ∀ t, T ≤ t →
      c*(potential G (flow G θ t)-L)^α ≤ asmSpeed G (flow G θ t)) :
    ∃ H : ℝ → ℝ, Tendsto H atTop (𝓝 0) ∧
      ∀ s t, T ≤ s → s ≤ t → dist (flow G θ t) (flow G θ s) ≤ H s := by
  let E : ℝ → ℝ := fun t => potential G (flow G θ t)-L
  let S : ℝ → ℝ := fun t => asmSpeed G (flow G θ t)
  let H : ℝ → ℝ := fun t => (E t)^(1-α)/(c*(1-α))
  let D : ℝ → ℝ := fun t => -(S t)^2/(c*(E t)^α)
  have h1a : 0 < 1-α := sub_pos.mpr ha1
  have hH (t : ℝ) : HasDerivAt H (D t) t := by
    have hE : HasDerivAt E (-(S t)^2) t := by
      simpa only [E,S,asmSpeed_sq] using (flow_energy_hasDerivAt G θ t).sub_const L
    have hd := (hE.rpow_const (p := 1-α) (Or.inl (ne_of_gt (hpos t)))).div_const (c*(1-α))
    convert hd using 1
    dsimp [D]
    rw [show 1-α-1 = -α by ring,Real.rpow_neg (hpos t).le]
    field_simp
    rfl
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have h := (hlim.rpow_const (p := 1-α) (Or.inr h1a.le)).div_const (c*(1-α))
    simpa only [H,E,Real.zero_rpow h1a.ne',zero_div] using h
  have hHnonneg (t : ℝ) : 0 ≤ H t :=
    div_nonneg (Real.rpow_nonneg (hpos t).le _) (mul_pos hc h1a).le
  have hspeed (t : ℝ) (ht : T ≤ t) : S t ≤ -D t := by
    have hden : 0 < c*(E t)^α := mul_pos hc (Real.rpow_pos_of_pos (hpos t) _)
    have hkl : c*(E t)^α ≤ S t := hKL t ht
    have hs : 0 ≤ S t := asmSpeed_nonneg G _
    dsimp [D]
    rw [neg_div,neg_neg]
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hkl)]
  have hcoord (u : V) (t : ℝ) (ht : T ≤ t) : |field G (flow G θ t) u| ≤ -D t :=
    (asm_field_coord_le_speed G _ u).trans (hspeed t ht)
  have hmono (u : V) :
      AntitoneOn (fun t => flow G θ t u+H t) (Ici T) ∧
      AntitoneOn (fun t => -flow G θ t u+H t) (Ici T) := by
    have hfc : Continuous (fun t => flow G θ t u) := continuous_iff_continuousAt.mpr
      fun t => ((hasDerivAt_pi.mp (flow_hasDerivAt G θ t)) u).continuousAt
    constructor
    · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) (hfc.add hHcont).continuousOn
        (fun t _ => (((hasDerivAt_pi.mp (flow_hasDerivAt G θ t)) u).add (hH t)).hasDerivWithinAt)
      intro t ht
      have ht' : T ≤ t := interior_subset ht
      linarith [(abs_le.mp (hcoord u t ht')).2]
    · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) (hfc.neg.add hHcont).continuousOn
        (fun t _ => ((((hasDerivAt_pi.mp (flow_hasDerivAt G θ t)) u).neg).add (hH t)).hasDerivWithinAt)
      intro t ht
      have ht' : T ≤ t := interior_subset ht
      linarith [(abs_le.mp (hcoord u t ht')).1]
  refine ⟨H,hHlim,?_⟩
  intro s t hs hst
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (hHnonneg s)).mpr
  intro u
  rw [Real.norm_eq_abs]
  have hp := (hmono u).1 hs (hs.trans hst) hst
  have hm := (hmono u).2 hs (hs.trans hst) hst
  change |flow G θ t u-flow G θ s u| ≤ H s
  exact abs_le.mpr ⟨by linarith [hHnonneg t],by linarith [hHnonneg t]⟩

/-- The missing convergence bridge is discharged from precisely the originally
named analytic gradient inequality. -/
theorem asm_convergence_of_lojasiewicz
    (lojasiewicz1963 : Lojasiewicz1963 G) : ConvergesToEquilibrium G := by
  intro θ
  let e : ℝ → ℝ := fun t => potential G (flow G θ t)
  have hb : BddBelow (range e) := ⟨0,by rintro _ ⟨t,rfl⟩; exact potential_nonneg G _⟩
  let L : ℝ := ⨅ t, e t
  have hL : ∀ t, L ≤ e t := ciInf_le hb
  have hlim : Tendsto e atTop (𝓝 L) := tendsto_atTop_ciInf (flow_energy_antitone G θ) hb
  by_cases hz : ∃ t, e t = L
  · obtain ⟨t,ht⟩ := hz
    have hmin : IsLocalMin e t := Filter.Eventually.of_forall fun s => by rw [ht]; exact hL s
    have hd : -∑ u, (field G (flow G θ t) u)^2 = 0 :=
      hmin.hasDerivAt_eq_zero (flow_energy_hasDerivAt G θ t)
    have heq : IsEquilibrium G (flow G θ t) := by
      apply (asmSpeed_zero_iff G _).mp
      unfold asmSpeed
      rw [show (∑ u, (field G (flow G θ t) u)^2) = 0 by linarith,Real.sqrt_zero]
    have hconst (s : ℝ) : flow G θ s = flow G θ t := by
      have hf := flow_equilibrium G heq (s-t)
      rw [← flow_add,sub_add_cancel] at hf
      exact hf
    refine ⟨flow G θ t,heq,?_⟩
    have hfuneq : flow G θ = fun _ => flow G θ t := funext hconst
    rw [hfuneq]
    exact tendsto_const_nhds
  · have hp : ∀ t, 0 < e t-L := by
      intro t
      have hn : e t ≠ L := fun h => hz ⟨t,h⟩
      exact sub_pos.mpr (lt_of_le_of_ne (hL t) hn.symm)
    have hzero : Tendsto (fun t => e t-L) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub_const L
    obtain ⟨c,hc,α,ha,ha1,ε,he,_,hKL⟩ := asm_global_kl G lojasiewicz1963 L
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 ε he)
    have hkl : ∀ t, T ≤ t → c*(e t-L)^α ≤ asmSpeed G (flow G θ t) := by
      intro t ht
      have hab : |e t-L| = e t-L := abs_of_pos (hp t)
      have h := hKL (flow G θ t)
        (by change 0 < |e t-L|; rw [hab]; exact hp t)
        (by change |e t-L| < ε; rw [hab]; exact hT t ht)
      change c*|e t-L|^α ≤ asmSpeed G (flow G θ t) at h
      rwa [hab] at h
    obtain ⟨H,hH,hbound⟩ := asm_kl_tail_budget G θ hc ha ha1 hp hzero hkl
    obtain ⟨p,hp⟩ := asm_converges_of_tail_budget hH hbound
    exact ⟨p,asm_equilibrium_of_tendsto G hp,hp⟩
end Kuramoto.P3
