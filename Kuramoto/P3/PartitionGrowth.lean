import Kuramoto.P3.SingularWeight

/-! PROVED. Keep the partition witness, the two-trajectory cone and the
finite-time weight in scope together. The existential density theorem alone
hides the orientation and the cone needed by the area formula. -/
open Set Finset
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ}
    (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

theorem partition_weight (hf : IsFlat G p) (hsq : IsSquare p)
    (hpart : PartitionData (D.label G) (D.side G) (D.edgeCount G) G p) :
    ∃ τ > (0:ℝ), ∃ s > (0:ℝ), ∃ ρ > (0:ℝ), D.LocalNetworkWeight G τ s ρ := by
  have data := data_from_partition _ _ _ G p hpart
  obtain ⟨τ,hτ,R,hR,hweight⟩ := square_network_weight G p _ _ _ hf hsq data
  let s := min τ 1
  have hs : 0 < s := lt_min hτ zero_lt_one
  obtain ⟨lam,hlam,hgap⟩ := stiff_gap (D.frame G) (graphFrame_stiff_pos G p _ _ hf hsq data.kernel)
  obtain ⟨R',hR',hcone⟩ := (D.frame G).trapped_slice_cone
    (graphFrame_rows G p _ _ data.rowC data.rowW) (graphFrame_square_rows G p _ _ hf hsq data.internal)
    hlam hs (min_le_right ..) hgap
  refine ⟨τ,hτ,s,hs,min R R',lt_min hR hR',?_,?_,?_⟩
  · intro θ t S hx hz hS hp
    exact hweight θ t S (hx.trans (min_le_left ..)) (hz.trans (min_le_left ..)) (hS.trans (min_le_left ..)) hp
  · intro n inst1 inst2 e θ t S A hx hz hS hp hj hA
    obtain ⟨d,hd,hgain⟩ := hweight θ t S (hx.trans (min_le_left ..)) (hz.trans (min_le_left ..)) (hS.trans (min_le_left ..)) hp
    have hdet := (D.frame G).sliceJac_hasDerivAt e _ _ S hA
    apply weighted_jacobian_deriv_nonneg hdet hd _ hj hgain
    apply add_pos_of_pos_of_nonneg (sub_pos.mpr hp)
    apply mul_nonneg hτ.le
    unfold EdgeFrame.reg; positivity
  · intro θ ψ T ht hb hi
    apply hcone _ _ _ _ T ht _ _ hi
    · intro t h; obtain ⟨h1,h2,h3,h4⟩ := hb t h
      exact ⟨h1.trans (min_le_right ..),h2.trans (min_le_right ..),h3.trans (min_le_right ..),h4.trans (min_le_right ..)⟩
    · intro t _; exact ⟨(D.chart_ode G θ t).1,(D.chart_ode G ψ t).1,(D.chart_ode G θ t).2,(D.chart_ode G ψ t).2⟩

theorem LocalNetworkWeight.volume_growth {τ s ρ : ℝ} (hw : D.LocalNetworkWeight G τ s ρ)
    (hτ : 0 < τ) (hs : 0 < s) (hr : 0 < ρ) : TrappedVolumeGrowth D G τ (ρ/2) := by
  intro n inst1 inst2 e θ a T ht hb hp
  let g := D.horizontal G θ
  let E := D.energyPath G τ (g a)
  let j := fun t => (D.sliceMatrix G e g a t).det
  let f := fun t => j t*(E t)^(-(3/4:ℝ))
  have hseg (t) (h : t ∈ Icc 0 T) (u) (hu : u ∈ Icc 0 t) := hb u ⟨hu.1,hu.2.trans h.2⟩
  have en (t) (h : t ∈ Icc 0 T) : potential G p < potential G (flow G (g a) t) :=
    hp.trans_le (flow_energy_antitone G (g a) h.2)
  have hweight (t) (h : t ∈ Icc 0 T) : 0 < j t ∧ 0 ≤ deriv f t :=
    hw.horizontal_growth D G hs.le hr e θ a h.1 (hseg t h) (en t h)
  have diff (t) (h : t ∈ Icc 0 T) : DifferentiableAt ℝ f t := by
    obtain ⟨S,hS,hSn,_⟩ := hw.horizontal_tangent D G hs.le hr e θ a h.1 (hseg t h)
    have hj := (D.frame G).sliceJac_hasDerivAt e _ _ S (D.sliceMatrix_ode G e g a
      (D.horizontal_derivative G θ a).differentiableAt t S hS)
    obtain ⟨d,hd,_⟩ := hw.pointwise (g a) t S ((hb t h).1.trans (by linarith))
      ((hb t h).2.trans (by linarith)) hSn (en t h)
    have hpos : 0 < E t := by
      apply add_pos_of_pos_of_nonneg (sub_pos.mpr (en t h))
      apply mul_nonneg hτ.le
      unfold EdgeFrame.reg; positivity
    exact (weighted_jacobian_hasDerivAt (α := (3/4:ℝ)) hj hd hpos).differentiableAt
  exact ⟨fun t h => (hweight t h).1,monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t h => (diff t h).continuousAt.continuousWithinAt)
    (fun t h => (diff t (interior_subset h)).differentiableWithinAt) (fun t h => (hweight t (interior_subset h)).2)⟩


omit [LinearOrder V] in
lemma rigid_nontrivial : Nontrivial (rigid (D.label G)) := by
  let d := directions (D.label G) (D.label_surj G) (D.side G) (D.edgeCount G)
  refine ⟨d.bdir,0,fun h => ?_⟩
  have hh := d.bb
  rw [h,map_zero] at hh
  exact zero_ne_one hh

lemma horizontal_sum (θ : V → ℝ) (a : rigid (D.label G)) :
    (∑ i, D.horizontal G θ a i)=∑ i,θ i := by
  simp only [horizontal,Pi.add_apply,liftRigid_apply,sum_add_distrib,a.property.1,add_zero]

lemma LocalNetworkWeight.projection_inj {τ s ρ : ℝ} (hw : D.LocalNetworkWeight G τ s ρ)
    (hs : 0 < s) (θ : V → ℝ) (T : ℝ) (ht : 0 ≤ T)
    {a b : rigid (D.label G)}
    (ha : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ a) t‖ ≤ ρ ∧
      ‖D.stiffPath G (D.horizontal G θ a) t‖ ≤ ρ)
    (hb : ∀ t ∈ Icc 0 T, ‖D.rigidPath G (D.horizontal G θ b) t‖ ≤ ρ ∧
      ‖D.stiffPath G (D.horizontal G θ b) t‖ ≤ ρ)
    (he : D.rigidPath G (D.horizontal G θ a) T=D.rigidPath G (D.horizontal G θ b) T) : a=b := by
  let g := D.horizontal G θ
  have hcone := hw.trapped (g a) (g b) T ht
    (fun t h => ⟨(ha t h).1,(hb t h).1,(ha t h).2,(hb t h).2⟩)
    (by simp only [g,(D.horizontal_start G θ a).2,(D.horizontal_start G θ b).2,sub_self,norm_zero]
        positivity)
  have he' : D.rigidPath G (g a) T=D.rigidPath G (g b) T := he
  rw [he',sub_self,norm_zero,mul_zero] at hcone
  have hz := sub_eq_zero.mp (norm_le_zero_iff.mp hcone)
  have hEq : flow G (g a) T=flow G (g b) T := by
    apply sub_eq_zero.mp
    apply D.kernel_proj G
    · rw [show flow G (g a) T-flow G (g b) T=
        (flow G (g a) T-p)-(flow G (g b) T-p) by abel,map_sub,sub_eq_zero]
      simpa only [rigidPath,projectShift_eq] using he'
    · rw [show flow G (g a) T-flow G (g b) T=
        (flow G (g a) T-p)-(flow G (g b) T-p) by abel,map_sub,sub_eq_zero]
      simpa only [stiffPath,projectShift_eq] using hz
    · simp only [Pi.sub_apply,sum_sub_distrib,flow_sum_eq_initial,g,horizontal_sum,sub_self]
  have hinit : g a=g b := (flow_time_bijective G T).1 hEq
  have hrig := congrArg (fun ψ => D.rigidPath G ψ 0) hinit
  simpa only [g,(D.horizontal_start G θ a).1,(D.horizontal_start G θ b).1,add_right_inj] using hrig

end Kuramoto.P3.CornerColor
