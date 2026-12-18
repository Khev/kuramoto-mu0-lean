import Kuramoto.P3.FlowVariation
open Set Filter
open scoped Topology
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Differentiability in the initial phase for every real time. -/
theorem flow_space_differentiable (t : ℝ) : Differentiable ℝ (fun x => flow G x t) := by
  let r := variationRadius V
  have hr : 0 < r := by dsimp [r,variationRadius]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/r)
  have hn' : (0:ℝ)<n := (div_nonneg (abs_nonneg _) hr.le).trans_lt hn
  let d := t/(n:ℝ)
  have hd : |d| < r := by
    rw [abs_div,abs_of_pos hn']; exact (div_lt_iff₀ hn').2 (by linarith only [(div_lt_iff₀ hr).1 hn])
  have hdiff : Differentiable ℝ (fun x => flow G x d) :=
    fun x => (((local_flow_variation G x).choose_spec.2 d (abs_lt.mp hd)).1).differentiableAt
  have h (m : ℕ) : Differentiable ℝ (fun x => flow G x ((m:ℝ)*d)) := by
    induction m with
    | zero => simpa [flow_zero] using (differentiable_id : Differentiable ℝ (id : (V → ℝ) → _))
    | succ m ih =>
      have he : (↑(m+1:ℕ):ℝ)*d=d+(m:ℝ)*d := by push_cast; ring
      simpa only [he,flow_add,Function.comp_def] using hdiff.comp ih
  have he : (n:ℝ)*d=t := by dsimp [d]; field_simp
  simpa only [he] using h n

noncomputable def spaceDerivative (θ : V → ℝ) (t : ℝ) := fderiv ℝ (fun x => flow G x t) θ

lemma spaceDerivative_add (θ : V → ℝ) (s t : ℝ) : spaceDerivative G θ (t+s)=
    (spaceDerivative G (flow G θ s) t).comp (spaceDerivative G θ s) := by
  have hd := ((flow_space_differentiable G t (flow G θ s)).hasFDerivAt.comp θ
    (flow_space_differentiable G s θ).hasFDerivAt).fderiv
  simpa only [spaceDerivative,Function.comp_def,← flow_add] using hd

/-- The spatial derivative of the actual time map solves the variational
equation at every time. No derivative of a flow in the initial state is a premise. -/
theorem spaceDerivative_hasDerivAt (θ : V → ℝ) (t : ℝ) :
    HasDerivAt (spaceDerivative G θ)
      ((fieldLinearization G (flow G θ t)).comp (spaceDerivative G θ t)) t := by
  obtain ⟨A,h0,hA⟩ := local_flow_variation G (flow G θ t)
  have hr : 0 < variationRadius V := by unfold variationRadius; positivity
  have hD := (hA 0 ⟨by linarith,hr⟩).2
  rw [flow_zero,h0,ContinuousLinearMap.comp_id] at hD
  let L := (ContinuousLinearMap.compL ℝ (V → ℝ) (V → ℝ) (V → ℝ)).flip (spaceDerivative G θ t)
  have htime : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id t).sub_const t
  have ha' : HasDerivAt (fun u => L (A (u-t))) (L (fieldLinearization G (flow G θ t))) t := by
    have hbase : HasDerivAt (fun u => L (A u)) (L (fieldLinearization G (flow G θ t))) (t-t) := by
      rw [sub_self]; exact L.hasFDerivAt.comp_hasDerivAt 0 hD
    simpa only [one_smul,Function.comp_def] using hbase.scomp (h := fun u : ℝ => u-t) t htime
  apply ha'.congr_of_eventuallyEq
  have ht : (fun u : ℝ => u-t) t ∈ Ioo (-(variationRadius V)) (variationRadius V) := by simp [hr]
  filter_upwards [htime.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with u hu
  have ha0 := (hA (u-t) hu).1.fderiv
  calc
    spaceDerivative G θ u = spaceDerivative G θ ((u-t)+t) := by rw [sub_add_cancel]
    _ = _ := spaceDerivative_add G θ t (u-t)
    _ = L (A (u-t)) := by change (fderiv ℝ _ _).comp _=_; rw [ha0]; rfl

lemma spaceDerivative_injective (θ : V → ℝ) (t : ℝ) : Function.Injective (spaceDerivative G θ t) := by
  have h := spaceDerivative_add G θ t (-t)
  simp [spaceDerivative,flow_zero] at h
  intro a b he
  have he' := congrArg (spaceDerivative G (flow G θ t) (-t)) he
  change ((spaceDerivative G (flow G θ t) (-t)).comp (spaceDerivative G θ t)) a=
    ((spaceDerivative G (flow G θ t) (-t)).comp (spaceDerivative G θ t)) b at he'
  have hid : (ContinuousLinearMap.id ℝ (V → ℝ))=(spaceDerivative G (flow G θ t) (-t)).comp (spaceDerivative G θ t) := by
    convert h using 1 <;> simp [spaceDerivative]
  rwa [← hid] at he'

#print axioms spaceDerivative_hasDerivAt
end Kuramoto.P3
