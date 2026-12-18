import Kuramoto.P3.ActualJacobian

/-! Horizontal affine slices in the physical chart. The start may be anywhere
in phase space and the rigid parameter is in the mean-zero metric. -/
open Finset Set Filter
open scoped RealInnerProductSpace Topology
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def liftRigid : rigid (D.label G) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi (fun i => innerSL ℝ (D.cRow G i))
lemma liftRigid_apply (a : rigid (D.label G)) (i : V) : D.liftRigid G a i=a.val i :=
  c_eval_self _ _ _ _
lemma project_lift (a : rigid (D.label G)) : rowProjection (D.cRow G) (D.liftRigid G a)=a := by
  apply ext_inner_right ℝ; intro v
  rw [rowProjection_apply,sum_inner]
  simp only [real_inner_smul_left,liftRigid_apply,cRow,c_eval_self]
  change _=inner ℝ a.val v.val
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]

lemma stiff_lift (a : rigid (D.label G)) : rowProjection (D.wRow G) (D.liftRigid G a)=0 := by
  apply ext_inner_right ℝ; intro v
  rw [rowProjection_apply,sum_inner,inner_zero_left]
  simp only [real_inner_smul_left,liftRigid_apply,wRow,w_eval]
  let f := fun i => a.val i*v.val i
  have he : ∑ i,f i=∑ k,∑ i ∈ fiber (D.label G) k,f i := by
    symm; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  change ∑ i,f i=0; rw [he]; apply sum_eq_zero; intro k _
  obtain ⟨j,hj⟩ := D.label_surj G k
  calc
    ∑ i ∈ fiber (D.label G) k,f i=∑ i ∈ fiber (D.label G) k,a.val j*v.val i := by
      apply sum_congr rfl; intro i hi
      rw [show f i=a.val i*v.val i from rfl,a.property.2 i j ((mem_filter.mp hi).2.trans hj.symm)]
    _ = 0 := by rw [← mul_sum,v.property,mul_zero]

noncomputable def horizontal (θ : V → ℝ) (a : rigid (D.label G)) := θ+D.liftRigid G a
lemma horizontal_derivative (θ : V → ℝ) (a : rigid (D.label G)) :
    HasFDerivAt (D.horizontal G θ) (D.liftRigid G) a := (D.liftRigid G).hasFDerivAt.const_add θ

lemma horizontal_start (θ : V → ℝ) (a : rigid (D.label G)) :
    D.rigidPath G (D.horizontal G θ a) 0=D.rigidPath G θ 0+a ∧
    D.stiffPath G (D.horizontal G θ a) 0=D.stiffPath G θ 0 := by
  have he : θ+D.liftRigid G a-p=(θ-p)+D.liftRigid G a := by abel
  simp only [horizontal,rigidPath,stiffPath,flow_zero,projectShift_eq,he,map_add,D.project_lift,D.stiff_lift,add_zero,and_self]

lemma kernel_proj {v : V → ℝ} (hc : rowProjection (D.cRow G) v=0) (hw : rowProjection (D.wRow G) v=0)
    (hm : ∑ i,v i=0) : v=0 := by
  have h (i j : V) := reconstruct (D.label G) (D.label_surj G) (0 : V → ℝ) v i j
  have h1 : projectShift (D.cRow G) 0 v=0 := by simpa [projectShift_eq] using hc
  have h2 : projectShift (D.wRow G) 0 v=0 := by simpa [projectShift_eq] using hw
  have h3 (i j : V) : v i=v j := by
    have hh := h i j
    change phaseInChart 0 (D.cRow G) (D.wRow G) (projectShift (D.cRow G) 0 v) (projectShift (D.wRow G) 0 v) i-
      phaseInChart 0 (D.cRow G) (D.wRow G) (projectShift (D.cRow G) 0 v) (projectShift (D.wRow G) 0 v) j=v i-v j at hh
    simpa [h1,h2,phaseInChart,eq_comm,sub_eq_zero] using hh
  funext i
  have hh := sum_congr (s₁ := (univ : Finset V)) rfl (fun j _ => h3 j i)
  rw [hm,sum_const,card_univ,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

lemma variation_mean (θ v : V → ℝ) (t : ℝ) : (∑ i,spaceDerivative G θ t v i)=∑ i,v i := by
  let L : (V → ℝ) →L[ℝ] ℝ := ∑ i,ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i
  have hL (z : V → ℝ) : L z=∑ i,z i := by simp [L]
  have hh := L.hasFDerivAt.comp θ (flow_space_differentiable G t θ).hasFDerivAt
  have he : (fun z => L (flow G z t))=L := by funext z; rw [hL,hL,flow_sum_eq_initial]
  have h' : HasFDerivAt L (L.comp (spaceDerivative G θ t)) θ := he ▸ hh
  have eq := congrArg (fun l : (V → ℝ) →L[ℝ] ℝ => l v) (h'.unique L.hasFDerivAt)
  simpa only [ContinuousLinearMap.comp_apply,hL] using eq

lemma derivative_of_cone {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → A} {g : X → B} {f' : X →L[ℝ] A} {g' : X →L[ℝ] B} {a : X} {s : ℝ}
    (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' a)
    (h : ∀ᶠ b in 𝓝 a, ‖g b-g a‖ ≤ s*‖f b-f a‖) (v : X) : ‖g' v‖ ≤ s*‖f' v‖ := by
  have hv : HasDerivAt (fun t : ℝ => a+t • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have h1 := (hg.comp_hasDerivAt_of_eq 0 hv (by simp)).tendsto_slope_zero.norm
  have h2 := (hf.comp_hasDerivAt_of_eq 0 hv (by simp)).tendsto_slope_zero.norm
  apply le_of_tendsto_of_tendsto h1 (tendsto_const_nhds.mul h2)
  have ht : Tendsto (fun t : ℝ => a+t • v) (𝓝[≠] 0) (𝓝 a) := by
    have hh : Tendsto (fun t : ℝ => a+t • v) (𝓝 0) (𝓝 a) := by simpa only [zero_smul,add_zero] using hv.continuousAt.tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with t ht
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,norm_smul]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left ht (norm_nonneg t⁻¹)
end Kuramoto.P3.CornerColor
