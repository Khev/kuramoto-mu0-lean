import Kuramoto.P3.GraphWeight

/-! The canonical orthonormal splitting on a finite partition. Vectors use
the ambient physical Euclidean metric. No spectral decomposition is needed. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3.ComponentChart
variable {V J : Type} [Fintype V] [Fintype J] [Nonempty V] [DecidableEq J]
    (label : V → J)

def fiber (j : J) := univ.filter fun i => label i=j
noncomputable def size (j : J) : ℝ := (fiber label j).card

def rigid : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | (∑ i, x i)=0 ∧ ∀ i j, label i=label j → x i=x j}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by simp [PiLp.add_apply,sum_add_distrib,hx,hy],
      fun i j h => congrArg₂ (·+·) (hx' i j h) (hy' i j h)⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨by simp [PiLp.smul_apply,smul_eq_mul,← mul_sum,hx],
      fun i j h => congrArg (c*·) (hx' i j h)⟩

def stiff : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∀ j, ∑ i ∈ fiber label j, x i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp [sum_add_distrib,hx j,hy j]
  smul_mem' := by intro c x hx j; simp [PiLp.smul_apply,smul_eq_mul,← mul_sum,hx j]

lemma size_pos (surj : Function.Surjective label) (k : J) : 0 < size label k := by
  obtain ⟨i,hi⟩ := surj k
  unfold size
  exact_mod_cast (Finset.card_pos.mpr (⟨i,by simp [fiber,hi]⟩ : (fiber label k).Nonempty))

lemma sum_indicator (k : J) (a : ℝ) :
    (∑ i, if label i=k then a else 0)=size label k*a := by
  rw [←sum_filter]; simp [size,fiber]
lemma sum_weighted (k : J) (f : V → ℝ) :
    (∑ i, (if label i=k then (size label k)⁻¹ else 0)*f i)=
      (size label k)⁻¹*(∑ i ∈ fiber label k, f i) := by
  rw [mul_sum]
  simp [fiber,sum_filter,ite_mul]

noncomputable def crow (surj : Function.Surjective label) (k : J) : rigid label :=
  ⟨WithLp.toLp 2 (fun i => (if label i=k then (size label k)⁻¹ else 0)-(Fintype.card V : ℝ)⁻¹), by
    constructor
    · simp only [PiLp.toLp_apply,sum_sub_distrib,sum_indicator,sum_const,card_univ,nsmul_eq_mul]
      rw [mul_inv_cancel₀ (size_pos label surj k).ne',mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
      ring
    · intro i j h; simp [h]⟩

noncomputable def wrow (i : V) : stiff label := by
  classical
  refine ⟨WithLp.toLp 2 (fun j => (if i=j then 1 else 0)-
    (if label j=label i then (size label (label i))⁻¹ else 0)),?_⟩
  intro k
  simp only [PiLp.toLp_apply,sum_sub_distrib]
  by_cases h : label i=k
  · subst k
    have hi : i ∈ fiber label (label i) := by simp [fiber]
    have hh : size label (label i) ≠ 0 := by
      unfold size
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨i,hi⟩)
    rw [sum_ite_eq,if_pos hi]
    have he (j) (hj : j ∈ fiber label (label i)) : label j=label i := (mem_filter.mp hj).2
    rw [sum_congr rfl (fun j hj => if_pos (he j hj))]
    simp only [sum_const,nsmul_eq_mul]
    change 1-size label (label i)*(size label (label i))⁻¹=0
    rw [mul_inv_cancel₀ hh,sub_self]
  · have hh : i ∉ fiber label k := by simp [fiber,h]
    rw [sum_ite_eq,if_neg hh]
    have hz : (∑ j ∈ fiber label k, if label j=label i then (size label (label i))⁻¹ else 0)=0 :=
      sum_eq_zero (fun j hj => if_neg (by have := (mem_filter.mp hj).2; grind))
    simp [hz]

lemma c_eval (surj : Function.Surjective label) (k : J) (x : rigid label) (i : V) (hi : label i=k) :
    inner ℝ (crow label surj k) x = (x.val : EuclideanSpace ℝ V) i := by
  change inner ℝ (crow label surj k).val x.val=_
  rw [PiLp.inner_apply]
  simp only [crow,PiLp.toLp_apply,RCLike.inner_apply,conj_trivial]
  have he : (∑ j ∈ fiber label k, x.val j)=size label k*x.val i := by
    rw [sum_congr rfl (fun j hj => x.property.2 j i ((mem_filter.mp hj).2.trans hi.symm))]
    simp [size]
  simp_rw [mul_sub,mul_comm (x.val _) (ite _ _ _),mul_comm (x.val _) ((Fintype.card V : ℝ)⁻¹)]
  rw [sum_sub_distrib,sum_weighted,← mul_sum,x.property.1,he,← mul_assoc,
      inv_mul_cancel₀ (size_pos label surj k).ne']
  ring

lemma w_eval (i : V) (z : stiff label) : inner ℝ (wrow label i) z=z.val i := by
  classical
  change inner ℝ (wrow label i).val z.val=_
  rw [PiLp.inner_apply]
  simp only [wrow,PiLp.toLp_apply,RCLike.inner_apply,conj_trivial]
  simp_rw [mul_sub,mul_comm (z.val _) (ite _ _ _)]
  rw [sum_sub_distrib,sum_weighted,z.property]
  simp [ite_mul]

lemma c_eval_self (surj : Function.Surjective label) (i : V) (x : rigid label) :
    inner ℝ (crow label surj (label i)) x=x.val i := c_eval label surj _ _ _ rfl

lemma c_gram (surj : Function.Surjective label) (i j : J) :
    inner ℝ (crow label surj i) (crow label surj j)=
      (if i=j then (size label i)⁻¹ else 0)-(Fintype.card V : ℝ)⁻¹ := by
  obtain ⟨v,hv⟩ := surj i
  rw [c_eval label surj i _ v hv]
  by_cases h : i=j <;> simp [crow,hv,h]

lemma w_gram (i j : V) [DecidableEq V] :
    inner ℝ (wrow label i) (wrow label j) =
    (if j=i then 1 else 0)-(if label i=label j then (size label (label j))⁻¹ else 0) := by
  rw [w_eval]; by_cases h : j=i <;> simp [wrow,h]

lemma c_norm (surj : Function.Surjective label) (j : J) : ‖crow label surj j‖ ≤ 1 := by
  have h := c_gram label surj j j
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  have h1 : 1 ≤ size label j := by
    have hn := size_pos label surj j
    unfold size at *; exact_mod_cast (Nat.succ_le_of_lt (show 0 < (fiber label j).card by exact_mod_cast hn))
  have hn := inv_le_one_of_one_le₀ h1
  apply le_of_sq_le_sq _ zero_le_one
  nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)]

lemma w_norm (i : V) : ‖wrow label i‖ ≤ 1 := by
  classical
  have h := w_gram label i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl,if_pos rfl] at h
  apply le_of_sq_le_sq _ zero_le_one
  nlinarith [show 0 ≤ (size label (label i))⁻¹ by unfold size; positivity]

lemma reconstruct (surj : Function.Surjective label) (p θ : V → ℝ) (i j : V) :
    let C := fun v => crow label surj (label v)
    let W := wrow label
    phaseInChart p C W (projectShift C p θ) (projectShift W p θ) i-
      phaseInChart p C W (projectShift C p θ) (projectShift W p θ) j=θ i-θ j := by
  classical
  dsimp only [phaseInChart,projectShift]
  simp only [inner_sum,real_inner_smul_right,c_gram,w_gram]
  have h (i : V) :
      (∑ a, (θ a-p a)*((if label i=label a then (size label (label i))⁻¹ else 0)-(Fintype.card V : ℝ)⁻¹))+
      (∑ a, (θ a-p a)*((if a=i then 1 else 0)-(if label i=label a then (size label (label a))⁻¹ else 0))) =
      θ i-p i-∑ a, (θ a-p a)*(Fintype.card V : ℝ)⁻¹ := by
    rw [← sum_add_distrib]
    calc _ = ∑ a, ((if a=i then θ a-p a else 0)-(θ a-p a)*(Fintype.card V : ℝ)⁻¹) := by
                apply sum_congr rfl
                intro a _
                split_ifs <;> simp_all <;> ring
         _ = _ := by rw [sum_sub_distrib]; simp
  linarith only [h i,h j]

end Kuramoto.P3.ComponentChart
