import Kuramoto.P3.ComponentChart
import Kuramoto.P3.SquareWeight
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3.ComponentChart
variable {V I J : Type} [Fintype V] [Nonempty V] [Fintype J] [DecidableEq J]

lemma metric_zero_sum (label : V → J) (surj : Function.Surjective label) (t : J → ℝ)
    (ht : ∑ j, t j=0) :
    ‖∑ j, t j • crow label surj j‖^2=∑ j, (size label j)⁻¹*(t j)^2 := by
  rw [← real_inner_self_eq_norm_sq (∑ j, t j • crow label surj j), sum_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left (crow label surj i) _ (t i),inner_sum]
  simp_rw [fun j => real_inner_smul_right (crow label surj i) (crow label surj j) (t j)]
  simp only [c_gram,mul_sub,sum_sub_distrib,← sum_mul,ht,zero_mul,sub_zero]
  simp [mul_ite]; ring

lemma pair_dist (label : V → J) (surj : Function.Surjective label) (i j : J) (hne : i≠j) :
    ‖crow label surj i-crow label surj j‖^2=(size label i)⁻¹+(size label j)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq (crow label surj i-crow label surj j),inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [c_gram,ite_true,ite_false,if_pos rfl,if_neg hne,if_neg (Ne.symm hne)]; ring

lemma kernel_from_components {G : SimpleGraph V} [DecidableRel G.Adj] (p : V → ℝ)
    (label : V → J) (hconn : ∀ i j, label i=label j →
      Relation.ReflTransGen (fun u v => G.Adj u v ∧ Real.cos (p u-p v)=1) i j)
    (z : stiff label) (hz : ∀ i j, G.Adj i j → Real.cos (p i-p j)=1 →
      inner ℝ (wrow label i-wrow label j) z=0) : z=0 := by
  have hr {i j} (h : Relation.ReflTransGen (fun u v => G.Adj u v ∧ Real.cos (p u-p v)=1) i j) :
      z.val i=z.val j := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      apply ih.trans
      have hh := hz _ _ h.1 h.2
      rwa [inner_sub_left,w_eval,w_eval,sub_eq_zero] at hh
  apply Subtype.ext
  ext i
  have h0 := z.property (label i)
  change ∑ j ∈ fiber label (label i), z.val j=0 at h0
  have he (j) (hj : j ∈ fiber label (label i)) : z.val j=z.val i := hr (hconn j i (mem_filter.mp hj).2)
  rw [sum_congr rfl he] at h0
  simp only [sum_const,nsmul_eq_mul] at h0
  have hi : i ∈ fiber label (label i) := by simp [fiber]
  have hn : ((fiber label (label i)).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ⟨i,hi⟩
  exact (mul_eq_zero.mp h0).resolve_left hn

variable [Fintype I] [DecidableEq I]
variable (label : V → I ⊕ Bool) (surj : Function.Surjective label)
    (side : I → Bool) (count : I → ℕ)

noncomputable def pieces : SquarePieces I (rigid label) where
  positive := side
  count := count
  invSize k := (size label (.inl k))⁻¹
  invB := (size label (.inr false))⁻¹
  invD := (size label (.inr true))⁻¹
  row k := crow label surj (.inl k)
  rowB := crow label surj (.inr false)
  rowD := crow label surj (.inr true)

lemma piece_metric : (pieces label surj side count).massMetric := by
  intro u v t ht
  let w : I ⊕ Bool → ℝ := Sum.elim t (fun b => if b then v else u)
  have h : ∑ j, w j=0 := by simpa [w,Fintype.sum_sum_type,add_comm,add_assoc,add_left_comm] using ht
  have hh := metric_zero_sum label surj w h
  simpa [w,Fintype.sum_sum_type,pieces,add_assoc,add_comm,add_left_comm] using hh

lemma pieces_separate (x : rigid label)
    (hb : (pieces label surj side count).profile.beta x=0)
    (hy : ∀ i, (pieces label surj side count).profile.rel i x=0) : x=0 := by
  let B := crow label surj (.inr false)
  let D := crow label surj (.inr true)
  have hbe : inner ℝ B x=inner ℝ D x := by
    change inner ℝ ((2:ℝ)⁻¹ • (B-D)) x=0 at hb
    rw [real_inner_smul_left (B-D) x (2:ℝ)⁻¹,inner_sub_left] at hb; linarith
  have hA (k : I) : inner ℝ (crow label surj (.inl k)) x=inner ℝ B x := by
    have hh := hy k
    change inner ℝ (crow label surj (.inl k)-(2:ℝ)⁻¹ • (B+D)) x=0 at hh
    rw [inner_sub_left,real_inner_smul_left (B+D) x (2:ℝ)⁻¹,inner_add_left] at hh; linarith
  have hall (i : V) : x.val i=inner ℝ B x := by
    rw [← c_eval_self label surj i]
    rcases h : label i with k|b
    · exact hA k
    · cases b <;> first | rfl | exact hbe.symm
  have h0 := x.property.1
  change ∑ i, x.val i=0 at h0
  simp_rw [hall] at h0
  have hx0 : inner ℝ B x=0 := by simpa [Fintype.card_ne_zero] using h0
  apply Subtype.ext
  ext i
  exact (hall i).trans hx0

end Kuramoto.P3.ComponentChart
