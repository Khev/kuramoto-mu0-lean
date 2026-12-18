import Kuramoto.Near.U1GlobalBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

lemma phase_delta (i j : Fin 4) (u v : ℝ) :
    phaseS i u j v=Real.sin (Star.delta (j-i)+v-u) ∧
    phaseC i u j v=Real.cos (Star.delta (j-i)+v-u) := by
  have he := relative_phase i j false u v
  simp only [orient,starIndex,Bool.false_eq_true,ite_false,one_mul] at he
  exact ⟨he.1.trans (relative_delta (j-i) u v).1,he.2.trans (relative_delta (j-i) u v).2⟩

def recipeKernel (V r t : ℝ) (i : Fin 4) (u : ℝ) (j : Fin 4) (v : ℝ) :=
  let q := completedRecipe V r t i u
  let p := completedRecipe V r t j v
  q.β+p.β+(q.τ-p.τ)*phaseS i u j v+norm2 (fun k => q.v k-p.v k)*phaseC i u j v

def partnerDelta (V r t : ℝ) (j : Fin 4) (v : ℝ) :=
  fun k => (completedRecipe V r t j v).v k-reference (a+V) (b-V) j k
def referenceDelta (V : ℝ) (i : Fin 4) (u : ℝ) (j : Fin 4) :=
  fun k => (outerRecipe V i u).v k-reference (a+V) (b-V) j k

lemma outer_partner_form {V r t u v : ℝ} (i j : Fin 4) (hu : ¬|u| ≤ 60/500000) :
    recipeKernel V r t i u j v =
      Star.partnerKernel (outerRecipe V i u).β (outerRecipe V i u).τ
        (completedRecipe V r t j v).β (completedRecipe V r t j v).τ
        (norm2 (referenceDelta V i u j))
        (dot2 (referenceDelta V i u j) (partnerDelta V r t j v))
        (norm2 (partnerDelta V r t j v)) (Star.delta (j-i)-u) v := by
  have hq : completedRecipe V r t i u=outerRecipe V i u := by
    unfold completedRecipe
    exact if_neg hu
  unfold recipeKernel
  simp only [hq]
  rw [(phase_delta i j u v).1,(phase_delta i j u v).2]
  rw [show Star.delta (j-i)+v-u=(Star.delta (j-i)-u)+v by ring]
  rw [distance_expansion (outerRecipe V i u).v (reference (a+V) (b-V) j) (completedRecipe V r t j v).v]
  rfl

lemma outer_reference_form (V u : ℝ) (i j : Fin 4) :
    referenceActual V i u j =
      Star.referenceKernel (outerRecipe V i u).β (outerRecipe V i u).τ
        (norm2 (referenceDelta V i u j)) (Star.delta (j-i)-u) := by
  unfold referenceActual Star.referenceKernel referenceDelta norm2
  rw [(phase_delta i j u 0).1,(phase_delta i j u 0).2]
  simp only [add_zero]

lemma partner_cross_uniform {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) :
    |dot2 (referenceDelta V i u j) (partnerDelta V r t j v)| ≤ 9*|v| := by
  have he := dot2_bound (v:=referenceDelta V i u j) (w:=partnerDelta V r t j v)
    (by norm_num : (0:ℝ) ≤ 3) (by positivity : (0:ℝ) ≤ 3*|v|)
    (by unfold referenceDelta; norm_num only [show (3:ℝ)^2=9 by norm_num]; exact outer_reference_distance_bound hh i j hu)
    (by unfold partnerDelta; norm_num only [mul_pow,sq_abs]; exact (completed_uniform hh j hv).2.2)
  nlinarith only [he]

lemma large_recipe_bound {V r t u v : ℝ} (hh : Assumptions V r t) (i j : Fin 4)
    (hu : |u| ≤ Real.pi/4) (hv : |v| ≤ Real.pi/4) (hbig : 1/10 < |u|) :
    recipeKernel V r t i u j v ≤ referenceActual V i u j+
      600*|u| *|v|+6000*v^2 := by
  have huo : ¬|u| ≤ 60/500000 := by linarith only [hbig]
  rw [outer_partner_form i j huo,outer_reference_form]
  obtain ⟨hβ,hτ,hδ⟩ := completed_uniform hh j hv
  apply extended_large_cost hbig (hv.trans (by linarith only [Real.pi_lt_four]))
    (norm2_nonnegative _) (norm2_nonnegative _) hβ hτ hδ
    (outer_uniform hh i hu).2.1 (outer_reference_distance_bound hh i j hu)
    (partner_cross_uniform hh i j hu hv)

variable {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)
lemma completed_kernel {V r t : ℝ} (hh : Assumptions V r t) (u v : W) :
    (completedTest O hh).K s u v = recipeKernel V r t (O.label u) (O.offset u) (O.label v) (O.offset v) := by
  exact actual_kernel O (completedTest O hh)
    (fun u => (completedRecipe V r t (O.label u) (O.offset u)).β)
    (fun u => (completedRecipe V r t (O.label u) (O.offset u)).τ)
    (fun u => (completedRecipe V r t (O.label u) (O.offset u)).v)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) u v
end
end Kuramoto.Near.Ultra.AngularData
