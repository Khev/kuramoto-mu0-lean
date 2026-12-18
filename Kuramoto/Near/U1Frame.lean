import Kuramoto.Near.U1LawMajorant
import Kuramoto.Near.Transport
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

/-- Reflection acts on torque with the same sign as the physical sine. -/
def orient (b : Bool) : ℝ := if b then -1 else 1
def phaseS (i : Fin 4) (u : ℝ) (j : Fin 4) (v : ℝ) :=
  (turn i (Real.cos u) (Real.sin u)).1*(turn j (Real.cos v) (Real.sin v)).2-
  (turn i (Real.cos u) (Real.sin u)).2*(turn j (Real.cos v) (Real.sin v)).1
def phaseC (i : Fin 4) (u : ℝ) (j : Fin 4) (v : ℝ) :=
  (turn i (Real.cos u) (Real.sin u)).1*(turn j (Real.cos v) (Real.sin v)).1+
  (turn i (Real.cos u) (Real.sin u)).2*(turn j (Real.cos v) (Real.sin v)).2

def frameAtom {W : Type} [Fintype W] {θ : W → ℝ} (O : OrderedSheets θ) (u : W) : Atom :=
  ⟨O.label u,chart (O.offset u),⟨0,0,fun _ => 0,0,0,fun _ => 0,fun _ => 0⟩⟩

variable {W : Type} [Fintype W] {θ : W → ℝ}

lemma u1_chart_neg (x : ℝ) : chart (-x) = -chart x := by simp [chart,neg_div]

lemma generic_ordered_rep (O : OrderedSheets θ) (f : W → Atom)
    (hj : ∀ a, (f a).j = O.label a)
    (hx : ∀ a, (f a).x = chart (O.offset a)) :
    Represents O.sheets O.base (fun a => Cone.flip O.reflect (f a)) := by
  constructor
  · intro a
    have he := O.label_transport a
    cases h : O.reflect
    · simp only [axes,h,Bool.false_eq_true,ite_false] at he
      simp only [Cone.flip,h,Bool.false_eq_true,ite_false,hj]
      exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using he)
    · simp [axes,h] at he
      simp only [Cone.flip,h,ite_true,Cone.mirror,hj]
      rw [← he]; abel
  · intro a
    cases h : O.reflect <;>
      simp [Cone.flip,h,Cone.mirror,hx,OrderedSheets.offset,u1_chart_neg]

lemma frame_rep (O : OrderedSheets θ) :
    Represents O.sheets O.base (fun u => Cone.flip O.reflect (frameAtom O u)) :=
  generic_ordered_rep O (frameAtom O) (fun _ => rfl) (fun _ => rfl)

lemma frame_coordinates (O : OrderedSheets θ) (u : W) :
    (frameAtom O u).c = (turn (O.label u) (Real.cos (O.offset u)) (Real.sin (O.offset u))).1 ∧
    (frameAtom O u).s = (turn (O.label u) (Real.cos (O.offset u)) (Real.sin (O.offset u))).2 := by
  constructor <;> simp only [frameAtom,Atom.c,Atom.s,Atom.co,Atom.si,←chart_cos (O.offset_abs u),←chart_sin]

lemma frame_differences (O : OrderedSheets θ) (u v : W) :
    orient O.reflect*Real.sin (θ v-θ u) = phaseS (O.label u) (O.offset u) (O.label v) (O.offset v) ∧
    Real.cos (θ v-θ u) = phaseC (O.label u) (O.offset u) (O.label v) (O.offset v) := by
  have he := (frame_rep O).diff u v
  cases h : O.reflect
  · simpa only [Cone.flip,h,Bool.false_eq_true,ite_false,orient,one_mul,
      (frame_coordinates O u).1,(frame_coordinates O u).2,
      (frame_coordinates O v).1,(frame_coordinates O v).2,phaseS,phaseC] using he
  · simp only [Cone.flip,h,ite_true] at he
    rw [(Cone.mirrored _).1,(Cone.mirrored _).2.1,
      (Cone.mirrored _).1,(Cone.mirrored _).2.1] at he
    rw [(frame_coordinates O u).1,(frame_coordinates O u).2,
      (frame_coordinates O v).1,(frame_coordinates O v).2] at he
    simp only [orient,h,ite_true,phaseS,phaseC]
    constructor <;> linarith only [he.1,he.2]

lemma phase_same (i : Fin 4) (u v : ℝ) :
    phaseS i u i v=Real.sin (v-u) ∧ phaseC i u i v=Real.cos (v-u) := by
  fin_cases i <;> constructor <;> simp [phaseS,phaseC,turn,Real.sin_sub,Real.cos_sub] <;> ring
lemma phase_adjacent (i : Fin 4) (u v : ℝ) :
    phaseS i u (i+1) v=Real.sin (Real.pi/2+(v-u)) ∧
    phaseC i u (i+1) v=Real.cos (Real.pi/2+(v-u)) := by
  fin_cases i <;> constructor <;> norm_num [phaseS,phaseC,turn,Real.sin_add,Real.cos_add,Real.sin_sub,Real.cos_sub] <;> ring
lemma phase_opposite (i : Fin 4) (u v : ℝ) :
    phaseS i u (i+2) v=Real.sin (Real.pi+(v-u)) ∧
    phaseC i u (i+2) v=Real.cos (Real.pi+(v-u)) := by
  fin_cases i <;> constructor <;> norm_num [phaseS,phaseC,turn,Real.sin_add,Real.cos_add,Real.sin_sub,Real.cos_sub] <;> ring

def embed (v : Fin 2 → ℝ) : Fin 3 → ℝ := ![v 0,v 1,0]
lemma embed_distance (v w : Fin 2 → ℝ) :
    (∑ k, (embed v k-embed w k)^2) = ∑ k, (v k-w k)^2 := by
  simp [embed,Fin.sum_univ_three,Fin.sum_univ_two]

/-- This transport applies to both the inner cfg and any compatible outer completion. -/
theorem actual_kernel {s : Far.St W} (O : OrderedSheets s.θ) (f : Test W)
    (β τ : W → ℝ) (v : W → Fin 2 → ℝ)
    (hβ : ∀ u, f.β u=β u) (hτ : ∀ u, f.τ u=orient O.reflect*τ u)
    (hv : ∀ u, f.v u=embed (v u)) (u w : W) :
    f.K s u w = β u+β w+(τ u-τ w)*phaseS (O.label u) (O.offset u) (O.label w) (O.offset w)+
      (∑ k, (v u k-v w k)^2)*phaseC (O.label u) (O.offset u) (O.label w) (O.offset w) := by
  have he := frame_differences O u w
  unfold Test.K kernel
  simp only [hβ,hτ,hv,embed_distance]
  rw [he.2]
  linear_combination (τ u-τ w)*he.1
end
end Kuramoto.Near.Ultra.AngularData
