import Kuramoto.Near.U1InnerTransport
import Kuramoto.Near.U1StarBounds
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def completedRecipe (V r t : ℝ) (i : Fin 4) (u : ℝ) : Star.Recipe :=
  if |u| ≤ 60/500000 then
    ⟨beta V r t i (chart u),torque V r t i (chart u),member V i (chart u)⟩
  else outerRecipe V i u

lemma completed_nn {V r t u : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu : |u| ≤ Real.pi/4) : 0 ≤ (completedRecipe V r t i u).β := by
  unfold completedRecipe
  split
  · rename_i hi
    exact (inner_partner_bounds hh i (by linarith only [(parameter_weights hh).1.1])
      (by linarith only [(parameter_weights hh).2.1]) hu hi).1
  · exact (actual_reference_stars hh hu i (X := fun _ => 0) (fun _ => ⟨le_rfl,by norm_num [Star.cap]⟩)).1

variable {W : Type} [Fintype W] {s : Far.St W} (O : OrderedSheets s.θ)

def completedTest {V r t : ℝ} (hh : Assumptions V r t) : Test W where
  β u := (completedRecipe V r t (O.label u) (O.offset u)).β
  τ u := orient O.reflect*(completedRecipe V r t (O.label u) (O.offset u)).τ
  v u := embed (completedRecipe V r t (O.label u) (O.offset u)).v
  nn u := completed_nn hh _ (O.offset_abs u)

lemma completed_compatible {V r t : ℝ} (hh : Assumptions V r t) :
    Compatible O V r t (completedTest O hh) := by
  intro u hu
  simp [completedTest,completedRecipe,hu]

variable [Nonempty W]

theorem completed_inner {A B C σ : ℝ} (hp : Paid O A B C σ)
    (ht : Kuramoto.Near.Central.Tight O) :
    let hh := assumptions hp.hA hp.hB hp.hC hp.hl hp.hu
    Inner O (completedTest O hh) (majorant O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ)) :=
  paid_inner O hp ht (completed_compatible O _)
end
end Kuramoto.Near.Ultra.AngularData
