import Kuramoto.Near.U1StarsComplete
import Kuramoto.Near.Angular
import Kuramoto.Near.Final
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0
noncomputable section

/-- The U1 angular field, including the ordered all-member outer completion. -/
theorem angular : Ultra.Angular := by
  intro W _ _ s hd O hp hw hr hr' hi ht A B C σ hpaid
  let hh := assumptions hpaid.hA hpaid.hB hpaid.hC hpaid.hl hpaid.hu
  exact ⟨completedTest O hh,majorant O (σ*maV A B C σ) (maR A B C σ) (maT A B C σ),
    completed_stars O hh ht,completed_inner O hpaid ht⟩

/-- M1 remains the other worker's field instance; U1 requires no remaining premise here. -/
theorem u1_core : Kuramoto.Near.Central.Core := Ultra.core (Ultra.angular_core angular)

/-- No stable finite law can occupy the entire tight U1 region at positive width. -/
theorem u1_exclusion {W : Type} [Fintype W] [Nonempty W] {s : Far.St W}
    (hd : Mu0.DegreeGE s mu0) (O : Mu0.OrderedSheets s.θ)
    (hp : 0 < O.sheets.width) (hw : O.sheets.width ≤ 1/10^8)
    (ht : Kuramoto.Near.Central.Tight O) : False := by
  have hr := O.sheets.radianSq_bounds.1
  rw [←O.sheets.width_sq] at hr
  have hl : 0 < O.sheets.radianSq := (pow_pos hp 2).trans_le hr
  have hu : O.sheets.radianSq ≤ (1/500000:ℝ)^2 :=
    (rms O hw).1.trans (by norm_num)
  have hb : Ultra.Center O := fun i => (ht i).trans (by norm_num)
  exact Ultra.central_close hd O hl hu
    (u1_core W s hd O hp hw hl hu (Ultra.input hd O hl hu) ht (Ultra.central_face O hb))

theorem near_with_m1 (m : Kuramoto.Near.Central.StrongTests) :
    Mu0.NearExclusion := via_angular m angular
end
end Kuramoto.Near.Ultra.AngularData
