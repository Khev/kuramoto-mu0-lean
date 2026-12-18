import Kuramoto.Middle.H25Recipe
import Kuramoto.Middle.RationalMinorants
namespace Kuramoto.Middle.HeavyRecipe
open Mu0 Kuramoto.Near Homogeneous HeavyChart Finset Kernel.Bernstein
noncomputable section
abbrev Source := HeavyPrice.Source
abbrev Term := HeavyPrice.Term
abbrev coordinate := @H25Recipe.coordinate
abbrev sourceCost := @H25Recipe.sourceCost
abbrev quadControl := H25Recipe.quadControl
abbrev quad_eval := H25Recipe.quad_eval
abbrev eval_add := H25Recipe.eval_add
abbrev eval_mul := H25Recipe.eval_mul
abbrev eval_neg := H25Recipe.eval_neg

def minorant (k : Fin 5) : Heavy.Minorant :=
  ![Heavy.Rational.standard0,Heavy.Rational.standard1,Heavy.Rational.standard2,
    Heavy.Rational.standard3,Heavy.Rational.standard4] k
def yControl (k : Fin 5) (i : ℕ) : ℚ := HeavyPrice.yControl k.val i
lemma y_eval (k : Fin 5) (u : ℝ) :
    eval 4 (fun i => (yControl k i:ℝ)) u = Heavy.poly (minorant k).y u := by
  fin_cases k <;> norm_num [eval,basis,yControl,HeavyPrice.yControl,HeavyPrice.y,
    minorant,Heavy.poly,Fin.sum_univ_succ,sum_range_succ,Nat.choose,
    Heavy.Rational.standard0,Heavy.Rational.standard1,Heavy.Rational.standard2,
    Heavy.Rational.standard3,Heavy.Rational.standard4] <;> ring
lemma minorant_location (k : Fin 5) (u : ℝ) :
    Heavy.location (minorant k) u=location k u := by
  fin_cases k <;> norm_num [minorant,Heavy.location,location,left,right,
    Heavy.Rational.standard0,Heavy.Rational.standard1,Heavy.Rational.standard2,
    Heavy.Rational.standard3,Heavy.Rational.standard4] <;> ring
lemma minorant_bound (k : Fin 5) {u : ℝ} (hu : u∈UnitI) :
    0 ≤ location k u^2*Heavy.poly (minorant k).y u ∧
      location k u^2*Heavy.poly (minorant k).y u ≤ Heavy.qAt (location k u) := by
  rw [← minorant_location]
  fin_cases k
  · exact Heavy.Rational.standard0_bound hu
  · exact Heavy.Rational.standard1_bound hu
  · exact Heavy.Rational.standard2_bound hu
  · exact Heavy.Rational.standard3_bound hu
  · exact Heavy.Rational.standard4_bound hu
lemma y_nonneg (k : Fin 5) {u : ℝ} (hu : u∈UnitI) :
    0 ≤ Heavy.poly (minorant k).y u := by
  fin_cases k
  all_goals apply Heavy.poly_nonneg (xs:=(minorant _).y) (tr:=.leaf) _ hu
  all_goals decide +kernel

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
def multiplier (O : OrderedSheets s.θ) (v : V) :=
  chart (O.offset v)^2*Heavy.poly (minorant (coordinate O v).k).y (coordinate O v).u
lemma multiplier_bounds (O : OrderedSheets s.θ) (H : ℝ) (hH : 0<H)
    (hz : O.sheets.z ≤ H^2) :
    (∀ v, 0 ≤ multiplier O v/H^2) ∧ avg (fun v => multiplier O v/H^2) ≤ 1 := by
  apply Heavy.mean_le_one O.sheets hH hz (multiplier O)
  intro v
  have hb := minorant_bound (coordinate O v).k (coordinate O v).unit
  have he := (coordinate O v).eq
  have hs := congrArg (fun x : ℝ => x^2) he
  rw [signed_sq] at hs
  have hq : Heavy.qAt (location (coordinate O v).k (coordinate O v).u)=O.sheets.q v := by
    have hsq : (location (coordinate O v).k (coordinate O v).u)^2=chart (O.sheets.u v)^2 :=
      hs.symm.trans (OrderedBudget.chart_sq O v)
    rw [Heavy.qAt,show Mu0.chartC (location (coordinate O v).k (coordinate O v).u)=Mu0.chartC (chart (O.sheets.u v)) by unfold Mu0.chartC; rw [hsq],
      show Mu0.chartD (location (coordinate O v).k (coordinate O v).u)=Mu0.chartD (chart (O.sheets.u v)) by unfold Mu0.chartD; rw [hsq]]
    rw [hsq]
    exact Heavy.chart_qAt O.sheets v
  simpa only [multiplier,hs,hq] using hb
end
end Kuramoto.Middle.HeavyRecipe
