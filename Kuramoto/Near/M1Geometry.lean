import Kuramoto.Near.M1Gram
import Kuramoto.Near.Transport
/-! PROVED. Dihedral transport for M1: the ordered labels and signed offsets
are pulled back to the original finite law, including reflected torque. -/
namespace Kuramoto.Near.Central.Certificate
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {θ : V → ℝ}

def orientation (b : Bool) : ℝ := if b then -1 else 1
lemma orientation_sq (b : Bool) : orientation b ^ 2 = 1 := by cases b <;> norm_num [orientation]
lemma orientation_mul (b : Bool) (x y : ℝ) :
    (orientation b*x)*(orientation b*y) = x*y := by cases b <;> simp [orientation]
lemma chart_neg (x : ℝ) : chart (-x) = -chart x := by simp [chart,neg_div]
lemma ordered_chart (O : OrderedSheets θ) (a : V) :
    chart (O.sheets.u a) = orientation O.reflect * chart (O.offset a) := by
  cases h : O.reflect <;> simp [orientation,OrderedSheets.offset,h,chart_neg]
lemma ordered_radius (O : OrderedSheets θ) (a : V) :
    |chart (O.offset a)| = X O.sheets a := by
  unfold X
  rw [ordered_chart]
  cases O.reflect <;> simp [orientation]

lemma ordered_rep (O : OrderedSheets θ) (f : V → Atom)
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
      simp [Cone.flip,h,Cone.mirror,hx,OrderedSheets.offset,chart_neg]

/-- A physical four-vector, with the sign of the ordered reflection. -/
def physical (O : OrderedSheets θ) (y : Four) : Four :=
  fun j => orientation O.reflect*y ((axes O.base O.reflect).symm j)
lemma physical_inner (O : OrderedSheets θ) (y z : Four) :
    inn (physical O y) (physical O z) = inn y z := by
  unfold inn physical
  simp_rw [orientation_mul]
  exact Equiv.sum_comp (axes O.base O.reflect).symm (fun j => y j*z j)
lemma physical_norm (O : OrderedSheets θ) (y : Four) :
    (∑ j, (physical O y j)^2) = ∑ j, (y j)^2 := by
  simpa only [inn,pow_two] using physical_inner O y y

lemma ordered_p (O : OrderedSheets θ) (a : V) :
    O.sheets.p a = orientation O.reflect*pvalue (chart (O.offset a)) := by
  have he := chart_p (O.offset_abs a)
  change Real.sin (4*O.offset a)/4 = pvalue (chart (O.offset a)) at he
  rw [← he]
  cases h : O.reflect <;> simp [orientation,OrderedSheets.offset,FullSheets.p,h] <;> ring

lemma retained_physical (O : OrderedSheets θ) (a : V) (u : Four) :
    physical O (fun j => Bounds.I j (O.label a)*pvalue (chart (O.offset a))-u j) =
      retainedY O.sheets a (physical O u) := by
  funext j
  unfold physical retainedY
  rw [ordered_p]
  have he : Bounds.I j (O.sheets.corner a) =
      Bounds.I ((axes O.base O.reflect).symm j) (O.label a) := by
    unfold Bounds.I
    congr 1
    exact propext (by
      rw [← O.label_transport a]
      constructor
      · intro he; rw [← he,Equiv.symm_apply_apply]
      · intro he; rw [he,Equiv.apply_symm_apply])
  rw [he]; ring

lemma physical_error (O : OrderedSheets θ) (a : V) (u : Four)
    (hu : (∑ j, (u j)^2) ≤ (6/5)^2*(X O.sheets a)^4) :
    (∑ j, (chartVec O.sheets a j-
      physical O (fun k => Bounds.I k (O.label a)*pvalue (chart (O.offset a))-u k) j)^2)
      ≤ (5/2)^2*(X O.sheets a)^4 := by
  rw [retained_physical]
  exact actual_error O.sheets a (physical O u) (by rwa [physical_norm])
end
end Kuramoto.Near.Central.Certificate
