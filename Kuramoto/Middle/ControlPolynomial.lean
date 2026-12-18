import Kuramoto.Middle.ControlTable
import Kuramoto.Kernel.Bernstein
/-! PROVED. Every accepted batch yields strict quartic signs on each closed
angular interval, for both endpoints and every paired mass vertex. -/
namespace Kuramoto.Middle.Controls
open Finset Kuramoto.Kernel.Bernstein
noncomputable section

def Table.polynomial {w} (t : Table w 200) (i j : ℕ) (e : Bool) (a : ℕ) (u : ℝ) :=
  eval 4 (fun r => (t.value i j e (5*a+r):ℝ)) u

theorem Table.polynomial_pos {w} (t : Table w 200) (h : t.check = true)
    {i j a : ℕ} (hi : i<t.rows.length) (hj : j<t.rows.length) (ha : a<40)
    (e : Bool) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    0 < t.polynomial i j e a u := by
  apply eval_pos 4 _ hu
  intro r hr
  exact_mod_cast t.sound h i hi j hj e (5*a+r) (by omega)
end
end Kuramoto.Middle.Controls
