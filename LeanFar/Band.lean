import LeanFar.Cone
import Kuramoto.Mu0.Assembly

/-! PROVED: the complete band-level semantic interface. The Relaxation.lift
field is a proof obligation, not a trusted certificate or a new axiom. -/
namespace LeanFar
open Kuramoto Kuramoto.Mu0

/-- Every physical state in this closed band must lift to the actual real SDP.
This includes the raw-row semantics, cap-chain prerequisites and fiber bounds. -/
structure Relaxation (lo hi : ℝ) (m : Model) : Prop where
  lift : ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V),
    DegreeGE s (6929/10000:ℝ) → lo ≤ D4 s.θ → D4 s.θ ≤ hi →
      ∃ v : Nat → ℝ, Feasible m v

/-- PROVED: moment relaxation plus exact dual acceptance excludes a closed band. -/
theorem exclude_band (lo hi : ℝ) (m : Model) (hr : Relaxation lo hi m)
    (ts : List Term) (c : Int) (hc : c < 0)
    (hcheck : LeanBench.checkForms [(c,2)] (certificateForms m ts) = true)
    (V : Type) [Fintype V] [Nonempty V] (s : Far.St V)
    (hd : DegreeGE s (6929/10000:ℝ)) (hl : lo ≤ D4 s.θ) (hh : D4 s.θ ≤ hi) : False :=
  certificate_sound m ts c hc hcheck (hr.lift V s hd hl hh)

/-- The same band soundness statement for checked arithmetic assembled in parts. -/
theorem exclude_band_of_identity (lo hi : ℝ) (m : Model) (hr : Relaxation lo hi m)
    (ts : List Term) (c : Int) (hc : c < 0)
    (hi' : ∀ v, LeanBench.Sound.ev v [(c,2)] =
      LeanBench.Sound.formsValue v (certificateForms m ts))
    (V : Type) [Fintype V] [Nonempty V] (s : Far.St V)
    (hd : DegreeGE s (6929/10000:ℝ)) (hl : lo ≤ D4 s.θ) (hh : D4 s.θ ≤ hi) : False :=
  assembled_sound m ts c hc hi' (hr.lift V s hd hl hh)

#print axioms exclude_band
#print axioms exclude_band_of_identity
end LeanFar
