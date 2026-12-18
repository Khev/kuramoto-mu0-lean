import LeanFar.Transport
import LeanFar.Band

/-! PROVED: exact-dual objective bounds and noncircular cap-chain induction.
Every step requires its own physical lift at the previous caps. -/
namespace LeanFar
open LeanBench LeanBench.Sound

/-- A nonnegative certificate can prove an upper bound, not only infeasibility. -/
theorem projection_bound (m : Model) (ts : List Term) (v : Nat → ℝ)
    (hf : Feasible m v) (C K : Int) (k : Nat) (hK : 0 < K)
    (hid : ev v [(C,2),(-K,k)] = formsValue v (certificateForms m ts)) :
    v k ≤ (C:ℝ)/(K:ℝ) := by
  have hn := certificate_nonneg m v hf ts
  have hKr : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  simp only [ev_cons,ev_nil,hf.one,mul_one,Int.cast_neg,add_zero] at hid
  apply (le_div_iff₀ hKr).mpr
  nlinarith only [hn,hid]

theorem checked_projection_bound (m : Model) (ts : List Term) (v : Nat → ℝ)
    (hf : Feasible m v) (C K : Int) (k : Nat) (hK : 0 < K)
    (hc : checkForms [(C,2),(-K,k)] (certificateForms m ts) = true) :
    v k ≤ (C:ℝ)/(K:ℝ) :=
  projection_bound m ts v hf C K k hK (checkForms_sound v _ _ hc)

end LeanFar

namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)
abbrev MomentCaps := Int → ℝ
def CapsHold (caps : MomentCaps) : Prop := ∀ k, invariant s k ≤ caps k
structure CapUpdate where
  harmonic : Int
  upper : ℚ
  deriving DecidableEq, Repr

def CapUpdate.apply (u : CapUpdate) (caps : MomentCaps) : MomentCaps :=
  fun k => if k = u.harmonic then min (caps k) (u.upper:ℝ) else caps k

def applyCapChain (caps : MomentCaps) : List CapUpdate → MomentCaps
  | [] => caps
  | u::us => applyCapChain (u.apply caps) us

lemma CapsHold.update {caps : MomentCaps} (h : CapsHold s caps) (u : CapUpdate)
    (hu : invariant s u.harmonic ≤ (u.upper:ℝ)) : CapsHold s (u.apply caps) := by
  intro k
  unfold CapUpdate.apply
  split_ifs with hk
  · subst k
    exact le_min (h _) hu
  · exact h k

/-- Step premises see only the already established caps. Reuse of a future cap
requires a separate theorem and cannot be hidden in the chain recursion. -/
def ValidCapChain : MomentCaps → List CapUpdate → Prop
  | _, [] => True
  | caps, u::us =>
    (CapsHold s caps → invariant s u.harmonic ≤ (u.upper:ℝ)) ∧
      ValidCapChain (u.apply caps) us

theorem capChain_sound (caps : MomentCaps) (us : List CapUpdate)
    (hc : ValidCapChain s caps us) (h0 : CapsHold s caps) :
    CapsHold s (applyCapChain caps us) := by
  induction us generalizing caps with
  | nil => exact h0
  | cons u us ih =>
    exact ih (u.apply caps) hc.2 (h0.update s u (hc.1 h0))

lemma capsHold_max {a b : MomentCaps} (h : CapsHold s a ∨ CapsHold s b) :
    CapsHold s (fun k => max (a k) (b k)) := by
  intro k
  rcases h with h | h
  · exact (h k).trans (le_max_left _ _)
  · exact (h k).trans (le_max_right _ _)

/-- A checked projection applies to a physical invariant only through an explicit
coordinate binding. A negative terminal certificate supplies no such bound. -/
theorem cap_of_projection (m : _root_.LeanFar.Model) (ts : List _root_.LeanFar.Term)
    (v : Nat → ℝ) (hf : _root_.LeanFar.Feasible m v) (C K : Int) (k : Nat)
    (hK : 0 < K) (hid : LeanBench.Sound.ev v [(C,2),(-K,k)] =
      LeanBench.Sound.formsValue v (_root_.LeanFar.certificateForms m ts))
    (harmonic : Int) (binding : v k = invariant s harmonic) :
    invariant s harmonic ≤ (C:ℝ)/(K:ℝ) := by
  rw [← binding]
  exact _root_.LeanFar.projection_bound m ts v hf C K k hK hid

#print axioms capChain_sound
#print axioms cap_of_projection
end Kuramoto.Mu0.LeanFar
