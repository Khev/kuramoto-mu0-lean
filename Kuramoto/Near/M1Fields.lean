import Kuramoto.Near.M1CoverData
import Kuramoto.Near.M1Grams
import Kuramoto.Near.M1RawAll
import Kuramoto.Near.M1Certified
/-! Actual M1 fields built from the exact shared chart coordinate and exact
Euclidean realization of the free Gram. Pair envelopes are exposed separately. -/
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace Kuramoto.Near.Central.Certificate
open Mu0 RPoly Finset
noncomputable section

def localX (p : Fin 42) (u : ℝ) := orientation (segments p).negative*ev (packets p).radius u
def localBeta (d : Fin 15) (p : Fin 42) (u : ℝ) :=
  (ev (packets p).radius u)^2*ev (rawFields d p).degree u
def localTorque (d : Fin 15) (p : Fin 42) (u : ℝ) := ev (rawFields d p).torque u
def localVector (d : Fin 15) (p : Fin 42) (u : ℝ) : Fin 2 → ℝ :=
  ![ev (rawFields d p).vx u,ev (rawFields d p).vy u]
def localShift (d : Fin 15) (p : Fin 42) (u : ℝ) : Four :=
  fun j => ev ((rawFields d p).shift j) u
def localY (d : Fin 15) (p : Fin 42) (u : ℝ) : Four :=
  fun j => Bounds.I j (segments p).j*pvalue (localX p u)-localShift d p u j
def localDelta (d : Fin 15) (p : Fin 42) (u : ℝ) :=
  (ev (packets p).radius u)^2*ev (costAt (packets p) d).width u

def localAtom (d : Fin 15) (p : Fin 42) (u : ℝ) : Atom :=
  ⟨(segments p).j,localX p u,⟨localBeta d p u,localTorque d p u,
    fun _ => 0,0,0,fun _ => 0,fun _ => 0⟩⟩

def actualField {V : Type} [Fintype V] {θ : V → ℝ} (O : OrderedSheets θ)
    (sel : Selection segments packets O) (d : Fin 15) : Field V :=
  { β := fun a => localBeta d (sel.piece a) (sel.coordinate a)
    τ := fun a => orientation O.reflect*localTorque d (sel.piece a) (sel.coordinate a)
    v := fun a => localVector d (sel.piece a) (sel.coordinate a)
    p := fun a => (packets (sel.piece a)).bill O.sheets.z (sel.coordinate a) d
    d := fun a => localDelta d (sel.piece a) (sel.coordinate a)
    y := fun a => physical O (localY d (sel.piece a) (sel.coordinate a))
    g := fun a => Gram.euclidean (freeGram d) (localY d (sel.piece a) (sel.coordinate a)) }

structure PreFits {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (O : OrderedSheets s.θ) (f : Field V) : Prop where
  degree : ∀ a, 0 ≤ f.β a
  deriv : ∀ a, (f.p a).J ≤ 8*(X O.sheets a)^2
  error : ∀ a, ∑ j, (chartVec O.sheets a j-f.y a j)^2 ≤ (5/2)^2*(X O.sheets a)^4

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
  (O : OrderedSheets s.θ) (sel : Selection segments packets O)

lemma actual_degree (d : Fin 15) (a : V) : 0 ≤ (actualField O sel d).β a :=
  all_degree d (sel.piece a) (sel.unit a)

lemma actual_deriv (d : Fin 15) (a : V) :
    ((actualField O sel d).p a).J ≤ 8*(X O.sheets a)^2 := by
  have h := mul_le_mul_of_nonneg_left ((all_good (sel.piece a)).1 d (sel.coordinate a) (sel.unit a))
    (sq_nonneg (ev (packets (sel.piece a)).radius (sel.coordinate a)))
  simp only [derivative,ev_add,ev_scale] at h
  norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul] at h
  change ((packets (sel.piece a)).bill O.sheets.z (sel.coordinate a) d).J ≤ _
  unfold Packet.bill Cost.bill Bill.J
  dsimp only
  rw [← sel.radius a]
  nlinarith only [h]

lemma actual_error_bound (d : Fin 15) (a : V) :
    (∑ j, (chartVec O.sheets a j-(actualField O sel d).y a j)^2) ≤
      (5/2)^2*(X O.sheets a)^4 := by
  have hu := all_shift d (sel.piece a) (sel.unit a)
  change _ ≤ (6/5)^2*(ev (packets (sel.piece a)).radius (sel.coordinate a))^4 at hu
  rw [sel.radius a] at hu
  have he : localY d (sel.piece a) (sel.coordinate a) =
      fun j => Bounds.I j (O.label a)*pvalue (chart (O.offset a))-
        localShift d (sel.piece a) (sel.coordinate a) j := by
    funext j
    change Bounds.I j (segments (sel.piece a)).j*pvalue
      (orientation (segments (sel.piece a)).negative*ev (packets (sel.piece a)).radius (sel.coordinate a))-_ = _
    rw [sel.label,sel.signed]
  change (∑ j, (chartVec O.sheets a j-physical O (localY d (sel.piece a) (sel.coordinate a)) j)^2) ≤ _
  rw [he]
  exact physical_error O a _ hu

lemma actual_preFits (d : Fin 15) : PreFits O (actualField O sel d) :=
  ⟨actual_degree O sel d,actual_deriv O sel d,actual_error_bound O sel d⟩

def actual_realization : Realization packets O (actualField O sel) :=
  ⟨sel.piece,sel.coordinate,sel.unit,sel.radius,fun _ _ => rfl⟩

/-- There are actual compatible fields with all scalar, derivative and retained
error requirements. The two pair-envelope requirements remain separate. -/
theorem compatible_fields : ∃ f : Fin 15 → Field V,
    (∀ d, PreFits O (f d)) ∧ Nonempty (Realization packets O f) := by
  obtain ⟨q⟩ := choose_chart O
  exact ⟨actualField O q,actual_preFits O q,⟨actual_realization O q⟩⟩
end
end Kuramoto.Near.Central.Certificate
