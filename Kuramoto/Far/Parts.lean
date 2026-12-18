import Kuramoto.Far.CapR1

/-!
# Splitting one certificate into parts

Part `i` of a certificate proves one inequality `0 ≤ ev L_i` (`L_i` an explicit linear form in the
moments); a last step checks that `Σ L_i < 0` for moments of absolute value at most 1.  Each part is
a separate theorem, so the kernel's memory is released between parts and parts can be built in
parallel.
-/

open Finset

namespace Kuramoto.Far

/-- negative or zero -/
def isNonpos : Int → Bool
  | .negSucc _ => true
  | .ofNat n => Nat.beq n 0

/-- the items prove `0 ≤ ev L` -/
def checkPart (p q : Nat) (hyps : List (Int × Int × Nat)) (L : List (Int × Nat))
    (items : List Item) : Bool :=
  (hyps.all fun h => Nat.ble h.2.2 64) &&
    addLin (-1) L .nil fun t => run p q hyps items t fun t => isNonpos t.bound

/-- sum of linear forms -/
def addAll : List (List (Int × Nat)) → T → (T → Bool) → Bool
  | [], t, K => K t
  | L :: Ls, t, K => addLin 1 L t fun t => addAll Ls t K

def checkSum (Ls : List (List (Int × Nat))) : Bool := addAll Ls .nil fun t => isNeg t.bound

variable {V : Type} [Fintype V] (s : St V)

theorem checkPart_sound [Nonempty V] {p q : ℕ} (hq : q ≠ 0) (hyps : List (Int × Int × Nat))
    (L : List (Int × Nat)) (items : List Item) (hc : checkPart p q hyps L items = true)
    (hd : ∀ u, (p / q : ℝ) * Fintype.card V ≤ ∑ v, s.A u v)
    (hh : ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * R s h.2.2) : 0 ≤ ev s L := by
  simp only [checkPart, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hk, hr⟩ := hc
  obtain ⟨t0, e1, e2⟩ := addLin_spec s (-1) L .nil
    fun t => run p q hyps items t fun t => isNonpos t.bound
  rw [e1] at hr
  obtain ⟨t, h1, h2⟩ := run_spec s hq hd hyps (fun h hm => Nat.le_of_ble_eq_true (hk h hm)) hh
    items t0 _ hr
  have h3 := bound_spec s t
  have h4 : (t.bound : ℝ) ≤ 0 := by
    have : t.bound ≤ 0 := by
      cases hb : t.bound with
      | ofNat n =>
        rw [hb] at h1
        have : n = 0 := Nat.eq_of_beq_eq_true h1
        rw [this]; rfl
      | negSucc n => exact (Int.negSucc_lt_zero n).le
    exact_mod_cast this
  simp only [T.val] at e2
  push_cast at e2
  linarith

lemma addAll_spec (Ls : List (List (Int × Nat))) (t : T) (K) :
    ∃ t', addAll Ls t K = K t' ∧ T.val s t' = T.val s t + (Ls.map (ev s)).sum := by
  induction Ls generalizing t with
  | nil => exact ⟨t, rfl, by simp⟩
  | cons L Ls ih =>
    obtain ⟨t1, h1, h2⟩ := addLin_spec s 1 L t fun t => addAll Ls t K
    obtain ⟨t2, h3, h4⟩ := ih t1
    refine ⟨t2, by rw [addAll, h1, h3], ?_⟩
    rw [h4, h2, List.map_cons, List.sum_cons]; push_cast; ring

theorem checkSum_sound [Nonempty V] (Ls : List (List (Int × Nat))) (hc : checkSum Ls = true)
    (h : ∀ L ∈ Ls, 0 ≤ ev s L) : False := by
  obtain ⟨t, h1, h2⟩ := addAll_spec s Ls .nil fun t => isNeg t.bound
  rw [checkSum, h1] at hc
  have h3 := bound_spec s t
  have h4 : (t.bound : ℝ) < 0 := by
    have : t.bound < 0 := by
      cases hb : t.bound with
      | ofNat n => rw [hb] at hc; simp [isNeg] at hc
      | negSucc n => exact Int.negSucc_lt_zero n
    exact_mod_cast this
  have h5 : 0 ≤ (Ls.map (ev s)).sum := List.sum_nonneg fun x hx => by
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hx
    exact h L hL
  simp only [T.val] at h2
  linarith

/-- The conclusion for local minima on graphs. -/
theorem excludeParts [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ConnectivityGE G 0.6929) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ)
    (hyps : List (Int × Int × Nat)) (Ls : List (List (Int × Nat))) (hs : checkSum Ls = true)
    (hc : ∀ L ∈ Ls, ∃ items, checkPart 6929 10000 hyps L items = true)
    (hh : ∀ r : ℤ → ℝ, (∀ k, r k = ‖orderParam θ k‖ ^ 2) → (∀ k, 0 ≤ r k) → (∀ k, r k ≤ 1) →
      ∀ h ∈ hyps, (0 : ℝ) ≤ h.1 + h.2.1 * r ((h.2.2 : ℤ) - 32)) : False := by
  refine checkSum_sound (stOf G θ hθ) Ls hs fun L hL => ?_
  obtain ⟨items, hi⟩ := hc L hL
  refine checkPart_sound (stOf G θ hθ) (by norm_num) hyps L items hi (fun u => ?_) fun h hm => ?_
  · have := stOf_deg G θ hθ (μ := 0.6929) (by norm_num) hG u
    norm_num at this ⊢
    exact this
  · rw [R_eq, stOf_rho]
    exact hh (fun k => ‖orderParam θ k‖ ^ 2) (fun _ => rfl) (fun k => by positivity)
      (orderParam_sq_le_one θ) h hm

end Kuramoto.Far
