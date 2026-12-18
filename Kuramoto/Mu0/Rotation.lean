import Kuramoto.Mu0.Law

/-! PROVED: a local minimum on a fixed-vertex rotation slice is equivalent to
Paper 1's local minimum on the full phase space. This includes degenerate minima. -/
namespace Kuramoto.Mu0
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fixing the phase of one vertex is a global slice for uniform real rotations. -/
def LocalMinModRotation (θ : V → ℝ) (a : V) : Prop :=
  IsLocalMin (fun φ : {φ : V → ℝ // φ a = θ a} => potential G φ.val) ⟨θ, rfl⟩

theorem localMinModRotation_iff (θ : V → ℝ) (a : V) :
    LocalMinModRotation G θ a ↔ IsLocalMin (potential G) θ := by
  let F : (V → ℝ) → {φ : V → ℝ // φ a = θ a} := fun φ =>
    ⟨fun i => φ i-(φ a-θ a), by simp⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    fun_prop
  have hzero : F θ = ⟨θ, rfl⟩ := by
    apply Subtype.ext
    funext i
    simp [F]
  have hpot : (fun φ => potential G (F φ).val) = potential G := by
    funext φ
    exact potential_sub_const G φ (φ a-θ a)
  constructor
  · intro h
    have hm : IsLocalMin (fun φ : {φ : V → ℝ // φ a = θ a} => potential G φ.val) (F θ) := by
      rw [hzero]; exact h
    have hc := hm.comp_continuous hF.continuousAt
    change IsLocalMin (fun φ => potential G (F φ).val) θ at hc
    rwa [hpot] at hc
  · intro h
    exact IsLocalMin.comp_continuous (f := potential G)
      (g := (Subtype.val : {φ : V → ℝ // φ a = θ a} → (V → ℝ)))
      (b := ⟨θ, rfl⟩) h continuous_subtype_val.continuousAt

end Kuramoto.Mu0
