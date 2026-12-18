import Mathlib

/-! # Global existence for bounded globally Lipschitz autonomous fields
Construct solutions on arbitrarily long finite intervals by Picard--Lindelöf,
then glue them by uniqueness. No continuation or flow-existence axiom is used.
-/
open Set Metric Filter
open scoped Topology NNReal
namespace Kuramoto.P3
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : E → E} {K L : ℝ≥0}

lemma bounded_lipschitz_exists_interval (hf : LipschitzWith K f)
    (hb : ∀ x, ‖f x‖ ≤ L) (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Ioo (-R) R, HasDerivAt γ (f (γ t)) t := by
  let a : ℝ≥0 := L * ⟨R, hR.le⟩
  have hp : IsPicardLindelof (fun _ : ℝ => f)
      (tmin := -R) (tmax := R) ⟨0, by constructor <;> linarith⟩ x a 0 L K := by
    constructor
    · intro t ht
      exact hf.lipschitzOnWith
    · intro y hy
      exact continuousOn_const
    · intro t ht y hy
      exact hb y
    · change (L : ℝ) * max (R - 0) (0 - -R) ≤ (L : ℝ) * R - 0
      simp
  obtain ⟨γ, hγ0, hγ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, hγ0, fun t ht => (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- Chosen interval curve, with radius |s|+1, centered at time zero. -/
noncomputable def intervalCurve (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (s : ℝ) : ℝ → E :=
  (bounded_lipschitz_exists_interval hf hb x (by positivity : 0 < |s| + 1)).choose

lemma intervalCurve_spec (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (s : ℝ) :
    intervalCurve hf hb x s 0 = x ∧ ∀ t ∈ Ioo (-(|s|+1)) (|s|+1),
      HasDerivAt (intervalCurve hf hb x s) (f (intervalCurve hf hb x s t)) t :=
  (bounded_lipschitz_exists_interval hf hb x (by positivity : 0 < |s| + 1)).choose_spec

lemma intervalCurve_eq (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (s t u : ℝ)
    (hs : u ∈ Ioo (-(|s|+1)) (|s|+1))
    (ht : u ∈ Ioo (-(|t|+1)) (|t|+1)) :
    intervalCurve hf hb x s u = intervalCurve hf hb x t u := by
  let R := min (|s|+1) (|t|+1)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hin (v : ℝ) (hv : v ∈ Ioo (-R) R) :
      v ∈ Ioo (-(|s|+1)) (|s|+1) ∧ v ∈ Ioo (-(|t|+1)) (|t|+1) := by
    dsimp [R] at hv
    constructor <;> constructor
    · linarith [hv.1, min_le_left (|s|+1) (|t|+1)]
    · exact hv.2.trans_le (min_le_left _ _)
    · linarith [hv.1, min_le_right (|s|+1) (|t|+1)]
    · exact hv.2.trans_le (min_le_right _ _)
  have hu : u ∈ Ioo (-R) R := by
    dsimp [R]
    constructor
    · have hm : -u < min (|s|+1) (|t|+1) := lt_min (by linarith [hs.1]) (by linarith [ht.1])
      linarith
    · exact lt_min hs.2 ht.2
  have heq := ODE_solution_unique_of_mem_Ioo (s := fun _ => (univ : Set E))
    (v := fun _ => f) (K := K) (fun _ _ => hf.lipschitzOnWith)
    (show (0 : ℝ) ∈ Ioo (-R) R by constructor <;> linarith)
    (fun v hv => ⟨(intervalCurve_spec hf hb x s).2 v (hin v hv).1, mem_univ _⟩)
    (fun v hv => ⟨(intervalCurve_spec hf hb x t).2 v (hin v hv).2, mem_univ _⟩)
    (by rw [(intervalCurve_spec hf hb x s).1, (intervalCurve_spec hf hb x t).1])
  exact heq hu

/-- Global flow of a bounded globally Lipschitz autonomous field. -/
noncomputable def boundedFlow (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (t : ℝ) : E := intervalCurve hf hb x t t

lemma boundedFlow_zero (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L) (x : E) :
    boundedFlow hf hb x 0 = x := (intervalCurve_spec hf hb x 0).1

lemma boundedFlow_hasDerivAt (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (t : ℝ) : HasDerivAt (boundedFlow hf hb x) (f (boundedFlow hf hb x t)) t := by
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have heq : boundedFlow hf hb x =ᶠ[𝓝 t] intervalCurve hf hb x t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact intervalCurve_eq hf hb x s t s
      (by constructor <;> linarith [le_abs_self s, neg_abs_le s]) hs
  exact ((intervalCurve_spec hf hb x t).2 t ht).congr_of_eventuallyEq heq

lemma boundedFlow_unique (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    {x : E} {γ : ℝ → E} (hγ0 : γ 0 = x) (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) :
    γ = boundedFlow hf hb x := by
  exact ODE_solution_unique_univ (s := fun _ => (univ : Set E))
    (fun _ => hf.lipschitzOnWith)
    (fun t => ⟨hγ t, mem_univ _⟩)
    (fun t => ⟨boundedFlow_hasDerivAt hf hb x t, mem_univ _⟩)
    (hγ0.trans (boundedFlow_zero hf hb x).symm)

lemma boundedFlow_add (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L)
    (x : E) (s t : ℝ) :
    boundedFlow hf hb x (t+s) = boundedFlow hf hb (boundedFlow hf hb x s) t := by
  have h := boundedFlow_unique hf hb
    (x := boundedFlow hf hb x s) (γ := fun t => boundedFlow hf hb x (t+s))
    (by simp) (fun t => by
      simpa [Function.comp_def] using (boundedFlow_hasDerivAt hf hb x (t+s)).scomp t
        ((hasDerivAt_id t).add_const s))
  exact congrFun h t
end
end Kuramoto.P3
