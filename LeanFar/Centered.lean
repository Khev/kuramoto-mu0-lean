import LeanFar.Raw

/-! PROVED: physical bounded centered coordinates for free raw moments and any
list of neutral pairs. Repeated axes are allowed; the expansion is multilinear. -/
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure FiberAxis where
  harmonic : Int
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

noncomputable def FiberAxis.mid (a : FiberAxis) : ℝ := ((a.lower:ℝ)+a.upper)/2
noncomputable def FiberAxis.rad (a : FiberAxis) : ℝ := ((a.upper:ℝ)-a.lower)/2
noncomputable def FiberAxis.center (a : FiberAxis) : ℝ :=
  (invariant s a.harmonic-a.mid)/a.rad

def FiberAxis.Valid (a : FiberAxis) : Prop :=
  (a.lower:ℝ) < a.upper ∧ (a.lower:ℝ) ≤ invariant s a.harmonic ∧
    invariant s a.harmonic ≤ (a.upper:ℝ)

lemma FiberAxis.rad_pos (a : FiberAxis) (h : a.Valid s) : 0 < a.rad := by
  unfold FiberAxis.rad
  linarith [h.1]

lemma FiberAxis.center_bound (a : FiberAxis) (h : a.Valid s) : |a.center s| ≤ 1 :=
  normalized_interval h.2.1 h.2.2 h.1

lemma FiberAxis.reconstruct (a : FiberAxis) (h : a.Valid s) :
    a.mid+a.rad*a.center s = invariant s a.harmonic :=
  (neutral_reconstruct h.1).symm

/-- An actual physical coordinate. -/
noncomputable def centeredCoord (free : RawCoord) (amplitude : ℝ) (axes : List FiberAxis) : ℝ :=
  free.value s / amplitude * (axes.map fun a => a.center s).prod

lemma prod_abs_le_one {F : Type} (f : F → ℝ) (xs : List F)
    (h : ∀ x ∈ xs, |f x| ≤ 1) : |(xs.map f).prod| ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    exact (mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
      (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma centeredCoord_bound (free : RawCoord) {amplitude : ℝ} (ha : 0 < amplitude)
    (hb : |free.value s| ≤ amplitude) (axes : List FiberAxis)
    (haxes : ∀ a ∈ axes, a.Valid s) : |centeredCoord s free amplitude axes| ≤ 1 := by
  have hf : |free.value s / amplitude| ≤ 1 := by
    rw [abs_div,abs_of_pos ha,div_le_one ha]
    exact hb
  unfold centeredCoord
  rw [abs_mul]
  exact (mul_le_mul hf (prod_abs_le_one _ axes fun a ha => a.center_bound s (haxes a ha))
    (abs_nonneg _) zero_le_one).trans (by norm_num)

def localizeAxes (free : RawCoord) : List FiberAxis → RawCoord
  | [] => free
  | a::axes => (localizeAxes free axes).localize a.harmonic

lemma localizeAxes_value (free : RawCoord) (axes : List FiberAxis) :
    (localizeAxes free axes).value s =
      free.value s * (axes.map fun a => invariant s a.harmonic).prod := by
  induction axes with
  | nil => simp [localizeAxes]
  | cons a axes ih =>
    simp only [localizeAxes,RawCoord.localize_value,ih,List.map_cons,List.prod_cons]
    ring

/-- Expand into coordinates indexed by sublists before merging repeated axes. -/
noncomputable def fiberExpand : List FiberAxis → (List FiberAxis → ℝ) → ℝ
  | [], f => f []
  | a::axes, f => a.mid*fiberExpand axes f + a.rad*fiberExpand axes (fun xs => f (a::xs))

lemma fiberExpand_product (axes : List FiberAxis) (x : ℝ) (z : FiberAxis → ℝ) :
    fiberExpand axes (fun xs => x*(xs.map z).prod) =
      x*(axes.map fun a => a.mid+a.rad*z a).prod := by
  induction axes generalizing x with
  | nil => simp [fiberExpand]
  | cons a axes ih =>
    have he : (fun xs => x*((a::xs).map z).prod) =
        (fun xs => (x*z a)*(xs.map z).prod) := by
      funext xs
      simp only [List.map_cons,List.prod_cons]
      ring
    rw [fiberExpand]
    rw [he,ih,ih]
    simp only [List.map_cons,List.prod_cons]
    ring

theorem centeredCoord_reconstruct (free : RawCoord) {amplitude : ℝ}
    (ha : amplitude ≠ 0) (axes : List FiberAxis) (haxes : ∀ a ∈ axes, a.Valid s) :
    (localizeAxes free axes).value s =
      amplitude*fiberExpand axes (centeredCoord s free amplitude) := by
  unfold centeredCoord
  rw [fiberExpand_product,localizeAxes_value]
  have he : (axes.map fun a => a.mid+a.rad*a.center s) =
      axes.map (fun a => invariant s a.harmonic) := by
    apply List.map_congr_left
    intro a ha
    exact a.reconstruct s (haxes a ha)
  rw [he]
  field_simp

#print axioms centeredCoord_bound
#print axioms centeredCoord_reconstruct
end Kuramoto.Mu0.LeanFar
