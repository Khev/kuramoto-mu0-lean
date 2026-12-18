import LeanFar.Decomposition

/-! PROVED: finite generated models and contraction assembly. Explicit row lists
bind the model; the infeasibility conclusion has no decomposition hypothesis. -/
namespace LeanFar
open LeanBench LeanBench.Sound

structure FiniteModel where
  equations : List Lin
  inequalities : List Lin
  grams : List Kernel

noncomputable def FiniteModel.toModel (m : FiniteModel) : Model where
  equations i := m.equations.getD i []
  inequalities i := m.inequalities.getD i []
  grams i := m.grams.getD i (fun _ _ => [])

lemma getD_property {α : Type} (xs : List α) (d : α) (P : α → Prop)
    (h : ∀ i, P (xs.getD i d)) : ∀ x ∈ xs, P x := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp hx
  have he := h i
  rw [List.getD_eq_getElem _ _ hi,hx] at he
  exact he

lemma FiniteModel.equations_hold (m : FiniteModel) (v : Nat → ℝ)
    (hf : Feasible m.toModel v) : ∀ L ∈ m.equations, ev v L = 0 :=
  getD_property m.equations [] _ hf.equations

lemma FiniteModel.inequalities_hold (m : FiniteModel) (v : Nat → ℝ)
    (hf : Feasible m.toModel v) : ∀ L ∈ m.inequalities, 0 ≤ ev v L :=
  getD_property m.inequalities [] _ hf.inequalities

lemma FiniteModel.grams_hold (m : FiniteModel) (v : Nat → ℝ)
    (hf : Feasible m.toModel v) : ∀ H ∈ m.grams, Kuramoto.Far.PSDk (kernelValue v H) :=
  getD_property m.grams (fun _ _ => []) _ hf.grams

lemma forms_nonneg (v : Nat → ℝ) (fs : List (Int × Lin))
    (hw : nonnegative (fs.map Prod.fst) = true)
    (hr : ∀ f ∈ fs, 0 ≤ ev v f.2) : 0 ≤ formsValue v fs := by
  induction fs with
  | nil => exact le_refl 0
  | cons f fs ih =>
    have hh : 0 ≤ f.1 ∧ nonnegative (fs.map Prod.fst) = true := by
      simpa [nonnegative] using hw
    change 0 ≤ (f.1:ℝ)*ev v f.2+formsValue v fs
    apply add_nonneg
    · exact mul_nonneg (by exact_mod_cast hh.1) (hr f (by simp))
    · exact ih hh.2 fun x hx => hr x (by simp [hx])

lemma forms_zero (v : Nat → ℝ) (fs : List (Int × Lin))
    (hr : ∀ f ∈ fs, ev v f.2 = 0) : formsValue v fs = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (f.1:ℝ)*ev v f.2+formsValue v fs = 0
    rw [hr f (by simp),ih (fun x hx => hr x (by simp [hx])),mul_zero,add_zero]

lemma rowsValue_flatten (v : Nat → ℝ) (chunks : List (List Row)) :
    rowsValue v chunks.flatten = (chunks.map (rowsValue v)).sum := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,rowsValue_append,ih,List.map_cons,List.sum_cons]

lemma grouped_list_nonneg (v : Nat → ℝ) (groups : List (Kernel × List (Nat × List Int)))
    (h : ∀ g ∈ groups, Kuramoto.Far.PSDk (kernelValue v g.1)) :
    0 ≤ rowsValue v (groups.flatMap fun g => groupRows g.1 g.2) := by
  induction groups with
  | nil => exact le_refl 0
  | cons g gs ih =>
    rw [List.flatMap_cons,rowsValue_append,groupRows_value]
    exact add_nonneg (groupedKernel_nonneg v g.1 (h g (by simp)) g.2)
      (ih fun x hx => h x (by simp [hx]))


lemma formsValue_flatten (v : Nat → ℝ) (chunks : List (List (Int × Lin))) :
    formsValue v chunks.flatten = (chunks.map (formsValue v)).sum := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,formsValue_append,ih,List.map_cons,List.sum_cons]

structure GroupedPacket where
  groups : List (Kernel × List (Nat × List Int))
  scalarPieces : List (List (Int × Lin))
  equationPieces : List (List (Int × Lin))

noncomputable def GroupedPacket.finiteModel (p : GroupedPacket) : FiniteModel where
  equations := p.equationPieces.flatten.map Prod.snd
  inequalities := p.scalarPieces.flatten.map Prod.snd
  grams := p.groups.map Prod.fst

noncomputable def GroupedPacket.gramValue (p : GroupedPacket) (v : Nat → ℝ) : ℝ :=
  rowsValue v (p.groups.flatMap fun g => groupRows g.1 g.2)
noncomputable def GroupedPacket.scalarValue (p : GroupedPacket) (v : Nat → ℝ) : ℝ :=
  formsValue v p.scalarPieces.flatten
noncomputable def GroupedPacket.equationValue (p : GroupedPacket) (v : Nat → ℝ) : ℝ :=
  formsValue v p.equationPieces.flatten

theorem GroupedPacket.infeasible (p : GroupedPacket) (E c : Int)
    (hE : 0 ≤ E) (hc : c < 0)
    (hw : ∀ fs ∈ p.scalarPieces, nonnegative (fs.map Prod.fst) = true)
    (hid : ∀ v, ev v [(c,2)] = (E:ℝ)*p.gramValue v + p.scalarValue v + p.equationValue v) :
    ¬ ∃ v, Feasible p.finiteModel.toModel v := by
  rintro ⟨v,hf⟩
  have hs : 0 ≤ p.scalarValue v := by
    unfold GroupedPacket.scalarValue
    rw [formsValue_flatten]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨fs,hfs,rfl⟩ := List.mem_map.mp hx
    apply forms_nonneg v fs (hw fs hfs)
    intro f hf'
    exact p.finiteModel.inequalities_hold v hf f.2
      (List.mem_map.mpr ⟨f,List.mem_flatten.mpr ⟨fs,hfs,hf'⟩,rfl⟩)
  have he : p.equationValue v = 0 := by
    apply forms_zero
    intro f hmem
    exact p.finiteModel.equations_hold v hf f.2 (List.mem_map.mpr ⟨f,hmem,rfl⟩)
  have hg : 0 ≤ p.gramValue v := by
    apply grouped_list_nonneg
    intro g hg
    exact p.finiteModel.grams_hold v hf g.1 (List.mem_map.mpr ⟨g,hg,rfl⟩)
  exact grouped_sound v hf.one (p.scalarValue v) (p.equationValue v) (p.gramValue v)
    c E hs he hg hE hc (hid v)

#print axioms GroupedPacket.infeasible

#print axioms grouped_list_nonneg
#print axioms FiniteModel.grams_hold
end LeanFar
