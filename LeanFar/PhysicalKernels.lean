import LeanFar.PhysicalForms

/-! PROVED: finite Fourier PSD recipes. Each atom is a physical Gram theorem;
all localizers will be attached through proved nonnegative scalar recipes. -/
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace Kuramoto.Far
variable {F G : Type} {H : F → F → ℝ}
lemma qf_weight (w : F → ℝ) (l : List (F × ℝ)) :
    qf (fun i j => w i*w j*H i j) l =
      qf H (l.map fun t => (t.1,t.2*w t.1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [qf,List.map_cons,List.map_map,Function.comp_def,ih]
    have he : (l.map fun x => a.2*x.2*(w a.1*w x.1*H a.1 x.1)).sum =
        (l.map fun x => a.2*w a.1*(x.2*w x.1)*H a.1 x.1).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      ring
    rw [he]
    ring
lemma PSDk.weight (h : PSDk H) (w : F → ℝ) : PSDk (fun i j => w i*w j*H i j) := by
  intro l
  rw [qf_weight]
  exact h _
end Kuramoto.Far

namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar ComplexConjugate
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure NodeFeature where
  frequency : Int
  marks : List Int
  deriving DecidableEq, Repr
structure EdgeFeature where
  first : Int
  second : Int
  marks : List Int
  deriving DecidableEq, Repr

def crossMarks (a b : List Int) : List Int := a.map Neg.neg ++ b
lemma crossMarks_value (a b : List Int) :
    marks s (crossMarks a b) = conj (marks s a)*marks s b := by
  rw [crossMarks,marks_append,← marks_conj]

def phaseForm (f g : List Int) : RawForm := [(1,.vertex (crossMarks f g))]
def nodeForm (f g : NodeFeature) : RawForm :=
  [(1,.vertex ((g.frequency-f.frequency)::crossMarks f.marks g.marks))]
def degreeForm (mu : ℚ) (f g : NodeFeature) : RawForm :=
  [(1,.edge (g.frequency-f.frequency) 0 (crossMarks f.marks g.marks)),
    (-mu,.vertex ((g.frequency-f.frequency)::crossMarks f.marks g.marks))]
def hessianForm (f g : NodeFeature) : RawForm :=
  [(1/2,.edge (g.frequency-f.frequency+1) (-1) (crossMarks f.marks g.marks)),
   (1/2,.edge (g.frequency-f.frequency-1) 1 (crossMarks f.marks g.marks)),
   (-1/2,.edge (-f.frequency+1) (g.frequency-1) (crossMarks f.marks g.marks)),
   (-1/2,.edge (-f.frequency-1) (g.frequency+1) (crossMarks f.marks g.marks))]

def edgeForm (complement : Bool) (a b : Int) (ms : List Int) : RawForm :=
  if complement then [(1,.vertex (a::b::ms)),(-1,.edge a b ms)]
  else [(1,.edge a b ms)]
def capacityForm (complement odd : Bool) (f g : EdgeFeature) : RawForm :=
  formScale (1/2) (edgeForm complement (g.first-f.first) (g.second-f.second)
    (crossMarks f.marks g.marks)) ++
  formScale (if odd then -1/2 else 1/2)
    (edgeForm complement (g.second-f.first) (g.first-f.second) (crossMarks f.marks g.marks))

lemma phaseForm_value (f g : List Int) : formValue s (phaseForm f g) =
    (conj (marks s f)*marks s g).re := by
  simp [phaseForm,formValue,RawCoord.value,crossMarks_value]
lemma nodeForm_value (f g : NodeFeature) : formValue s (nodeForm f g) =
    markedPhase s (f.frequency,marks s f.marks) (g.frequency,marks s g.marks) := by
  simp [nodeForm,formValue,RawCoord.value,marks_cons,crossMarks_value,markedPhase]
lemma degreeForm_value (mu : ℚ) (f g : NodeFeature) : formValue s (degreeForm mu f g) =
    markedDegree s (mu:ℝ) (f.frequency,marks s f.marks) (g.frequency,marks s g.marks) := by
  simp [degreeForm,formValue,RawCoord.value,marks_cons,crossMarks_value,markedDegree]
  <;> ring
lemma hessianForm_value (f g : NodeFeature) : formValue s (hessianForm f g) =
    (1/2:ℝ)*markedHessian s (f.frequency,marks s f.marks) (g.frequency,marks s g.marks) := by
  simp only [hessianForm,formValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    RawCoord.value,crossMarks_value,Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    markedHessian,add_mul,sub_mul,Complex.add_re,Complex.sub_re]
  ring
lemma edgeForm_value (comp : Bool) (a b : Int) (ms : List Int) :
    formValue s (edgeForm comp a b ms) =
      (s.NB (if comp then (fun u v => 1-s.A u v) else s.A) a b*marks s ms).re := by
  cases comp <;> simp [edgeForm,formValue,RawCoord.value,marks_cons,Far.St.NB_sub,
    Far.St.NB_one,← Far.St.N_eq_NB,sub_mul,Complex.sub_re,mul_assoc] <;> ring
lemma capacityForm_value (comp odd : Bool) (f g : EdgeFeature) :
    formValue s (capacityForm comp odd f g) = (1/2:ℝ)*
      markedCapacity s (if comp then (fun u v => 1-s.A u v) else s.A)
        (if odd then -1 else 1) (f.first,f.second,marks s f.marks)
          (g.first,g.second,marks s g.marks) := by
  rw [capacityForm,formValue_append,formValue_scale,formValue_scale,
    edgeForm_value,edgeForm_value,crossMarks_value]
  cases odd <;> simp [markedCapacity] <;> ring

inductive GramAtom where
  | phase (features : List (List Int))
  | node (features : List NodeFeature)
  | degree (features : List NodeFeature)
  | hessian (features : List NodeFeature)
  | capacity (complement odd : Bool) (features : List EdgeFeature)
  deriving DecidableEq, Repr

def GramAtom.form : GramAtom → Nat → Nat → RawForm
  | .phase fs, i,j => phaseForm (fs.getD i []) (fs.getD j [])
  | .node fs, i,j => nodeForm (fs.getD i ⟨0,[]⟩) (fs.getD j ⟨0,[]⟩)
  | .degree fs, i,j => degreeForm (6929/10000) (fs.getD i ⟨0,[]⟩) (fs.getD j ⟨0,[]⟩)
  | .hessian fs, i,j => hessianForm (fs.getD i ⟨0,[]⟩) (fs.getD j ⟨0,[]⟩)
  | .capacity comp odd fs, i,j => capacityForm comp odd
      (fs.getD i ⟨0,0,[]⟩) (fs.getD j ⟨0,0,[]⟩)

lemma GramAtom.psd (a : GramAtom) (hd : DegreeGE s (6929/10000:ℝ)) :
    Far.PSDk (fun i j => formValue s (a.form i j)) := by
  cases a with
  | phase fs =>
    simpa only [GramAtom.form,phaseForm_value] using
      phase_psd (fun i => marks s (fs.getD i []))
  | node fs =>
    simp only [GramAtom.form,nodeForm_value]
    exact (markedPhase_psd s).comap (fun i =>
      ((fs.getD i ⟨0,[]⟩).frequency,marks s (fs.getD i ⟨0,[]⟩).marks))
  | degree fs =>
    simp only [GramAtom.form,degreeForm_value]
    exact (markedDegree_psd s (6929/10000:ℚ) (by
      norm_num only [Rat.cast_div,Rat.cast_ofNat]
      exact degree_sum s hd)).comap (fun i =>
        ((fs.getD i ⟨0,[]⟩).frequency,marks s (fs.getD i ⟨0,[]⟩).marks))
  | hessian fs =>
    simp only [GramAtom.form,hessianForm_value]
    exact ((markedHessian_psd s).comap (fun i =>
      ((fs.getD i ⟨0,[]⟩).frequency,marks s (fs.getD i ⟨0,[]⟩).marks))).smul (by norm_num)
  | capacity comp odd fs =>
    simp only [GramAtom.form,capacityForm_value]
    have hB : ∀ u v, (if comp then (fun u v => 1-s.A u v) else s.A) u v =
        (if comp then (fun u v => 1-s.A u v) else s.A) v u := by
      intro u v
      cases comp <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [s.symm u v]
    have h0 : ∀ u v, 0 ≤ (if comp then (fun u v => 1-s.A u v) else s.A) u v := by
      intro u v
      cases comp
      · exact s.nonneg u v
      · exact sub_nonneg.mpr (s.le_one u v)
    have hp : (if odd then (-1:ℝ) else 1)*(if odd then (-1:ℝ) else 1) = 1 := by
      cases odd <;> norm_num
    exact ((markedCapacity_psd s (if comp then (fun u v => 1-s.A u v) else s.A) hB h0 (if odd then -1 else 1) hp).comap (fun i =>
      ((fs.getD i ⟨0,0,[]⟩).first,(fs.getD i ⟨0,0,[]⟩).second,
        marks s (fs.getD i ⟨0,0,[]⟩).marks))).smul (by norm_num)

/-- Cutting a finite feature bank pads with zero, preserving every real quadratic form. -/
def cutForm (n : Nat) (H : Nat → Nat → RawForm) (i j : Nat) : RawForm :=
  if i < n ∧ j < n then H i j else []
lemma cutForm_psd (n : Nat) (H : Nat → Nat → RawForm)
    (h : Far.PSDk (fun i j => formValue s (H i j))) :
    Far.PSDk (fun i j => formValue s (cutForm n H i j)) := by
  have hp := h.weight (fun i => if i < n then 1 else 0)
  have he : (fun i j => formValue s (cutForm n H i j)) =
      (fun i j => (if i < n then 1 else 0)*(if j < n then 1 else 0)*formValue s (H i j)) := by
    funext i j
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [cutForm,hi,hj,formValue]
  rw [he]
  exact hp

#print axioms GramAtom.psd
#print axioms cutForm_psd
end Kuramoto.Mu0.LeanFar
