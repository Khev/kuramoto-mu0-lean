import LeanBench.SortedSound
import Kuramoto.Far.Moments

/-! PROVED: exact SDP/Farkas soundness over arbitrary real coordinates.
This file proves the algebraic implication, not the validity of a raw moment model. -/
namespace LeanFar
open LeanBench LeanBench.Sound

abbrev Feature := Nat × Int
abbrev Kernel := Nat → Nat → Lin

noncomputable def kernelValue (v : Nat → ℝ) (H : Kernel) : Nat → Nat → ℝ :=
  fun i j => ev v (H i j)

/-- Integer factors are cast to the real coefficients of the inherited quadratic form. -/
noncomputable def quadratic (v : Nat → ℝ) (H : Kernel) (w : List Feature) : ℝ :=
  Kuramoto.Far.qf (kernelValue v H) (w.map fun x => (x.1,(x.2:ℝ)))

def cross (H : Kernel) (a : Feature) (ws : List Feature) : List (Int × Lin) :=
  ws.map fun b => (2*a.2*b.2,H a.1 b.1)

def expandQuad (H : Kernel) : List Feature → List (Int × Lin)
  | [] => []
  | a :: ws => (a.2*a.2,H a.1 a.1) :: cross H a ws ++ expandQuad H ws

lemma formsValue_append (v : Nat → ℝ) (a b : List (Int × Lin)) :
    formsValue v (a++b) = formsValue v a + formsValue v b := by
  induction a with
  | nil => simp [formsValue]
  | cons a as ih => simp only [List.cons_append,formsValue,ih]; ring

lemma cross_value (v : Nat → ℝ) (H : Kernel) (a : Feature) (ws : List Feature) :
    formsValue v (cross H a ws) =
      2 * ((ws.map fun b => (a.2:ℝ)*(b.2:ℝ)*kernelValue v H a.1 b.1).sum) := by
  induction ws with
  | nil => simp [cross,formsValue]
  | cons b ws ih =>
    simp only [cross,List.map_cons,formsValue,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Int.cast_mul,Int.cast_ofNat,kernelValue]
    ring

/-- PROVED: the displayed integer expansion is exactly the real quadratic form. -/
lemma expandQuad_value (v : Nat → ℝ) (H : Kernel) (w : List Feature) :
    formsValue v (expandQuad H w) = quadratic v H w := by
  induction w with
  | nil => simp [expandQuad,formsValue,quadratic,Kuramoto.Far.qf]
  | cons a ws ih =>
    simp only [expandQuad, List.cons_append, formsValue]
    rw [formsValue_append,cross_value,ih]
    simp only [quadratic,List.map_cons,Kuramoto.Far.qf,List.map_map,Function.comp_def,
      Int.cast_mul]
    dsimp [kernelValue]
    ring

/-- Necessary model conditions. `gram` is PSD for all real feature coefficients. -/
structure Model where
  equations : Nat → Lin
  inequalities : Nat → Lin
  grams : Nat → Kernel

structure Feasible (m : Model) (v : Nat → ℝ) : Prop where
  one : v 2 = 1
  equations : ∀ i, ev v (m.equations i) = 0
  inequalities : ∀ i, 0 ≤ ev v (m.inequalities i)
  grams : ∀ i, Kuramoto.Far.PSDk (kernelValue v (m.grams i))

inductive Term where
  | scalar (i : Nat) (weight : Nat)
  | equation (i : Nat) (weight : Int)
  | gram (i : Nat) (weight : Nat) (factor : List Feature)

def scaleForms (c : Int) (rs : List (Int × Lin)) : List (Int × Lin) :=
  rs.map fun r => (c*r.1,r.2)

lemma scaleForms_value (v : Nat → ℝ) (c : Int) (rs : List (Int × Lin)) :
    formsValue v (scaleForms c rs) = (c:ℝ)*formsValue v rs := by
  induction rs with
  | nil => simp [scaleForms,formsValue]
  | cons r rs ih =>
    simp only [scaleForms,List.map_cons,formsValue] at ih ⊢
    rw [ih]
    push_cast
    ring

def termForms (m : Model) : Term → List (Int × Lin)
  | .scalar i w => [(w,m.inequalities i)]
  | .equation i w => [(w,m.equations i)]
  | .gram i w f => scaleForms w (expandQuad (m.grams i) f)

lemma term_nonneg (m : Model) (v : Nat → ℝ) (hf : Feasible m v) (t : Term) :
    0 ≤ formsValue v (termForms m t) := by
  cases t with
  | scalar i w =>
    simpa [termForms,formsValue] using mul_nonneg (Nat.cast_nonneg w) (hf.inequalities i)
  | equation i w => simp [termForms,formsValue,hf.equations]
  | gram i w f =>
    rw [termForms,scaleForms_value,expandQuad_value]
    exact mul_nonneg (by positivity) (hf.grams i _)

def certificateForms (m : Model) (ts : List Term) : List (Int × Lin) :=
  ts.flatMap (termForms m)

lemma certificate_nonneg (m : Model) (v : Nat → ℝ) (hf : Feasible m v) (ts : List Term) :
    0 ≤ formsValue v (certificateForms m ts) := by
  induction ts with
  | nil => simp [certificateForms,formsValue]
  | cons t ts ih =>
    rw [certificateForms,List.flatMap_cons,formsValue_append]
    exact add_nonneg (term_nonneg m v hf t) ih

/-- PROVED: exact dual acceptance excludes the entire relaxation, with no numerical oracle. -/
theorem certificate_sound (m : Model) (ts : List Term) (c : Int) (hc : c < 0)
    (hcheck : LeanBench.checkForms [(c,2)] (certificateForms m ts) = true) :
    ¬ ∃ v, Feasible m v := by
  rintro ⟨v,hf⟩
  have he := checkForms_sound v [(c,2)] (certificateForms m ts) hcheck
  have hn := certificate_nonneg m v hf ts
  simp only [ev_cons,ev_nil,hf.one,mul_one,add_zero] at he
  have hc' : (c:ℝ) < 0 := by exact_mod_cast hc
  linarith

/-- A checked identity may instead be assembled from independently checked chunks. -/
theorem assembled_sound (m : Model) (ts : List Term) (c : Int) (hc : c < 0)
    (hid : ∀ v : Nat → ℝ, ev v [(c,2)] = formsValue v (certificateForms m ts)) :
    ¬ ∃ v, Feasible m v := by
  rintro ⟨v,hf⟩
  have he := hid v
  have hn := certificate_nonneg m v hf ts
  simp only [ev_cons,ev_nil,hf.one,mul_one,add_zero] at he
  have hc' : (c:ℝ) < 0 := by exact_mod_cast hc
  linarith

#print axioms certificate_sound
#print axioms assembled_sound
end LeanFar
