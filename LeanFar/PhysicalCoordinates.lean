import LeanFar.PhysicalRecipes
import LeanFar.Amplitude

/-! PROVED: a finite numeric amplitude/fiber certificate constructs the physical
coordinate assignment and its full affine raw-table binding. No arbitrary
coordinate assignment or graph-valued proof field occurs in this certificate. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure AmplitudePlan where
  first : ℚ
  second : ℚ
  error : ℚ
  deriving DecidableEq, Repr

def AmplitudePlan.Valid (p : AmplitudePlan) (box : MomentBox) : Prop :=
  0 ≤ p.first ∧ 0 ≤ p.second ∧ 0 ≤ p.error ∧
    (box 1).2 ≤ p.first^2 ∧ (box 2).2 ≤ p.second^2 ∧ 1-(box 4).1 ≤ p.error^2
instance (p : AmplitudePlan) (box : MomentBox) : Decidable (p.Valid box) := by
  unfold AmplitudePlan.Valid
  infer_instance

lemma AmplitudePlan.bounds (p : AmplitudePlan) (box : MomentBox)
    (hp : p.Valid box) (hb : BoxHolds s box) :
    ‖s.rho 1‖ ≤ (p.first:ℝ) ∧ ‖s.rho 2‖ ≤ (p.second:ℝ) ∧
      Real.sqrt (D4 s.θ) ≤ (p.error:ℝ) := by
  have h1 : (0:ℝ) ≤ p.first := by exact_mod_cast hp.1
  have h2 : (0:ℝ) ≤ p.second := by exact_mod_cast hp.2.1
  have he : (0:ℝ) ≤ p.error := by exact_mod_cast hp.2.2.1
  have h1s : ((box 1).2:ℝ) ≤ (p.first:ℝ)^2 := by exact_mod_cast hp.2.2.2.1
  have h2s : ((box 2).2:ℝ) ≤ (p.second:ℝ)^2 := by exact_mod_cast hp.2.2.2.2.1
  have hes : 1-((box 4).1:ℝ) ≤ (p.error:ℝ)^2 := by exact_mod_cast hp.2.2.2.2.2
  refine ⟨norm_le_of_invariant s h1 ((hb 1).2.trans h1s),
    norm_le_of_invariant s h2 ((hb 2).2.trans h2s),?_⟩
  apply sqrt_defect_le s he
  change 1-invariant s 4 ≤ _
  linarith only [(hb 4).1,hes]

inductive FrequencyCap where
  | unit (k : Int)
  | anchor (a t : Int)
  | weaken (upper : ℚ) (c : FrequencyCap)
  deriving DecidableEq, Repr

def FrequencyCap.frequency : FrequencyCap → Int
  | .unit k => k
  | .anchor a t => a+4*t
  | .weaken _ c => c.frequency

def FrequencyCap.bound (p : AmplitudePlan) : FrequencyCap → ℚ
  | .unit _ => 1
  | .anchor a t => (if a = 0 then 1 else if a.natAbs = 1 then p.first else p.second)+
      (t.natAbs:ℚ)*p.error
  | .weaken upper _ => upper

def FrequencyCap.Valid (p : AmplitudePlan) : FrequencyCap → Prop
  | .unit _ => True
  | .anchor a _ => a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2
  | .weaken upper c => c.Valid p ∧ c.bound p ≤ upper
instance frequencyValidDecidable (p : AmplitudePlan) : (c : FrequencyCap) → Decidable (c.Valid p)
  | .unit _ => isTrue trivial
  | .anchor a t => inferInstanceAs (Decidable (a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2))
  | .weaken upper c => by
    haveI := frequencyValidDecidable p c
    change Decidable (c.Valid p ∧ c.bound p ≤ upper)
    infer_instance

lemma FrequencyCap.sound (p : AmplitudePlan) (box : MomentBox) (hp : p.Valid box)
    (hb : BoxHolds s box) (c : FrequencyCap) (hc : c.Valid p) :
    ‖s.rho c.frequency‖ ≤ (c.bound p:ℝ) := by
  have h := p.bounds s box hp hb
  induction c with
  | unit k => exact s.norm_rho_le k
  | anchor a t =>
    have ht := signed_anchor_cap s h.1 h.2.1 h.2.2 a t hc
    by_cases h0 : a = 0 <;> by_cases h1 : a.natAbs = 1 <;>
      simpa [FrequencyCap.frequency,FrequencyCap.bound,baseAmplitude,h0,h1] using ht
  | weaken upper c ih =>
    exact (ih hc.1).trans (by exact_mod_cast hc.2)

def AxisCertificate (box : MomentBox) (a : FiberAxis) : Prop :=
  a.lower < a.upper ∧ a.lower ≤ (box a.harmonic).1 ∧ (box a.harmonic).2 ≤ a.upper
instance (box : MomentBox) (a : FiberAxis) : Decidable (AxisCertificate box a) := by
  unfold AxisCertificate
  infer_instance
lemma AxisCertificate.sound (box : MomentBox) (a : FiberAxis)
    (h : AxisCertificate box a) (hb : BoxHolds s box) : a.Valid s := by
  have hl : (a.lower:ℝ) ≤ ((box a.harmonic).1:ℝ) := by exact_mod_cast h.2.1
  have hu : ((box a.harmonic).2:ℝ) ≤ (a.upper:ℝ) := by exact_mod_cast h.2.2
  exact ⟨by exact_mod_cast h.1,hl.trans (hb a.harmonic).1,(hb a.harmonic).2.trans hu⟩

structure FiberCertificate (p : AmplitudePlan) (box : MomentBox) (k : FiberKey) where
  caps : Int → FrequencyCap
  frequency : ∀ m ∈ k.free.freeMarks, (caps m).frequency = m
  valid : ∀ m ∈ k.free.freeMarks, (caps m).Valid p
  product : (k.free.freeMarks.map fun m => (caps m).bound p).prod ≤ k.amplitude
  positive : 0 < k.amplitude
  axes : ∀ a ∈ k.axes, AxisCertificate box a

lemma FiberCertificate.sound (p : AmplitudePlan) (box : MomentBox) (k : FiberKey)
    (c : FiberCertificate p box k) (hp : p.Valid box) (hb : BoxHolds s box) : k.Valid s := by
  have hcap (m : Int) (hm : m ∈ k.free.freeMarks) :
      ‖s.rho m‖ ≤ ((c.caps m).bound p:ℝ) := by
    have ht := (c.caps m).sound s p box hp hb (c.valid m hm)
    rw [c.frequency m hm] at ht
    exact ht
  have ht := rawCoord_amplitude s k.free (fun m => ((c.caps m).bound p:ℝ)) hcap
  have hprod : (k.free.freeMarks.map fun m => ((c.caps m).bound p:ℝ)).prod ≤
      (k.amplitude:ℝ) := by
    have hq : ((k.free.freeMarks.map fun m => (c.caps m).bound p).prod:ℝ) ≤
        (k.amplitude:ℝ) := by exact_mod_cast c.product
    simpa only [Rat.cast_list_prod,List.map_map,Function.comp_def] using hq
  refine ⟨c.positive,?_,fun a ha => (c.axes a ha).sound s box a hb⟩
  cases hk : k.free <;> simp only [hk,RawCoord.freeMarks] at ht hprod ⊢ <;>
    exact ht.trans hprod

/-- Every forward row is reconstructed from actual centered coordinates and
checked against the archived raw name, allowing zeros/conjugations/permutations. -/
structure ForwardCertificate (fibers : List FiberKey) (box : MomentBox)
    (raw : RawCoord) (row : QLin) where
  key : FiberKey
  index : FiberKey → Nat
  positive : 0 < key.amplitude
  axes : ∀ a ∈ key.axes, AxisCertificate box a
  binding : checkFiberBinding fibers index key = true
  coefficients : checkQEq row (fiberRow index key) = true
  rawBinding : (localizeAxes key.free key.axes).Same raw

lemma ForwardCertificate.sound (fibers : List FiberKey) (box : MomentBox)
    (raw : RawCoord) (row : QLin) (c : ForwardCertificate fibers box raw row)
    (hb : BoxHolds s box) : qev (fiberTableValue s fibers) row = raw.value s := by
  rw [checkQEq_sound _ _ c.coefficients]
  rw [checked_fiberRow_value s fibers c.index c.key (ne_of_gt c.positive)
    (fun a ha => (c.axes a ha).sound s box a hb) c.binding]
  exact c.rawBinding.value_eq s

structure PhysicalCoordinates (box : MomentBox) where
  plan : AmplitudePlan
  planValid : plan.Valid box
  fibers : List FiberKey
  fiberCertificates : ∀ k ∈ fibers, FiberCertificate plan box k
  bindings : List (RawCoord × QLin)
  forwardCertificates : ∀ x ∈ bindings, ForwardCertificate fibers box x.1 x.2

lemma PhysicalCoordinates.bound (box : MomentBox) (c : PhysicalCoordinates box)
    (hb : BoxHolds s box) (i : Nat) : |fiberTableValue s c.fibers i| ≤ 1 := by
  apply fiberTable_bound
  intro k hk
  exact (c.fiberCertificates k hk).sound s c.plan box k c.planValid hb
lemma PhysicalCoordinates.binding (box : MomentBox) (c : PhysicalCoordinates box)
    (hb : BoxHolds s box) (i : Nat) :
    qev (fiberTableValue s c.fibers) (forwardTable c.bindings i) =
      rawTableValue s (c.bindings.map Prod.fst) i := by
  apply forwardTable_value s c.bindings _ (fiberTable_one s c.fibers)
  intro x hx
  exact (c.forwardCertificates x hx).sound s c.fibers box x.1 x.2 hb

#print axioms PhysicalCoordinates.bound
#print axioms PhysicalCoordinates.binding
end Kuramoto.Mu0.LeanFar
