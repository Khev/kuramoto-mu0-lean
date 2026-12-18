import LeanFar.Transport

/-! PROVED: typed centered tables and forward raw-coordinate rows. Amplitude
and interval premises refer to actual moments. The data generator is untrusted. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

structure FiberKey where
  free : RawCoord
  amplitude : ℚ
  axes : List FiberAxis
  deriving DecidableEq, Repr

noncomputable def FiberKey.value (k : FiberKey) : ℝ :=
  centeredCoord s k.free (k.amplitude:ℝ) k.axes

def FiberKey.Valid (k : FiberKey) : Prop :=
  0 < k.amplitude ∧ |k.free.value s| ≤ (k.amplitude:ℝ) ∧ ∀ a ∈ k.axes, a.Valid s

lemma FiberKey.bound (k : FiberKey) (h : k.Valid s) : |k.value s| ≤ 1 := by
  exact centeredCoord_bound s k.free (by exact_mod_cast h.1) h.2.1 k.axes h.2.2

noncomputable def fiberTableValue (table : List FiberKey) (key : Nat) : ℝ :=
  if key = 2 then 1 else if 3 ≤ key then
    match table[key-3]? with
    | none => 0
    | some k => k.value s
  else 0

lemma fiberTable_one (table : List FiberKey) : fiberTableValue s table 2 = 1 := by
  simp [fiberTableValue]

lemma fiberTable_entry (table : List FiberKey) (i : Nat) (k : FiberKey)
    (h : table[i]? = some k) : fiberTableValue s table (i+3) = k.value s := by
  have hn : i+3 ≠ 2 := by omega
  simp [fiberTableValue,hn,h]

lemma fiberTable_bound (table : List FiberKey) (h : ∀ k ∈ table, k.Valid s) (i : Nat) :
    |fiberTableValue s table i| ≤ 1 := by
  unfold fiberTableValue
  split_ifs
  · norm_num
  · split
    · norm_num
    · rename_i k hk
      exact k.bound s (h k (List.mem_of_getElem? hk))
  · norm_num

/-- Permutation, conjugation and edge-swap equivalence; fully decidable on data. -/
def RawCoord.Equivalent : RawCoord → RawCoord → Prop
  | .vertex ks, .vertex ls => ks.Perm ls ∨ (ks.map Neg.neg).Perm ls
  | .edge a b ks, .edge c d ls =>
      ((a = c ∧ b = d ∨ a = d ∧ b = c) ∧ ks.Perm ls) ∨
      ((-a = c ∧ -b = d ∨ -a = d ∧ -b = c) ∧ (ks.map Neg.neg).Perm ls)
  | _, _ => False

instance (c d : RawCoord) : Decidable (c.Equivalent d) := by
  cases c <;> cases d <;> unfold RawCoord.Equivalent <;> infer_instance

lemma RawCoord.Equivalent.value_eq {c d : RawCoord} (h : c.Equivalent d) : c.value s = d.value s := by
  cases c with
  | vertex ks =>
    cases d with
    | edge _ _ _ => exact False.elim h
    | vertex ls =>
      rcases h with hp | hp
      · exact vertex_perm s hp
      · exact (vertex_neg s ks).symm.trans (vertex_perm s hp)
  | edge a b ks =>
    cases d with
    | vertex _ => exact False.elim h
    | edge c d ls =>
      rcases h with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,hp⟩ | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,hp⟩
      · exact edge_perm s a b hp
      · exact (edge_swap s a b ks).trans (edge_perm s b a hp)
      · exact (edge_neg s a b ks).symm.trans (edge_perm s (-a) (-b) hp)
      · exact (edge_neg s a b ks).symm.trans
          ((edge_swap s (-a) (-b) _).trans (edge_perm s (-b) (-a) hp))

def fiberTerms : List FiberAxis → List (ℚ × List FiberAxis)
  | [] => [(1,[])]
  | a::axes =>
    (fiberTerms axes).map (fun x => (((a.lower+a.upper)/2)*x.1,x.2)) ++
    (fiberTerms axes).map (fun x => (((a.upper-a.lower)/2)*x.1,a::x.2))

lemma fiberTerms_value (axes : List FiberAxis) (f : List FiberAxis → ℝ) :
    ((fiberTerms axes).map fun x => (x.1:ℝ)*f x.2).sum = fiberExpand axes f := by
  induction axes generalizing f with
  | nil => simp [fiberTerms,fiberExpand]
  | cons a axes ih =>
    simp only [fiberTerms,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat,mul_assoc]
    rw [List.sum_map_mul_left,List.sum_map_mul_left,ih f,ih (fun xs => f (a::xs))]
    rfl

def fiberRow (index : FiberKey → Nat) (k : FiberKey) : QLin :=
  (fiberTerms k.axes).map fun x =>
    (k.amplitude*x.1,index {k with axes := x.2})

lemma fiberRow_value (index : FiberKey → Nat) (v : Nat → ℝ) (k : FiberKey)
    (ha : k.amplitude ≠ 0) (haxes : ∀ a ∈ k.axes, a.Valid s)
    (binding : ∀ x ∈ fiberTerms k.axes, v (index {k with axes := x.2}) =
      ({k with axes := x.2}:FiberKey).value s) :
    qev v (fiberRow index k) = (localizeAxes k.free k.axes).value s := by
  unfold qev fiberRow
  simp only [List.map_map,Function.comp_def,Rat.cast_mul]
  have he : ((fiberTerms k.axes).map fun x =>
      (k.amplitude:ℝ)*(x.1:ℝ)*v (index {k with axes := x.2})).sum =
      (k.amplitude:ℝ)*((fiberTerms k.axes).map fun x =>
        (x.1:ℝ)*({k with axes := x.2}:FiberKey).value s).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [binding x hx]
    ring
  rw [he]
  change _ * ((fiberTerms k.axes).map fun x =>
    (x.1:ℝ)*centeredCoord s k.free (k.amplitude:ℝ) x.2).sum = _
  rw [fiberTerms_value]
  exact (centeredCoord_reconstruct s k.free (by exact_mod_cast ha) k.axes haxes).symm


def constantFiber : FiberKey := ⟨.vertex [],1,[]⟩
lemma constantFiber_value : constantFiber.value s = 1 := by
  simp [constantFiber,FiberKey.value,centeredCoord,RawCoord.value,marks]

def FiberMatches (table : List FiberKey) (i : Nat) (k : FiberKey) : Prop :=
  (i = 2 ∧ k = constantFiber) ∨ (3 ≤ i ∧ table[i-3]? = some k)
instance (table : List FiberKey) (i : Nat) (k : FiberKey) : Decidable (FiberMatches table i k) := by
  unfold FiberMatches
  infer_instance

lemma fiberMatches_value (table : List FiberKey) (i : Nat) (k : FiberKey)
    (h : FiberMatches table i k) : fiberTableValue s table i = k.value s := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hi,hk⟩
  · rw [fiberTable_one,constantFiber_value]
  · have hn : i-3+3 = i := by omega
    have he := fiberTable_entry s table (i-3) k hk
    rw [hn] at he
    exact he

def checkFiberBinding (table : List FiberKey) (index : FiberKey → Nat) (k : FiberKey) : Bool :=
  (fiberTerms k.axes).all fun x => decide (FiberMatches table (index {k with axes := x.2})
    {k with axes := x.2})

theorem checked_fiberRow_value (table : List FiberKey) (index : FiberKey → Nat) (k : FiberKey)
    (ha : k.amplitude ≠ 0) (haxes : ∀ a ∈ k.axes, a.Valid s)
    (hc : checkFiberBinding table index k = true) :
    qev (fiberTableValue s table) (fiberRow index k) = (localizeAxes k.free k.axes).value s := by
  apply fiberRow_value s index (fiberTableValue s table) k ha haxes
  intro x hx
  exact fiberMatches_value s table _ _ (of_decide_eq_true (List.all_eq_true.mp hc x hx))


/-- A reader table for the explicitly paired raw coordinates and forward rows. -/
def forwardTable (bindings : List (RawCoord × QLin)) (i : Nat) : QLin :=
  if i = 2 then [(1,2)] else if 3 ≤ i then
    match bindings[i-3]? with
    | none => []
    | some x => x.2
  else []

theorem forwardTable_value (bindings : List (RawCoord × QLin)) (v : Nat → ℝ)
    (hv : v 2 = 1)
    (hb : ∀ x ∈ bindings, qev v x.2 = x.1.value s) (i : Nat) :
    qev v (forwardTable bindings i) = rawTableValue s (bindings.map Prod.fst) i := by
  unfold forwardTable rawTableValue
  split_ifs with h1 h2
  · simp [qev,hv]
  · cases he : bindings[i-3]? with
    | none => simp [he,List.getElem?_map,qev]
    | some x =>
      simp only [he,List.getElem?_map,Option.map_some]
      exact hb x (List.mem_of_getElem? he)
  · rfl

#print axioms forwardTable_value
#print axioms checked_fiberRow_value
#print axioms fiberRow_value
#print axioms fiberTable_bound
end Kuramoto.Mu0.LeanFar
