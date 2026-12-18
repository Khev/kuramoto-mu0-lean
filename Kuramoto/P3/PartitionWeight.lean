import Kuramoto.P3.ComponentMetric
import Kuramoto.P3.SliceJacobian
import Kuramoto.P3.SquareDegree

/-! The complete local network weight from discrete component labels and edge
counts. Rigid and stiff coordinates, mass metric, gap and analytic budgets are
constructed. The input tag multiset and count inequalities are finite data. -/
open Finset
open scoped RealInnerProductSpace
namespace Kuramoto.P3.ComponentChart

inductive Turn | forward | backward | internal deriving DecidableEq, Repr

def turn {I : Type} (side : I → Bool) : I ⊕ Bool → I ⊕ Bool → Turn
  | .inl i,.inr b => if side i=b then .backward else .forward
  | .inr b,.inl i => if side i=b then .forward else .backward
  | _,_ => .internal

def Turn.value : Turn → ℤ | .forward => 1 | .backward => -1 | .internal => 0

def tag {J : Type} (t : Turn) (i j : J) : Option (J×J) :=
  match t with | .forward => some (i,j) | .backward => some (j,i) | .internal => none

variable {V I : Type} [Fintype V] [Nonempty V] [LinearOrder V] [Fintype I] [DecidableEq I] [Nonempty I]
    (label : V → I ⊕ Bool) (side : I → Bool) (count : I → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeTags : Multiset (Option ((I⊕Bool)×(I⊕Bool))) :=
  (univ : Finset (V×V)).val.map fun (u,v) =>
    if u<v ∧ G.Adj u v then tag (turn side (label u) (label v)) (label u) (label v) else none

def pieceTags : Multiset (Option ((I⊕Bool)×(I⊕Bool))) :=
  ∑ i, (Multiset.replicate (count i) (if side i then some (.inr true,.inl i) else some (.inl i,.inr true))+
       Multiset.replicate (count i) (if side i then some (.inl i,.inr false) else some (.inr false,.inl i)))

/-- This certificate is computable from the labelled graph without real phases. -/
def countTags : Prop := ∃ n, edgeTags label side G=pieceTags side count+Multiset.replicate n none

private lemma census_of_tags (surj : Function.Surjective label) (p : V → ℝ)
    (hp : ∀ i j, G.Adj i j → Real.sin (p i-p j)=((turn side (label i) (label j)).value : ℝ))
    (htags : countTags label side count G) :
    (pieces label surj side count).Census
      (graphFrame G p (fun i => crow label surj (label i)) (wrow label)) := by
  let C := crow label surj
  let A := pieces label surj side count
  let F := graphFrame G p (fun i => C (label i)) (wrow label)
  let f : Option ((I⊕Bool)×(I⊕Bool)) → rigid label := fun o =>
    match o with | some (i,j) => C i-C j | none => 0
  obtain ⟨n,hn⟩ := htags
  refine ⟨n,?_⟩
  have hedge : (edgeTags label side G).map f=(univ : Finset (V×V)).val.map F.signedRow := by
    unfold edgeTags
    rw [Multiset.map_map]
    congr 1; funext e
    obtain ⟨u,v⟩ := e
    by_cases h : u<v ∧ G.Adj u v
    · have h0 := hp u v h.2
      cases h1 : turn side (label u) (label v) <;>
        simp [F,graphFrame,EdgeFrame.signedRow,h,f,h0,h1,tag,Turn.value]
    · simp [F,graphFrame,EdgeFrame.signedRow,h,f]
  have hp' (i : I) :
      f (if side i then some (.inr true,.inl i) else some (.inl i,.inr true))=A.plusRow i := by
    have hs : A.axis+A.offset i=A.row i-A.rowD := by unfold SquarePieces.axis SquarePieces.offset; module
    change _ = -A.sign i • (A.axis+A.offset i)
    rw [hs]; cases h : side i <;> simp [A,pieces,SquarePieces.sign,h,f,C]
  have hm' (i : I) :
      f (if side i then some (.inl i,.inr false) else some (.inr false,.inl i))=A.minusRow i := by
    have hs : A.axis-A.offset i=A.rowB-A.row i := by unfold SquarePieces.axis SquarePieces.offset; module
    change _ = -A.sign i • (A.axis-A.offset i)
    rw [hs]; cases h : side i <;> simp [A,pieces,SquarePieces.sign,h,f,C]
  have hpiece : (pieceTags side count).map f=A.rowBag := by
    unfold pieceTags SquarePieces.rowBag
    change (Multiset.mapAddMonoidHom f) _=_
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    simp only [Multiset.mapAddMonoidHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Multiset.map_add,Multiset.map_replicate,hp',hm']
    rfl
  rw [← hedge,hn,Multiset.map_add,Multiset.map_replicate,hpiece]

/-- A graph partition witness has no vector spaces, evolving-slice estimates
or derivatives among its fields. The degree-based coefficient theorem can
also be used in place of the finite rational coefficient check. -/
structure PartitionData (p : V → ℝ) : Prop where
  onto : Function.Surjective label
  internal : ∀ i j, G.Adj i j → Real.cos (p i-p j)=1 → label i=label j
  connected : ∀ i j, label i=label j →
      Relation.ReflTransGen (fun u v => G.Adj u v ∧ Real.cos (p u-p v)=1) i j
  turns : ∀ i j, G.Adj i j → Real.sin (p i-p j)=((turn side (label i) (label j)).value : ℝ)
  tags : countTags label side count G
  positive : ∀ i, 0 < count i
  balanced : ∑ i, (if side i then (1:ℝ) else -1)*(count i : ℝ)=0
  coeff : ∀ i, (if side i then (1:ℝ) else -1)*
    (∑ j, (if side j then (1:ℝ) else -1)*((count j : ℝ)*(size label (.inl j))⁻¹)) ≤
    (13/9)*((count i : ℝ)*(size label (.inl i))⁻¹)

theorem data_from_partition (p : V → ℝ) (d : PartitionData label side count G p) :
    SquareWeightData G p (fun i => crow label d.onto (label i)) (wrow label)
      (pieces label d.onto side count) where
  rowC i := c_norm label d.onto _
  rowW := w_norm label
  internal i j ha hh := congrArg _ (d.internal i j ha hh)
  kernel := kernel_from_components p label d.connected
  reconstruct := reconstruct label d.onto p
  census := census_of_tags label side count G d.onto p d.turns d.tags
  balance := d.balanced
  metric := piece_metric label d.onto side count
  rowD i := pair_dist label d.onto _ _ (by simp)
  rowB i := by simpa only [pieces,add_comm] using pair_dist label d.onto (.inr false) (.inl i) (by simp)
  separates := pieces_separate label d.onto side count
  count_pos := d.positive
  inv_pos _ := inv_pos.mpr (size_pos label d.onto _)
  invB_pos := inv_pos.mpr (size_pos label d.onto _)
  invD_pos := inv_pos.mpr (size_pos label d.onto _)
  coeff := d.coeff

#print axioms data_from_partition
end Kuramoto.P3.ComponentChart
