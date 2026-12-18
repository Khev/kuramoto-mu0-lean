import Kuramoto.P3.PartitionWeight
open Finset
namespace Kuramoto.P3.ComponentChart
variable {V I : Type} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (lab : V → I ⊕ Bool)

def pairCount (i : I) (b : Bool) : ℕ :=
  ∑ u, ∑ v, if lab u=.inl i ∧ lab v=.inr b ∧ G.Adj u v then 1 else 0

def byPair {M : Type*} [Zero M] (f : I → Bool → M) (u v : V) : M :=
  match lab u, lab v with
  | .inl i,.inr b => if G.Adj u v then f i b else 0
  | _,_ => 0

lemma sum_byPair {M : Type*} [AddCommMonoid M] (f : I → Bool → M) :
    (∑ u, ∑ v, byPair G lab f u v)=∑ i, ∑ b, pairCount G lab i b • f i b := by
  simp only [pairCount,sum_smul]
  conv_rhs =>
    enter [2,i]; rw [sum_comm]; enter [2,u]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro v _
  cases hu : lab u <;> cases hv : lab v <;> by_cases h : G.Adj u v <;>
    simp [byPair,hu,hv,h,ite_smul,ite_and,eq_comm]

private lemma triangle {M : Type*} [AddCommMonoid M] (F : V → V → M) (hd : ∀ u, F u u=0) :
    (∑ u, ∑ v, if u<v then F u v+F v u else 0)=∑ u, ∑ v,F u v := by
  have hp (u v : V) : (if u<v then F u v+F v u else 0)=
      (if u<v then F u v else 0)+(if u<v then F v u else 0) := by split_ifs <;> simp
  simp only [hp,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  rcases lt_trichotomy u v with h|rfl|h <;> simp_all [not_lt_of_gt]

def pairTag (side : I → Bool) (i : I) (b : Bool) : (I ⊕ Bool) × (I ⊕ Bool) :=
  if side i=b then (.inr b,.inl i) else (.inl i,.inr b)

lemma count_edge_some (side : I → Bool) (q : (I⊕Bool)×(I⊕Bool)) :
    (edgeTags lab side G).count (some q)=∑ i,∑ b, pairCount G lab i b • (if q=pairTag side i b then 1 else 0 : ℕ) := by
  classical
  let f := fun i b => if q=pairTag side i b then (1:ℕ) else 0
  rw [← sum_byPair G lab f,← triangle (byPair G lab f) (fun u => by cases h : lab u <;> simp [byPair,h])]
  unfold edgeTags
  rw [Multiset.count_map]
  let pred := fun e : V×V => some q=(if e.1<e.2 ∧ G.Adj e.1 e.2 then tag (turn side (lab e.1) (lab e.2)) (lab e.1) (lab e.2) else none)
  change (univ.filter pred).card=_
  rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  by_cases hl : u<v <;> by_cases he : G.Adj u v <;> cases h : lab u <;> cases h' : lab v <;>
    simp [pred,f,byPair,hl,he,G.adj_comm v u,h,h',turn,tag,pairTag] <;> split_ifs <;> simp_all

lemma count_piece (side : I → Bool) (m : I → ℕ) (q : Option ((I⊕Bool)×(I⊕Bool))) :
    (pieceTags side m).count q=∑ i,∑ b, m i • (if q=some (pairTag side i b) then 1 else 0 : ℕ) := by
  unfold pieceTags
  have hm : ∀ (s : Finset I) (g : I → Multiset (Option ((I⊕Bool)×(I⊕Bool)))),
      (∑ i ∈ s, g i).count q=∑ i ∈ s,(g i).count q := by
    intro s g; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha,ih]
  rw [hm]; apply sum_congr rfl; intro i _
  cases h : side i <;> simp [pairTag,h,Multiset.count_replicate,eq_comm,add_comm] <;> split_ifs <;> simp_all

theorem tags_from_balance (side : I → Bool) (h : ∀ i, pairCount G lab i false=pairCount G lab i true) :
    countTags lab side (fun i => pairCount G lab i false) G := by
  let bag := edgeTags lab side G
  refine ⟨bag.count none,Multiset.ext.mpr ?_⟩
  rintro (_|q)
  · simp [bag,count_piece,Multiset.count_replicate]
  · rw [count_edge_some,Multiset.count_add,count_piece]
    simp only [Multiset.count_replicate,reduceCtorEq,if_false,add_zero,Option.some.injEq]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro b _
    cases b <;> simp [h]
end Kuramoto.P3.ComponentChart
