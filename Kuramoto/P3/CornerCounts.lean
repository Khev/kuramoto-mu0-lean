import Kuramoto.P3.CornerClasses
open Finset
namespace Kuramoto.P3.CornerColor
variable {V : Type} [Fintype V] {p : V → ℝ} (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

def group (k : FourCorner) := univ.filter (fun i => D.color i=k)
noncomputable def verts (c : D.Comp G) := univ.filter (fun i => D.comp G i=c)
noncomputable def members (k : FourCorner) := univ.filter (fun i => D.loc G i=k)
def links (i : V) (b : Bool) := univ.filter fun j => G.Adj i j ∧ D.color j=(!(D.color i).1,b)

lemma links_balance (heq : IsEquilibrium G p) (i : V) : (D.links G i false).card=(D.links G i true).card := by
  classical
  let t : ℝ := (FourCorner.sd (!(D.color i).1,false) (D.color i) : ℝ)
  have ht : t≠0 := by rcases h : D.color i with ⟨a,b⟩; cases a <;> cases b <;> norm_num [t,h,FourCorner.sd,FourCorner.c,FourCorner.s]
  have h (j) : (if G.Adj i j then Real.sin (p j-p i) else 0)=
      (if j∈D.links G i false then t else 0)-(if j∈D.links G i true then t else 0) := by
    rw [D.sin_eq]
    by_cases ha : G.Adj i j
    · rcases h1 : D.color i with ⟨a,b⟩; rcases h2 : D.color j with ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> norm_num [ha,t,links,h1,h2,FourCorner.sd,FourCorner.c,FourCorner.s]
    · simp [ha,links]
  have hh := heq i
  unfold field at hh
  simp only [h,sum_sub_distrib] at hh
  have sumif (f : Finset V) : (∑ j : V, if j ∈ f then t else 0)=(f.card:ℝ)*t := by
    classical
    rw [← sum_filter]; simp
  rw [sumif,sumif,← sub_mul] at hh
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ht))

lemma links_cap (i : V) (b : Bool) : (D.links G i b).card ≤ (D.group (!(D.color i).1,b)).card := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩

lemma vertex_degree (hf : IsFlat G p) (hs : IsSquare p) (i : V) :
    G.minDegree+1 ≤ (D.verts G (D.comp G i)).card+2*(D.links G i false).card := by
  classical
  have hsub : insert i (G.neighborFinset i) ⊆
      D.verts G (D.comp G i) ∪ D.links G i false ∪ D.links G i true := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp [verts]
    have ha := (G.mem_neighborFinset i j).mp hj
    rcases D.adjacent_cases G hf hs ha with hc|hc
    · simp [verts,hc]
    · rcases h1 : D.color i with ⟨a,b⟩; rcases h2 : D.color j with ⟨c,d⟩
      cases a <;> cases c <;> cases d <;> simp_all [links]
  have h1 := card_le_card hsub
  have h2 := card_union_le (D.verts G (D.comp G i) ∪ D.links G i false) (D.links G i true)
  have h3 := card_union_le (D.verts G (D.comp G i)) (D.links G i false)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at h1
  have hd := G.minDegree_le_degree i
  have he := D.links_balance G hf.1 i
  omega

lemma sum_mass (k : FourCorner) :
    (∑ c ∈ D.members G k, (D.verts G c).card)=(D.group k).card := by
  classical
  have hh := card_eq_sum_card_fiberwise (f := D.comp G) (s := D.group k) (t := D.members G k)
    (fun i hi => by simpa [members,loc_comp,group] using hi)
  rw [hh]
  apply sum_congr rfl
  intro c hc
  congr 1; ext i
  simp only [verts,group,mem_filter,mem_univ,true_and]
  constructor
  · intro h; exact ⟨by simpa [← h,loc_comp,members] using hc,h⟩
  · exact And.right

lemma group_total :
    (D.group (false,false)).card+(D.group (false,true)).card+
    (D.group (true,false)).card+(D.group (true,true)).card=Fintype.card V := by
  have hh := card_eq_sum_card_fiberwise (f := D.color) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  simpa [group,Fintype.sum_prod_type,add_comm,add_left_comm,add_assoc] using hh.symm

lemma group_upper {μ : ℝ} (hμ : 1/2 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) (k : FourCorner) :
    ((D.group k).card:ℝ) ≤ (1-μ)*Fintype.card V := by
  obtain ⟨i,hi⟩ := D.onto k
  have hh : D.group k=cornerGroup p i := by
    ext j; simp [group,← hi,D.cos_one]
  rw [hh]; exact cornerGroup_upper G hμ hG hf hs hn i

lemma count_mass_pos (c : D.Comp G) : 0 < (D.verts G c).card := by
  obtain ⟨i,hi⟩ := D.comp_onto G c
  exact card_pos.mpr ⟨i,by simp [verts,hi]⟩

lemma member_nonempty (k : FourCorner) : (D.members G k).Nonempty := by
  obtain ⟨c,h⟩ := D.loc_onto G k
  exact ⟨c,by simp [members,h]⟩

end Kuramoto.P3.CornerColor
