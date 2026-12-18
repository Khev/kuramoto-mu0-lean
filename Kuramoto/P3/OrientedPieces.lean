import Kuramoto.P3.DenseCorners
open Finset
namespace Kuramoto.P3.CornerColor
variable {V : Type} [Fintype V] [Nonempty V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]
def Joined (k : FourCorner) : Prop := ∀ u v, D.color u=k → D.color v=k → D.path G u v

lemma joined_iff (k) : D.Joined G k ↔ (D.members G k).card ≤ 1 := by
  rw [card_le_one]
  constructor
  · intro h a ha b hb
    obtain ⟨u,rfl⟩ := D.comp_onto G a
    obtain ⟨v,rfl⟩ := D.comp_onto G b
    exact (D.comp_eq G).2 (h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  · intro h u v hu hv
    exact (D.comp_eq G).1 (h (D.comp G u) (by simp [members,loc_comp,hu]) (D.comp G v) (by simp [members,loc_comp,hv]))

lemma rotate_path {u v : V} (h : D.path G u v) : D.rotate.path G u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,congrArg FourCorner.rot h.2⟩

include D in
theorem orient_color {μ : ℝ} (hμ : 5/8 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) : ∃ T : CornerColor p, ∀ b, T.Joined G (true,b) := by
  by_cases h : ∀ b, D.Joined G (true,b)
  · exact ⟨D,h⟩
  push_neg at h
  obtain ⟨d,hd⟩ := h
  rw [D.joined_iff] at hd
  have h1 (b : Bool) := (D.joined_iff G (false,b)).2 (D.adjacent_cannot_split G hμ hG hf hs true d b (lt_of_not_ge hd))
  refine ⟨D.rotate,?_⟩
  intro b u v hu hv
  have inv (i : V) (h : D.rotate.color i=(true,b)) : D.color i=(false,!b) := by
    rcases hi : D.color i with ⟨x,y⟩
    change (D.color i).rot=(true,b) at h
    cases x <;> cases y <;> cases b <;> simp_all [FourCorner.rot]
  exact D.rotate_path G (h1 (!b) u v (inv u hu) (inv v hv))

abbrev EvenPiece := {c : D.Comp G // (D.loc G c).1=false}
def side (i : D.EvenPiece G) : Bool := (D.loc G i.val).2
noncomputable def label (v : V) : D.EvenPiece G ⊕ Bool :=
    if h : (D.loc G (D.comp G v)).1=false then .inl ⟨D.comp G v,h⟩ else .inr (D.color v).2

lemma label_left (v : V) (i : D.EvenPiece G) : D.label G v=.inl i ↔ D.comp G v=i.val := by
  unfold label
  split_ifs with h
  · simp [Subtype.ext_iff]
  · simp; intro he; exact h (he ▸ i.property)

lemma label_right (v : V) (b : Bool) : D.label G v=.inr b ↔ D.color v=(true,b) := by
  unfold label
  split_ifs with h
  · change (D.color v).1=false at h
    rcases q : D.color v with ⟨x,y⟩; cases x <;> simp_all
  · change ¬(D.color v).1=false at h
    rcases q : D.color v with ⟨x,y⟩; cases x <;> simp_all

lemma label_surj : Function.Surjective (D.label G) := by
  rintro (i|b)
  · obtain ⟨v,h⟩ := D.comp_onto G i.val
    exact ⟨v,(D.label_left G v i).2 h⟩
  · obtain ⟨v,h⟩ := D.onto (true,b)
    exact ⟨v,(D.label_right G v b).2 h⟩

lemma loc_piece (i : D.EvenPiece G) : D.loc G i.val=(false,D.side G i) := Prod.ext i.property rfl
lemma color_left {v : V} {i : D.EvenPiece G} (h : D.label G v=.inl i) : D.color v=(false,D.side G i) := by
  rw [← D.loc_comp G v,(D.label_left G v i).1 h,D.loc_piece]

lemma path_cos {u v : V} (h : D.path G u v) :
    Relation.ReflTransGen (fun i j => G.Adj i j ∧ Real.cos (p i-p j)=1) u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,D.cos_one.mpr h.2⟩

lemma label_paths (joined : ∀ b, D.Joined G (true,b)) {u v : V} (h : D.label G u=D.label G v) :
    Relation.ReflTransGen (fun i j => G.Adj i j ∧ Real.cos (p i-p j)=1) u v := by
  apply D.path_cos G
  cases ha : D.label G u with
  | inl i =>
    exact (D.comp_eq G).1 (((D.label_left G u i).1 ha).trans (((D.label_left G v i).1 (h.symm.trans ha)).symm))
  | inr b =>
    exact joined b u v ((D.label_right G u b).1 ha) ((D.label_right G v b).1 (h.symm.trans ha))

lemma label_internal {u v : V} (ha : G.Adj u v) (hc : Real.cos (p u-p v)=1) : D.label G u=D.label G v := by
  have h := D.cos_one.mp hc
  have hh := (D.comp_eq G).2 (Relation.ReflTransGen.single ⟨ha,h⟩)
  unfold label; simp [hh,h]

lemma label_turn (u v : V) :
    Real.sin (p u-p v)=((ComponentChart.turn (D.side G) (D.label G u) (D.label G v)).value : ℝ) := by
  rw [D.sin_eq]
  cases h : D.label G u with
  | inl i =>
    rw [D.color_left G h]
    cases h' : D.label G v with
    | inl j => rw [D.color_left G h']; cases D.side G i <;> cases D.side G j <;> rfl
    | inr b => rw [(D.label_right G _ _).1 h']; cases hside : D.side G i <;> cases b <;> norm_num [ComponentChart.turn,ComponentChart.Turn.value,FourCorner.sd,FourCorner.s,FourCorner.c,hside]
  | inr b =>
    rw [(D.label_right G _ _).1 h]
    cases h' : D.label G v with
    | inl j => rw [D.color_left G h']; cases hside : D.side G j <;> cases b <;> norm_num [ComponentChart.turn,ComponentChart.Turn.value,FourCorner.sd,FourCorner.s,FourCorner.c,hside]
    | inr d => rw [(D.label_right G _ _).1 h']; cases b <;> cases d <;> rfl

lemma fiber_left (i : D.EvenPiece G) : ComponentChart.fiber (D.label G) (.inl i)=D.verts G i.val := by
  ext v; simp [ComponentChart.fiber,verts,D.label_left]
lemma fiber_right (b : Bool) : ComponentChart.fiber (D.label G) (.inr b)=D.group (true,b) := by
  ext v; simp [ComponentChart.fiber,group,D.label_right]

lemma sum_sides {M : Type*} [AddCommMonoid M] (b : Bool) (f : D.Comp G → M) :
    (∑ i ∈ univ.filter (fun i => D.side G i=b), f i.val)=∑ c ∈ D.members G (false,b),f c := by
  classical
  apply sum_bij (fun i _ => i.val)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(D.loc_piece G i).trans (by rw [(mem_filter.mp hi).2])⟩
  · intro i _ j _ hh; exact Subtype.ext hh
  · intro c hc
    have hh := (mem_filter.mp hc).2
    refine ⟨⟨c,congrArg Prod.fst hh⟩,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd hh⟩,rfl⟩
  · intros; rfl

end Kuramoto.P3.CornerColor
