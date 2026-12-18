import Kuramoto.P3.PartitionWeight
import Kuramoto.P3.GroupBounds

/-! Canonical four-corner coloring and internal components of every dense flat square. -/
open Finset
namespace Kuramoto.P3
abbrev FourCorner := Bool × Bool
namespace FourCorner
def c : FourCorner → ℤ | (false,false) => 1 | (false,true) => -1 | (true,_) => 0
def s : FourCorner → ℤ | (true,false) => 1 | (true,true) => -1 | (false,_) => 0
def cd (i j : FourCorner) := c i*c j+s i*s j
def sd (i j : FourCorner) := s i*c j-c i*s j
def rot (i : FourCorner) : FourCorner := (!i.1,if i.1 then i.2 else !i.2)
lemma cd_one : ∀ i j : FourCorner, cd i j=1 ↔ i=j := by decide
lemma opp : ∀ i j : FourCorner, i.1=j.1 → i≠j → cd i j= -1 := by decide
lemma sd_self_group : ∀ i j : FourCorner, i.1=j.1 → sd i j=0 := by decide
lemma rot_cd : ∀ i j, cd (rot i) (rot j)=cd i j := by decide
lemma rot_sd : ∀ i j, sd (rot i) (rot j)=sd i j := by decide
lemma rot_onto : ∀ i, ∃ j, rot j=i := by decide
end FourCorner

structure CornerColor {V : Type} (p : V → ℝ) where
  color : V → FourCorner
  onto : Function.Surjective color
  cos_eq : ∀ i j, Real.cos (p i-p j)=(FourCorner.cd (color i) (color j) : ℝ)
  sin_eq : ∀ i j, Real.sin (p i-p j)=(FourCorner.sd (color i) (color j) : ℝ)

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {p : V → ℝ}

theorem exists_corner_color {μ : ℝ} (hμ : 1/2 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) : Nonempty (CornerColor p) := by
  obtain ⟨a,b,c,d,hb,hc,hd⟩ := four_corners_occupied G hμ hG hf hs hn
  have h (u : V) : ∃ k : FourCorner, Real.cos (p u-p a)=(k.c : ℝ) ∧ Real.sin (p u-p a)=(k.s : ℝ) := by
    rcases P2.cs_cases (P2.square_of_D4_zero hs u a) with h|h|h|h
    · exact ⟨(false,false),by simpa [FourCorner.c,FourCorner.s] using h⟩
    · exact ⟨(false,true),by simpa [FourCorner.c,FourCorner.s] using h⟩
    · exact ⟨(true,false),by simpa [FourCorner.c,FourCorner.s] using h⟩
    · exact ⟨(true,true),by simpa [FourCorner.c,FourCorner.s] using h⟩
  choose col hcos hsin using h
  have eq (u : V) (k : FourCorner) (hc : Real.cos (p u-p a)=(k.c : ℝ)) (hs : Real.sin (p u-p a)=(k.s : ℝ)) : col u=k := by
    have h1 : (col u).c=k.c := by exact_mod_cast (hcos u).symm.trans hc
    have h2 : (col u).s=k.s := by exact_mod_cast (hsin u).symm.trans hs
    exact (show ∀ i j : FourCorner, i.c=j.c → i.s=j.s → i=j by decide) _ _ h1 h2
  refine ⟨⟨col,?_,?_,?_⟩⟩
  · rintro ⟨x,y⟩; cases x <;> cases y
    · exact ⟨a,eq _ _ (by simp [FourCorner.c]) (by simp [FourCorner.s])⟩
    · exact ⟨c,eq _ _ (by simpa [FourCorner.c] using hc.1) (by simpa [FourCorner.s] using hc.2)⟩
    · exact ⟨b,eq _ _ (by simpa [FourCorner.c] using hb.1) (by simpa [FourCorner.s] using hb.2)⟩
    · exact ⟨d,eq _ _ (by simpa [FourCorner.c] using hd.1) (by simpa [FourCorner.s] using hd.2)⟩
  · intro i j; rw [P2.cos_diff (p i) (p j) (p a),hcos,hsin,hcos,hsin]; simp [FourCorner.cd]
  · intro i j; rw [show p i-p j=(p i-p a)-(p j-p a) by ring,Real.sin_sub,hsin,hcos,hcos,hsin]; simp [FourCorner.sd]

namespace CornerColor
variable (D : CornerColor p)
def rotate : CornerColor p where
  color i := (D.color i).rot
  onto := Function.Surjective.comp FourCorner.rot_onto D.onto
  cos_eq i j := by rw [FourCorner.rot_cd,D.cos_eq]
  sin_eq i j := by rw [FourCorner.rot_sd,D.sin_eq]

def path (i j : V) := Relation.ReflTransGen (fun u v => G.Adj u v ∧ D.color u=D.color v) i j

lemma path_color {i j : V} (h : D.path G i j) : D.color i=D.color j := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.2

def pathSetoid : Setoid V where
  r := D.path G
  iseqv := ⟨fun _ => .refl,fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single ⟨h.1.symm,h.2.symm⟩).trans ih,fun h h' => h.trans h'⟩
abbrev Comp := Quotient (D.pathSetoid G)
def comp (i : V) : D.Comp G := Quotient.mk _ i
def loc : D.Comp G → FourCorner := Quotient.lift D.color (fun _ _ h => D.path_color G h)
lemma comp_onto : Function.Surjective (D.comp G) := Quotient.mk_surjective
lemma comp_eq {i j : V} : D.comp G i=D.comp G j ↔ D.path G i j := Quotient.eq
lemma loc_comp (i : V) : D.loc G (D.comp G i)=D.color i := rfl
lemma loc_onto : Function.Surjective (D.loc G) := fun k => by
  obtain ⟨u,rfl⟩ := D.onto k; exact ⟨D.comp G u,rfl⟩
instance : Finite (D.Comp G) := Finite.of_surjective _ (D.comp_onto G)
noncomputable instance : Fintype (D.Comp G) := Fintype.ofFinite _
noncomputable instance : DecidableEq (D.Comp G) := Classical.decEq _
lemma cos_one {i j : V} : Real.cos (p i-p j)=1 ↔ D.color i=D.color j := by
  rw [D.cos_eq,← FourCorner.cd_one]
  exact_mod_cast Iff.rfl
lemma adjacent_cases (hf : IsFlat G p) (hs : IsSquare p) {i j : V} (h : G.Adj i j) :
    D.comp G i=D.comp G j ∨ (D.color i).1≠(D.color j).1 := by
  by_cases h1 : (D.color i).1=(D.color j).1
  · by_cases h2 : D.color i=D.color j
    · exact Or.inl ((D.comp_eq G).2 (.single ⟨h,h2⟩))
    · have hh := no_opposite_of_hess_nonneg G hf.2 (P2.square_of_D4_zero hs) h.symm
      rw [D.cos_eq,FourCorner.opp _ _ h1 h2] at hh
      norm_num at hh
  · exact Or.inr h1

end CornerColor
end Kuramoto.P3
