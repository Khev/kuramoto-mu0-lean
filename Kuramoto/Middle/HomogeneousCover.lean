import Kuramoto.Middle.Homogeneous
/-! PROVED. Exact rational chart coverage for homogeneous packets, reusing
Near's common-coordinate convention for every rotation and every endpoint. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Mu0

def covers (ps : List Piece) (a b : ℚ) : Bool :=
  [0,1,2,3].all fun j => ps.any fun p => p.lo == a && p.hi == b && p.j == j

def spans (ps : List Piece) (sg a : ℚ) : List ℚ → Bool
  | [] => decide (829/1000 ≤ a)
  | b::xs => decide (a < b) && covers ps (sg*a) (sg*b) && spans ps sg b xs

noncomputable def Hits (ps : List Piece) (x : ℝ) : Prop :=
  ∃ (u : ℝ) (f : Fin 4 → Piece), u ∈ UnitI ∧
    (∀ j, f j ∈ ps ∧ (f j).j = j ∧ (f j).x u = x) ∧
    (∀ i j, (f i).lo = (f j).lo ∧ (f i).hi = (f j).hi)

variable {ps : List Piece} {sg a b : ℚ} {xs : List ℚ} {x : ℝ}
lemma spans_sound (h : spans ps sg a xs = true) (hx : (a:ℝ) ≤ x)
    (hy : x < 829/1000) : Hits ps (sg*x) := by
  induction xs generalizing a with
  | nil =>
    simp [spans] at h
    have ha : (829:ℚ) ≤ 1000*a := by linarith
    have hb : (829:ℝ) ≤ 1000*(a:ℝ) := by exact_mod_cast ha
    linarith
  | cons b xs ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_total (b:ℝ) x with hb|hb
    · exact ih h.2 hb
    have hd : (a:ℝ) < b := by exact_mod_cast h.1.1
    have hp := sub_pos.mpr hd
    let u := (x-a)/((b:ℝ)-a)
    have hu : u ∈ UnitI :=
      ⟨div_nonneg (by linarith) hp.le,(div_le_one hp).mpr (by linarith)⟩
    have hs (j : Fin 4) : ∃ p ∈ ps, p.lo = sg*a ∧ p.hi = sg*b ∧ p.j = j := by
      have hm : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
      have he := List.all_eq_true.mp h.1.2 j hm
      simpa only [covers,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] using he
    choose f hf hm using hs
    refine ⟨u,f,hu,fun j => ⟨hf j,(hm j).2.2,?_⟩,
      fun i j => ⟨(hm i).1.trans (hm j).1.symm,(hm i).2.1.trans (hm j).2.1.symm⟩⟩
    simp only [Piece.x,(hm j).1,(hm j).2.1,u,Rat.cast_mul]
    field_simp; ring

lemma chart_hits (h : spans ps 1 0 xs = true) (g : spans ps (-1) 0 xs = true)
    (hx : |x| < (829/1000:ℝ)) : Hits ps x := by
  rcases le_total 0 x with e|e
  · simpa using spans_sound h (x:=x) (by simpa using e) (abs_lt.mp hx).2
  · have he := spans_sound g (x:=-x) (by simpa using neg_nonneg.mpr e)
      (by linarith [(abs_lt.mp hx).1])
    simpa using he

variable {n r : ℕ} {p : Packet n r}
structure Fields {V : Type} [Fintype V] {θ : V → ℝ} (P : FullSheets θ)
    (p : Packet n r) (F : Fin 4 → V → Atom) : Prop where
  represents : ∀ i, Represents P i (F i)
  beta : ∀ i v, 0 ≤ (F i v).r.b
  actual : ∀ i v, ∃ q ∈ p.pieces, ∃ u ∈ UnitI, F i v = atom p q u
  common : ∃ (u : V → ℝ) (q : Fin 4 → V → Piece),
    (∀ v, u v ∈ UnitI) ∧ (∀ i v, q i v ∈ p.pieces ∧ F i v = atom p (q i v) (u v)) ∧
    (∀ i j v, (q i v).lo = (q j v).lo ∧ (q i v).hi = (q j v).hi)

theorem fields {V : Type} [Fintype V] {θ : V → ℝ} (P : FullSheets θ)
    (h : checked p = true) (hp : spans p.pieces 1 0 xs = true)
    (hn : spans p.pieces (-1) 0 xs = true) : ∃ F, Fields P p F := by
  have hs (v : V) := chart_hits hp hn (chart_bound (P.abs_u v))
  unfold Hits at hs
  choose u f hu hf hg using hs
  let q (i : Fin 4) (v : V) := f v (P.corner v-i)
  have hm (i : Fin 4) (v : V) : q i v ∈ p.pieces := (hf v _).1
  refine ⟨fun i v => atom p (q i v) (u v),?_,?_,?_,?_⟩
  · intro i
    exact ⟨fun v => (hf v _).2.1,fun v => (hf v _).2.2⟩
  · intro i v; exact atom_beta p h _ (hm i v) _ (hu v)
  · intro i v; exact ⟨q i v,hm i v,u v,hu v,rfl⟩
  · exact ⟨u,q,hu,fun i v => ⟨hm i v,rfl⟩,fun i j v => hg v _ _⟩

end Kuramoto.Middle.Homogeneous
