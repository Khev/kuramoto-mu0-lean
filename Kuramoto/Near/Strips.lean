import Kuramoto.Near.Scalar
/-! PROVED. Independent interval cover check for the actual four labels.
    One interval and one local coordinate are chosen per atom, shared by
    all four rotations. No tie convention on a knot is needed. -/
namespace Kuramoto.Near
open Mu0

def covers (ps : List Patch) (a b : ℤ) : Bool :=
  [0,1,2,3].all fun j => ps.any fun p => p.lo == a && p.hi == b && p.j == j
def spans (ps : List Patch) (sg : ℤ) (a : ℤ) : List ℤ → Bool
  | [] => decide (829 ≤ a)
  | b::rest => decide (a < b) && covers ps (sg*a) (sg*b) && spans ps sg b rest

def Hits (ps : List Patch) (x : ℝ) : Prop :=
  ∃ (u : ℝ) (f : Fin 4 → Patch), u ∈ UnitI ∧
    (∀ j, f j ∈ ps ∧ (f j).j = j ∧ ((f j).pt u).x = x) ∧
    (∀ i j, (f i).lo = (f j).lo ∧ (f i).hi = (f j).hi)
variable {ps : List Patch} {sg a b : ℤ} {xs : List ℤ} {x : ℝ}

lemma spans_sound (h : spans ps sg a xs = true) (hx : (a:ℝ) ≤ x) (hy : x < 829) :
    Hits ps (sg*x/1000) := by
  induction xs generalizing a with
  | nil =>
    simp [spans] at h
    have : (829:ℝ) ≤ a := by exact_mod_cast h
    linarith
  | cons b rest ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_total (b:ℝ) x with hb|hb
    · exact ih h.2 hb
    have hd : (a:ℝ) < b := by exact_mod_cast h.1.1
    have hp := sub_pos.mpr hd
    let u := (x-a)/((b:ℝ)-a)
    have hu : u ∈ UnitI :=
      ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
    have hs (j : Fin 4) : ∃ p ∈ ps, p.lo = sg*a ∧ p.hi = sg*b ∧ p.j = j := by
      have hm : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
      have he := List.all_eq_true.mp h.1.2 j hm
      simpa only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] using he
    choose f hf hm using hs
    refine ⟨u,f,hu,fun j => ⟨hf j,(hm j).2.2,?_⟩,fun i j =>
      ⟨(hm i).1.trans (hm j).1.symm,(hm i).2.1.trans (hm j).2.1.symm⟩⟩
    simp only [Patch.pt,(hm j).1,(hm j).2.1,u]
    push_cast; field_simp; ring

lemma chart_hits (h : spans ps 1 0 xs = true) (g : spans ps (-1) 0 xs = true)
    (hx : |x| < (829/1000:ℝ)) : Hits ps x := by
  rcases le_total 0 x with e|e
  · have t := spans_sound h (x:=1000*x) (by norm_num; linarith)
      (by linarith [(abs_lt.mp hx).2])
    convert t using 1
    push_cast; ring
  · have t := spans_sound g (x:=-1000*x) (by norm_num; linarith)
      (by linarith [(abs_lt.mp hx).1])
    convert t using 1
    push_cast; ring

variable {V : Type} [Fintype V] {θ : V → ℝ}
structure Represents (P : FullSheets θ) (i : Fin 4) (f : V → Atom) : Prop where
  j : ∀ v, (f v).j = P.corner v-i
  x : ∀ v, (f v).x = chart (P.u v)
structure TestsAt (P : FullSheets θ) (k : ℤ) (F : Fin 4 → V → Atom) : Prop where
  rep : ∀ i, Represents P i (F i)
  b : ∀ i v, 0 ≤ (F i v).r.b
  pair : ∀ i v u, PairGood (F i v) (F i u)
  polar : ∀ i j v, 0 < charge k (F i v) (F j v) P.z

theorem testsAt {k l h : ℤ} (ok : Verified k l h ps) (hp : spans ps 1 0 xs = true)
    (hn : spans ps (-1) 0 xs = true) (P : FullSheets θ)
    (hz : P.z ∈ Set.Icc (sqZ l) (sqZ h)) : ∃ F, TestsAt P k F := by
  have hs (v : V) := chart_hits hp hn (chart_bound (P.abs_u v))
  unfold Hits at hs
  choose u f hu hf hg using hs
  let p (i : Fin 4) (v : V) := f v (P.corner v-i)
  have hm (i : Fin 4) (v : V) : p i v ∈ ps := (hf v _).1
  obtain ⟨hb,hr⟩ := ok.sound
  refine ⟨fun i v => (p i v).pt (u v),fun i => ⟨fun v => (hf v _).2.1, fun v => (hf v _).2.2⟩,
    fun i v => hb _ (hm i v) _ (hu v),
    fun i v w => (hr _ (hm i v) _ (hm i w)).1 _ (hu v) _ (hu w),?_⟩
  intro i j v
  have he := hg v (P.corner v-i) (P.corner v-j)
  exact (hr _ (hm i v) _ (hm j v)).2 he.1 he.2 _ (hu v) _ hz
end Kuramoto.Near
