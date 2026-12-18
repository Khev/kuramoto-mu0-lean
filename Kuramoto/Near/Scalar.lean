import Kuramoto.Near.Pair
namespace Kuramoto.Near
open Finset
variable {p q : Patch} {t : Tree} {w : ℕ} {k l h : ℤ} {x y u A z : ℝ}
theorem b_sound (h : test (fun x _ => bCheck w x p) t = true) :
    ∀ u ∈ UnitI, 0 ≤ (p.pt u).r.b := by
  have T := test_sound (P := fun u _ => 0 ≤ (p.pt u).r.b) h (by
    intro a b ha hb he x hx y hy
    have hl := ((xAxis w x y ha).row p).b
    exact nonneg_of_mul_nonneg_right (hl.sound (by decide)
      (by decide : slot 4 0 < 5) hx hy he) (Sub.Apos ha))
  exact fun u hu => T u hu 0 ⟨le_rfl,zero_le_one⟩

lemma priceRep {f : Row Pack} {g : Row ℝ} (e : RowRep w x y 4 0 f g A)
    (i : Fin 4) (k l : ℤ) :
    Hom w x y 4 0 (massPrice f i k (l*l)) (A*1000000*corner k g i (sqZ l)) := by
  have e1 := (((e.a 0).add (e.a 1)).add (e.a 2)).add (e.a 3)
  apply (((e1.scale (10*k)).sub ((e.a i).scale (40*k-1000000))).sub (e.d.scale (l*l))).changeVal
  unfold corner threshold sqZ
  rw [Fin.sum_univ_four]; push_cast; ring

theorem scalar_sound (he : test (fun x _ => scalarCheck w x p q k (l*l)) t = true) :
    ∀ u ∈ UnitI, 0 < charge k (p.pt u) (q.pt u) (sqZ l) := by
  have T := test_sound (P := fun u _ => 0 < charge k (p.pt u) (q.pt u) (sqZ l)) he (by
    intro a b ha hb ok x hx y hy
    have ax := xAxis w x y ha
    have e1 := priceRep (ax.row p) (p.j-q.j) k l
    have e2 := priceRep (ax.row q) (q.j-p.j) k l
    have e3 := ((e1.add e2).sub ax.a.pow4).sound (by decide)
      (by decide : slot 4 0 < 5) hx hy ok
    have hd : (0:ℝ) < a.d := by exact_mod_cast ha
    have hs := mul_pos (Sub.Apos ha) (by norm_num : (0:ℝ) < 1000000)
    unfold charge
    apply pos_of_mul_pos_right _ hs.le
    rw [mul_add]
    exact lt_of_lt_of_le (pow_pos hd 4) (sub_nonneg.mp e3))
  exact fun u hu => T u hu 0 ⟨le_rfl,zero_le_one⟩

def Linked (k l h : ℤ) (p q : Patch) : Prop :=
  (∀ x ∈ UnitI, ∀ y ∈ UnitI, PairGood (p.pt x) (q.pt y)) ∧
  (p.lo = q.lo → p.hi = q.hi → ∀ x ∈ UnitI, ∀ z ∈ Set.Icc (sqZ l) (sqZ h),
     0 < charge k (p.pt x) (q.pt x) z)

lemma Linked.swap (a : Linked k l h p q) : Linked k l h q p := by
  refine ⟨fun x hx y hy => (a.1 y hy x hx).swap,?_⟩
  intro he hf x hx z hz
  unfold charge; rw [add_comm]; exact a.2 he.symm hf.symm x hx z hz

lemma packed_sound {s : Tests} (e : packedTest k l h p q s = true) : Linked k l h p q := by
  simp only [packedTest, Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨pair_sound e.1,?_⟩
  intro hlo hhi x hx z hz
  have eb := e.2
  simp only [hlo,hhi, and_self, ite_true,Bool.and_eq_true] at eb
  have eh := scalar_sound eb.2 x hx
  have el := scalar_sound eb.1 x hx
  unfold charge corner at eh el ⊢
  rcases le_total 0 ((p.pt x).r.d+(q.pt x).r.d) with hp | hn
  · linarith only [eh,mul_nonneg hp (sub_nonneg.mpr hz.2)]
  · linarith only [el,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hz.1)]

lemma sweep_sound {ps : List Patch} {ts : List Tests} (e : sweep k l h p ps ts = true) :
    ∀ q ∈ ps, Linked k l h p q := by
  induction ps generalizing ts with
  | nil => simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [sweep] at e
    | cons t ts =>
      simp only [sweep,Bool.and_eq_true] at e
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact packed_sound e.1
      · exact ih e.2 r hr

theorem Verified.sound {ps : List Patch} (v : Verified k l h ps) :
    (∀ p ∈ ps, ∀ x ∈ UnitI, 0 ≤ (p.pt x).r.b) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, Linked k l h p q) := by
  induction ps with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨⟨t,ts,hb,hs⟩,hv⟩ := v
    obtain ⟨ih1,ih2⟩ := ih hv
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact b_sound hb
      · exact ih1 p hp
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact sweep_sound hs q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (sweep_sound hs p (List.mem_cons_of_mem _ hp2)).swap
      · exact ih2 p hp2 q hq
end Kuramoto.Near
