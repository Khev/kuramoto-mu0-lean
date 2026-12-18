import Kuramoto.Near.M1Weak
import Kuramoto.Near.RPoly
/-! PROVED. Exact integer bilinear-factor certificates on rectangles and
closed radial triangles. The weak quadratic is checked and restored. -/
namespace Kuramoto.Near.Central.Certificate.Bilinear
open Finset Kuramoto.Near Kuramoto.Near.Cone

abbrev Factors := ℕ → List ℤ

def rect (w n : ℕ) (a b : Sub) (l r : Factors) : Pack :=
  dot n (fun i => evalP (coord w 1 a) (common w 1 a) (l i) 16)
    (fun i => evalP (coord w 37 b) (common w 37 b) (r i) 16)

noncomputable def value (n : ℕ) (l r : Factors) (x y : ℝ) :=
  ∑ i ∈ range n, fval x (l i) 16*fval y (r i) 16


def coeffCheck (q : RPoly.P) (v : List ℤ) (D : ℤ) : Bool :=
  decide (0 < D ∧ q.length ≤ 17 ∧ ∀ i : Fin 17, (D:ℚ)*q.getD i.val 0=(v.getD i.val 0:ℚ))

noncomputable section
lemma ev_pad {q : RPoly.P} (hq : q.length ≤ 17) (x : ℝ) :
    RPoly.ev q x = ∑ i ∈ range 17, (q.getD i 0:ℝ)*x^i := by
  rw [RPoly.ev_sum]
  exact sum_subset (Finset.range_mono hq) (by
    intro i hi hn
    have hh : q.length ≤ i := by simpa using hn
    rw [List.getD_eq_default _ _ hh]
    simp)

lemma coeff_sound {q : RPoly.P} {v : List ℤ} {D : ℤ}
    (h : coeffCheck q v D = true) (x : ℝ) :
    (D:ℝ)*RPoly.ev q x = fval x v 16 := by
  obtain ⟨_,hq,hc⟩ := of_decide_eq_true h
  rw [ev_pad hq,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hh : (D:ℝ)*(q.getD i 0:ℝ)=(v.getD i 0:ℝ) := by
    exact_mod_cast hc ⟨i,mem_range.mp hi⟩
  rw [← mul_assoc,hh]
end

noncomputable section
lemma rectRep {w n : ℕ} {a b : Sub} (ha : 0 < a.d) (hb : 0 < b.d)
    (l r : Factors) (x y : ℝ) :
    Cone.Hom w x y 16 16 (rect w n a b l r)
      ((a.d:ℝ)^16*(b.d:ℝ)^16*value n l r (a.atPt x) (b.atPt y)) := by
  have hx := Cone.xAxis w x y ha
  have hy := Cone.yAxis w x y hb
  have hl (i : ℕ) := hx.u.eval hx.a (l i) 16
  have hr (i : ℕ) := hy.u.eval hy.a (r i) 16
  simp only [deg_mul,Nat.zero_mul,Nat.one_mul] at hl hr
  exact (Cone.Hom.dotProd hl hr n).changeVal (by rfl)

lemma rect_sound {w n : ℕ} {a b : Sub} (ha : 0 < a.d) (hb : 0 < b.d)
    {l r : Factors} {x y : ℝ} (hx : x ∈ UnitI) (hy : y ∈ UnitI)
    (h : Cone.Hom.accept w 609 (rect w n a b l r) = true) :
    0 ≤ value n l r (a.atPt x) (b.atPt y) := by
  have he := (rectRep ha hb l r x y).sound (by decide) (by decide : Cone.slot 16 16 < 609) hx hy h
  have hp : (0:ℝ) < (a.d:ℝ)^16*(b.d:ℝ)^16 := by positivity
  exact nonneg_of_mul_nonneg_right he hp


def tri (w n : ℕ) (a b : Sub) (l r : Factors) : Pack :=
  let u := coord w 1 a
  let A := common w 1 a
  let v := coord w 37 b
  let B := common w 37 b
  dot n (fun i => evalP u A (l i) 16)
    (fun i => evalP (u*v) (A*B) (r i) 16)*
    (fourth (common w 1 unitBox)*sq (common w 37 unitBox))

lemma triRep {w n : ℕ} {a b : Sub} (ha : 0 < a.d) (hb : 0 < b.d)
    (l r : Factors) (x y : ℝ) :
    Cone.Hom w x y 36 18 (tri w n a b l r)
      ((a.d:ℝ)^32*(b.d:ℝ)^16*value n l r (a.atPt x) (a.atPt x*b.atPt y)) := by
  have hx := Cone.xAxis w x y ha
  have hy := Cone.yAxis w x y hb
  have hu := (hx.u.mul hy.u).changeVal
    (b:=((a.d:ℝ)*b.d)*(a.atPt x*b.atPt y)) (by ring)
  have hA := hx.a.mul hy.a
  have hl (i : ℕ) := hx.u.eval hx.a (l i) 16
  have hr (i : ℕ) := hu.eval hA (r i) 16
  simp only [deg_mul,Nat.zero_mul,Nat.one_mul] at hl hr
  have hp := Cone.Hom.dotProd hl hr n
  have h1 := (Cone.xAxis w x y (q:=unitBox) (by decide)).a
  have h2 := (Cone.yAxis w x y (q:=unitBox) (by decide)).a
  have hpad := h1.pow4.mul h2.squared
  have he := hp.mul hpad
  apply he.changeVal
  dsimp only [unitBox] at *
  unfold value
  ring

lemma tri_sound {w n : ℕ} {a b : Sub} (ha : 0 < a.d) (hb : 0 < b.d)
    {l r : Factors} {x y : ℝ} (hx : x ∈ UnitI) (hy : y ∈ UnitI)
    {aa bb cc : ℤ} (h : WeakPack.accept w (tri w n a b l r) aa bb cc = true) :
    0 ≤ value n l r (a.atPt x) (a.atPt x*b.atPt y) := by
  have he := WeakPack.sound (triRep ha hb l r x y) hx hy h
  have hp : (0:ℝ) < (a.d:ℝ)^32*(b.d:ℝ)^16 := by positivity
  exact nonneg_of_mul_nonneg_right he hp


inductive SignTree where
  | leaf (a b c : ℤ)
  | splitX (l r : SignTree)
  | splitY (l r : SignTree)

def SignTree.check (f : Sub → Sub → ℤ → ℤ → ℤ → Bool) : SignTree → Sub → Sub → Bool
  | .leaf a b c, x, y => f x y a b c
  | .splitX l r, x, y => l.check f x.l y && r.check f x.r y
  | .splitY l r, x, y => l.check f x y.l && r.check f x y.r

lemma tree_sound {f : Sub → Sub → ℤ → ℤ → ℤ → Bool} {t : SignTree}
    {P : ℝ → ℝ → Prop} (h : t.check f unitBox unitBox = true)
    (leaf : ∀ a b aa bb cc, 0<a.d → 0<b.d → f a b aa bb cc=true →
      ∀ x ∈ UnitI, ∀ y ∈ UnitI, P (a.atPt x) (b.atPt y)) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, P x y := by
  suffices go : ∀ (t : SignTree) a b, 0<a.d → 0<b.d → t.check f a b=true →
      ∀ x ∈ UnitI, ∀ y ∈ UnitI, P (a.atPt x) (b.atPt y) by
    simpa [Sub.atPt,unitBox] using go t unitBox unitBox (by decide) (by decide) h
  intro t
  induction t with
  | leaf aa bb cc => exact fun a b ha hb h => leaf a b aa bb cc ha hb h
  | splitX l r hl hr =>
    intro a b ha hb ht x hx y hy
    simp only [SignTree.check,Bool.and_eq_true] at ht
    rcases subdivide a hx with ⟨u,hu,he⟩|⟨u,hu,he⟩
    · rw [← he]; exact hl a.l b (by unfold Sub.l;simp [ha]) hb ht.1 u hu y hy
    · rw [← he]; exact hr a.r b (by unfold Sub.r;simp [ha]) hb ht.2 u hu y hy
  | splitY l r hl hr =>
    intro a b ha hb ht x hx y hy
    simp only [SignTree.check,Bool.and_eq_true] at ht
    rcases subdivide b hy with ⟨u,hu,he⟩|⟨u,hu,he⟩
    · rw [← he]; exact hl a b.l ha (by unfold Sub.l;simp [hb]) ht.1 x hx u hu
    · rw [← he]; exact hr a b.r ha (by unfold Sub.r;simp [hb]) ht.2 x hx u hu

def rectCheck (w n : ℕ) (l r : Factors) (t : SignTree) : Bool :=
  t.check (fun a b _ _ _ => Cone.Hom.accept w 609 (rect w n a b l r)) unitBox unitBox

def triCheck (w n : ℕ) (l r : Factors) (t : SignTree) : Bool :=
  t.check (fun a b aa bb cc => WeakPack.accept w (tri w n a b l r) aa bb cc) unitBox unitBox

lemma rectangle {w n : ℕ} {l r : Factors} {t : SignTree} (h : rectCheck w n l r t = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n l r x y := by
  apply tree_sound (P:=fun x y => 0 ≤ value n l r x y) h
  intro a b _ _ _ ha hb h x hx y hy
  exact rect_sound ha hb hx hy h

lemma triangle {w n : ℕ} {l r : Factors} {t : SignTree} (h : triCheck w n l r t = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n l r x (x*y) := by
  apply tree_sound (P:=fun x y => 0 ≤ value n l r x (x*y)) h
  intro a b _ _ _ ha hb h x hx y hy
  exact tri_sound ha hb hx hy h

lemma triangle_cover {n : ℕ} {l r : Factors}
    (h : ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n l r x (x*y))
    (g : ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n r l x (x*y)) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n l r x y := by
  intro x hx y hy
  rcases le_total y x with he|he
  · by_cases hz : x=0
    · have hy0 : y=0 := le_antisymm (by simpa [hz] using he) hy.1
      simpa [hz,hy0] using h 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩
    have hp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hz)
    have hu : y/x ∈ UnitI := ⟨div_nonneg hy.1 hp.le,(div_le_one hp).mpr he⟩
    simpa [mul_div_cancel₀ _ hz] using h x hx (y/x) hu
  · have swap (x y : ℝ) : value n l r x y=value n r l y x := by
      unfold value
      apply sum_congr rfl;intro i hi;ring
    rw [swap]
    by_cases hz : y=0
    · have hx0 : x=0 := le_antisymm (by simpa [hz] using he) hx.1
      simpa [hz,hx0] using g 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩
    have hp : 0<y := lt_of_le_of_ne hy.1 (Ne.symm hz)
    have hu : x/y ∈ UnitI := ⟨div_nonneg hx.1 hp.le,(div_le_one hp).mpr he⟩
    simpa [mul_div_cancel₀ _ hz] using g y hy (x/y) hu

end
end Kuramoto.Near.Central.Certificate.Bilinear
