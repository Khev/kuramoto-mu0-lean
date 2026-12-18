import Kuramoto.Middle.SignedScalar
import Kuramoto.Middle.Tilt
/-! Seven-moment scalar arithmetic for mixed cells.
The seventh entry is the actual tilted concave deficit, with the same positive
normalizer as the six affine moments. All vertex pairs include the diagonal. -/
namespace Kuramoto.Middle.LowScalar
open Kuramoto.Near SignedScalar Finset
structure Row where
  affine : SignedScalar.Row
  plain : Fin 7 → ℤ
  qcoeff : Fin 7 → ℤ
structure Moment where
  affine : SignedScalar.Moment
  tilt : ℤ

def moment (a : Moment) (d : Fin 7) : ℤ :=
  if h : d.val<4 then a.affine.x ⟨d.val,h⟩ else
  if d=4 then a.affine.z else if d=5 then a.affine.one else a.tilt

def dot (c : Fin 7 → ℤ) (a : Moment) : ℤ := ∑ d,c d*moment a d

def rowPack (w : ℕ) (q : Sub) (s : Source) (r : Row) (a : Moment) : Pack :=
  SignedScalar.rowPack w q s r.affine a.affine+
    fourth (common w 1 q*K s.den)*K D*((chartPack w q s).o*K (dot r.plain a)+(chartPack w q s).q*K (dot r.qcoeff a))

def check (w : ℕ) (q : Sub) (s : Source) (r t : Row) (a b : Moment) : Bool :=
  Hom.accept w 13 (rowPack w q s r b+rowPack w q s t a-pow12 (common w 1 q))

def checkAll {n : ℕ} (w : ℕ) (s : Source) (rs : Fin n → Row)
    (ms : Bool → Fin n → Moment) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if i≤j then [false,true].all fun e =>
      test (fun a _ => check w a s (rs i) (rs j) (ms e i) (ms e j)) Tree.tip
    else true

noncomputable section

def Row.value (r : Row) (s : Source) (a : Moment) (u : ℝ) :=
  r.affine.value s a.affine u+(dot r.plain a:ℝ)+s.qq u*(dot r.qcoeff a:ℝ)

lemma row_rep {w : ℕ} {q : Sub} {x y : ℝ}
    (s : Source) (r : Row) (a : Moment) (hq : 0<q.d)
    (hs : 0<s.den) (hz : 0<s.zden) :
    Hom w x y 12 0 (rowPack w q s r a)
      (s.scale q (q.atPt x)*r.value s a (q.atPt x)) := by
  have ha := xAxis w x y hq
  have hv := SignedScalar.row_rep (w:=w) (x:=x) (y:=y) s r.affine a.affine hq hs hz
  have ho := chart_rep (w:=w) (x:=x) (y:=y) s hq hz
  have hA := (ha.a.scale s.den).pow4.scale D
  apply (hv.add (hA.mul ((ho.1.scale (dot r.plain a)).add (ho.2.2.scale (dot r.qcoeff a))))).changeVal
  unfold Source.scale Row.value
  push_cast
  ring

theorem check_sound {w : ℕ} (s : Source) (r t : Row) (a b : Moment)
    (hs : 0<s.den) (hz : 0<s.zden) {v : Tree}
    (h : test (fun q _ => check w q s r t a b) v = true) :
    ∀ u ∈ UnitI, 0<r.value s b u+t.value s a u := by
  have ht := test_sound (P:=fun u _ => 0<r.value s b u+t.value s a u) h (by
    intro q z hq hz0 hc x hx y hy
    have hr := row_rep (w:=w) (x:=x) (y:=y) s r b hq hs hz
    have hq0 := row_rep (w:=w) (x:=x) (y:=y) s t a hq hs hz
    have hp := pow12_rep (xAxis w x y hq).a
    have he := ((hr.add hq0).sub hp).sound (by decide) (by decide : slot 12 0<13) hx hy hc
    have hpos : 0<(q.d:ℝ)^12 := by positivity
    have hscale := scale_pos s hq hs hz (q.atPt x)
    apply pos_of_mul_pos_right _ hscale.le
    nlinarith only [he,hpos])
  intro u hu
  exact ht u hu 0 ⟨le_rfl,zero_le_one⟩

theorem checkAll_sound {n w : ℕ} (s : Source) (rs : Fin n → Row)
    (ms : Bool → Fin n → Moment) (hs : 0<s.den) (hz : 0<s.zden)
    (h : checkAll w s rs ms = true) :
    ∀ i j e, ∀ u ∈ UnitI, 0<(rs i).value s (ms e j) u+(rs j).value s (ms e i) u := by
  have hb (e : Bool) : e ∈ [false,true] := by cases e <;> simp
  have go (i j : Fin n) (hij : i≤j) (e : Bool) :
      ∀ u ∈ UnitI, 0<(rs i).value s (ms e j) u+(rs j).value s (ms e i) u := by
    have h0 := List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp)
    simp only [if_pos hij] at h0
    exact check_sound s (rs i) (rs j) (ms e i) (ms e j) hs hz (List.all_eq_true.mp h0 e (hb e))
  intro i j e u hu
  rcases le_total i j with hij|hji
  · exact go i j hij e u hu
  · simpa only [add_comm] using go j i hji e u hu

/-- Positive common normalization identifies the seventh moment with its actual
concave mass function. Different denominators for different vertices are forbidden. -/
def Matches (a : Moment) (X : Fin 4 → ℝ) (z F : ℝ) : Prop :=
  0<a.affine.one ∧ (∀ j, (a.affine.x j:ℝ)=(a.affine.one:ℝ)*X j) ∧
  (a.affine.z:ℝ)=(a.affine.one:ℝ)*z ∧ (a.tilt:ℝ)=(a.affine.one:ℝ)*F
end
end Kuramoto.Middle.LowScalar
