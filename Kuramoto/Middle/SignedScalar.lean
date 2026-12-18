import Kuramoto.Middle.Base
/-! Exact scalar arithmetic on the partner's raw signed patches. Every term
uses its actual Poly4 price fields. Closed intervals and both split children
are covered by the inherited test_sound theorem. -/
namespace Kuramoto.Middle.SignedScalar
open Kuramoto.Near Finset
structure Term where
  patch : Patch
  weight : ℤ
  left : ℤ
  right : ℤ
  perm : Fin 4 → Fin 4
structure Row where
  terms : List Term
  ids : Fin 5 → ℤ
structure Source where
  den : ℕ
  zden : ℕ
  zl : ℤ
  zr : ℤ
  label : Fin 4
  sg : ℤ
structure Moment where
  x : Fin 4 → ℤ
  z : ℤ
  one : ℤ

def sumP : List Pack → Pack
  | [] => K 0
  | x::xs => x+sumP xs

def pow12 (a : Pack) := fourth (sq a*a)
def dot4 (f : Fin 4 → Pack) (g : Fin 4 → ℤ) : Pack :=
  ((f 0*K (g 0)+f 1*K (g 1))+f 2*K (g 2))+f 3*K (g 3)

def termPack (w : ℕ) (q : Sub) (s : Source) (t : Term) (m : Moment) : Pack :=
  let x := coord w 1 q
  let a := common w 1 q
  let u := a*K t.left+x*K (t.right-t.left)
  let b := a*K s.den
  dot4 (fun j => poly u b (t.patch.row.a (t.perm j))) m.x-
    poly u b t.patch.row.d*K m.z

def idConst (s : Source) (r : Row) (m : Moment) : ℤ :=
  -(r.ids 0*m.x 1+r.ids 1*m.x 2+r.ids 2*m.x 3+r.ids 3*m.z)+
    (if s.label=0 then 0 else r.ids ⟨s.label.val-1,by omega⟩)*m.one

structure ChartP where
  o : Pack
  p : Pack
  q : Pack

def chartPack (w : ℕ) (box : Sub) (s : Source) : ChartP :=
  let x := coord w 1 box
  let a := common w 1 box
  let z := a*K s.zl+x*K (s.zr-s.zl)
  let b := a*K s.zden
  let h := sq b*K 4+sq z
  let c := sq b*K 4-sq z
  let v := b*z*K 4
  ⟨fourth h,c*v*(sq c-sq v),sq c*sq v⟩

def rowPack (w : ℕ) (q : Sub) (s : Source) (r : Row) (m : Moment) : Pack :=
  let c := chartPack w q s
  let A := fourth (common w 1 q*K s.den)*K D
  let v := sumP (r.terms.map (fun t => termPack w q s t m*K t.weight))
  v*c.o+A*(c.o*K (idConst s r m)+c.q*K (r.ids 3*m.one)+c.p*K (r.ids 4*s.sg*m.one))

def check (w : ℕ) (q : Sub) (s : Source) (r t : Row) (m n : Moment) : Bool :=
  Hom.accept w 13 (rowPack w q s r n+rowPack w q s t m-pow12 (common w 1 q))


def checkAll (w : ℕ) (s : Source) (rs : Fin 3 → Row)
    (ms : Bool → Bool → Fin 3 → Moment) : Bool :=
  ([0,1,2] : List (Fin 3)).all fun i => ([0,1,2] : List (Fin 3)).all fun j =>
    if i≤j then [false,true].all fun r => [false,true].all fun e =>
      test (fun a _ => check w a s (rs i) (rs j) (ms r e i) (ms r e j)) Tree.tip
    else true

noncomputable section
variable {w : ℕ} {q : Sub} {x y : ℝ}

def Term.at (t : Term) (s : Source) (u : ℝ) : Atom :=
  t.patch.pt ((t.left+(t.right-t.left)*u)/(s.den:ℝ))

def Term.value (t : Term) (s : Source) (m : Moment) (u : ℝ) :=
  (∑ j, (t.at s u).r.a (t.perm j)*(m.x j:ℝ))-(t.at s u).r.d*m.z

def Source.z (s : Source) (u : ℝ) : ℝ := (s.zl+(s.zr-s.zl)*u)/(s.zden:ℝ)
def Source.p (s : Source) (u : ℝ) :=
  s.z u*(1-(s.z u)^2/4)*((1-(s.z u)^2/4)^2-(s.z u)^2)/(1+(s.z u)^2/4)^4
def Source.qq (s : Source) (u : ℝ) :=
  (s.z u)^2*(1-(s.z u)^2/4)^2/(1+(s.z u)^2/4)^4

def Row.value (r : Row) (s : Source) (m : Moment) (u : ℝ) :=
  (r.terms.map (fun t => (t.weight:ℝ)*t.value s m u)).sum+(idConst s r m:ℝ)+
    (r.ids 3*m.one:ℤ)*s.qq u+(r.ids 4*s.sg*m.one:ℤ)*s.p u

def Source.H (s : Source) (q : Sub) (u : ℝ) : ℝ :=
  (q.d:ℝ)^2*4*(s.zden:ℝ)^2*(1+(s.z u)^2/4)
def Source.scale (s : Source) (q : Sub) (u : ℝ) : ℝ :=
  (q.d:ℝ)^4*(s.den:ℝ)^4*D*(s.H q u)^4

lemma pow12_rep (a : Hom w x y 1 0 (common w 1 q) (q.d:ℝ)) :
    Hom w x y 12 0 (pow12 (common w 1 q)) ((q.d:ℝ)^12) := by
  exact ((a.squared.mul a).pow4).changeVal (by ring)

lemma term_rep (s : Source) (t : Term) (m : Moment) (hq : 0<q.d) (hs : 0<s.den) :
    Hom w x y 4 0 (termPack w q s t m)
      ((q.d:ℝ)^4*(s.den:ℝ)^4*D*t.value s m (q.atPt x)) := by
  have a := xAxis w x y hq
  have hu := ((a.a.scale t.left).add (a.u.scale (t.right-t.left)))
  have hb := a.a.scale s.den
  have e : (q.d:ℝ)*t.left+(q.d:ℝ)*q.atPt x*(t.right-t.left) =
      ((q.d:ℝ)*s.den)*((t.left+(t.right-t.left)*q.atPt x)/(s.den:ℝ)) := by
    have hn : (s.den:ℝ) ≠ 0 := by positivity
    field_simp
  have he : (q.d:ℝ)*t.left+(q.d:ℝ)*q.atPt x*(t.right-t.left:ℤ) =
      ((q.d:ℝ)*s.den)*((t.left+(t.right-t.left)*q.atPt x)/(s.den:ℝ)) := by simpa using e
  have hp (p : Poly4) := (hu.changeVal he).pval hb p
  have ha := (((hp (t.patch.row.a (t.perm 0))).scale (m.x 0)).add
    ((hp (t.patch.row.a (t.perm 1))).scale (m.x 1))).add
    ((hp (t.patch.row.a (t.perm 2))).scale (m.x 2))
  apply ((ha.add ((hp (t.patch.row.a (t.perm 3))).scale (m.x 3))).sub
    ((hp t.patch.row.d).scale m.z)).changeVal
  simp only [Term.value,Term.at,Patch.pt,Near.Row.map,Fin.sum_univ_four]
  push_cast
  ring

lemma sumP_rep {I : Type} (xs : List I) (f : I → Pack) (g : I → ℝ) {n k : ℕ}
    (h : ∀ i ∈ xs, Hom w x y n k (f i) (g i)) :
    Hom w x y n k (sumP (xs.map f)) (xs.map g).sum := by
  induction xs with
  | nil => simpa [sumP] using Hom.zero w x y n k
  | cons a xs ih =>
    simpa [sumP] using (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

lemma chart_rep (s : Source) (hq : 0<q.d) (hs : 0<s.zden) :
    Hom w x y 8 0 (chartPack w q s).o ((s.H q (q.atPt x))^4) ∧
    Hom w x y 8 0 (chartPack w q s).p ((s.H q (q.atPt x))^4*s.p (q.atPt x)) ∧
    Hom w x y 8 0 (chartPack w q s).q ((s.H q (q.atPt x))^4*s.qq (q.atPt x)) := by
  have a := xAxis w x y hq
  let z := s.z (q.atPt x)
  let F : ℝ := (q.d:ℝ)^2*4*(s.zden:ℝ)^2
  have hz := (a.a.scale s.zl).add (a.u.scale (s.zr-s.zl))
  have he : (q.d:ℝ)*s.zl+(q.d:ℝ)*q.atPt x*(s.zr-s.zl:ℤ) = (q.d:ℝ)*s.zden*z := by
    dsimp [z,Source.z]
    have hn : (s.zden:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hz' := hz.changeVal he
  have hb := a.a.scale s.zden
  have hh := ((hb.squared.scale 4).add hz'.squared).changeVal
    (b:=F*(1+z^2/4)) (by dsimp [F]; push_cast; ring)
  have hc := ((hb.squared.scale 4).sub hz'.squared).changeVal
    (b:=F*(1-z^2/4)) (by dsimp [F]; push_cast; ring)
  have hv := ((hb.mul hz').scale 4).changeVal (b:=F*z) (by dsimp [F]; push_cast; ring)
  have hpos : 0 < 1+z^2/4 := by positivity
  refine ⟨hh.pow4.changeVal (by rfl),?_,?_⟩
  · apply ((hc.mul hv).mul (hc.squared.sub hv.squared)).changeVal
    change _ = (F*(1+z^2/4))^4*s.p (q.atPt x)
    unfold Source.p
    change _ = (F*(1+z^2/4))^4*(z*(1-z^2/4)*((1-z^2/4)^2-z^2)/(1+z^2/4)^4)
    field_simp
  · apply (hc.squared.mul hv.squared).changeVal
    change _ = (F*(1+z^2/4))^4*s.qq (q.atPt x)
    unfold Source.qq
    change _ = (F*(1+z^2/4))^4*(z^2*(1-z^2/4)^2/(1+z^2/4)^4)
    field_simp

lemma list_factor {I : Type} (xs : List I) (f : I → ℝ) (A : ℝ) :
    (xs.map (fun t => A*f t)).sum = A*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,mul_add]

lemma row_rep (s : Source) (r : Row) (m : Moment) (hq : 0<q.d)
    (hs : 0<s.den) (hz : 0<s.zden) :
    Hom w x y 12 0 (rowPack w q s r m)
      (s.scale q (q.atPt x)*r.value s m (q.atPt x)) := by
  have a := xAxis w x y hq
  obtain ⟨ho,hp,hqq⟩ := chart_rep (w:=w) (x:=x) (y:=y) s hq hz
  let A : ℝ := (q.d:ℝ)^4*(s.den:ℝ)^4*D
  have ht (t : Term) : Hom w x y 4 0 (termPack w q s t m*K t.weight)
      (A*((t.weight:ℝ)*t.value s m (q.atPt x))) :=
    ((term_rep s t m hq hs).scale t.weight).changeVal (by dsimp [A]; ring)
  have hv := sumP_rep r.terms (fun t => termPack w q s t m*K t.weight)
    (fun t => A*((t.weight:ℝ)*t.value s m (q.atPt x))) (fun t _ => ht t)
  have hA := ((a.a.scale s.den).pow4.scale D).changeVal (b:=A) (by dsimp [A]; push_cast; ring)
  have hc := ((ho.scale (idConst s r m)).add (hqq.scale (r.ids 3*m.one))).add
    (hp.scale (r.ids 4*s.sg*m.one))
  apply ((hv.mul ho).add (hA.mul hc)).changeVal
  rw [list_factor]
  unfold Source.scale Row.value
  dsimp [A]
  ring

lemma scale_pos (s : Source) (hq : 0<q.d) (hs : 0<s.den) (hz : 0<s.zden) (u : ℝ) :
    0<s.scale q u := by
  unfold Source.scale Source.H
  have hd : (0:ℝ)<D := d_pos
  positivity

theorem check_sound (s : Source) (r t : Row) (m n : Moment) (hs : 0<s.den)
    (hz : 0<s.zden) {v : Tree}
    (h : test (fun a _ => check w a s r t m n) v = true) :
    ∀ u ∈ UnitI, 0<r.value s n u+t.value s m u := by
  have ht := test_sound (P:=fun u _ => 0<r.value s n u+t.value s m u) h (by
    intro a b ha hb hc x hx y hy
    have er := row_rep (w:=w) (x:=x) (y:=y) s r n ha hs hz
    have et := row_rep (w:=w) (x:=x) (y:=y) s t m ha hs hz
    have ep := pow12_rep (xAxis w x y ha).a
    have he := ((er.add et).sub ep).sound (by decide) (by decide : slot 12 0<13) hx hy hc
    have hp : 0<(a.d:ℝ)^12 := by positivity
    have hf := scale_pos s ha hs hz (a.atPt x)
    apply pos_of_mul_pos_right _ hf.le
    nlinarith only [he,hp])
  intro u hu
  exact ht u hu 0 ⟨le_rfl,zero_le_one⟩


theorem checkAll_sound (s : Source) (rs : Fin 3 → Row)
    (ms : Bool → Bool → Fin 3 → Moment) (hs : 0<s.den) (hz : 0<s.zden)
    (h : checkAll w s rs ms = true) :
    ∀ i j r e, ∀ u ∈ UnitI, 0<(rs i).value s (ms r e j) u+(rs j).value s (ms r e i) u := by
  have h3 (i : Fin 3) : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
  have hb (r : Bool) : r ∈ [false,true] := by cases r <;> simp
  have go (i j : Fin 3) (hij : i≤j) (r e : Bool) :
      ∀ u ∈ UnitI, 0<(rs i).value s (ms r e j) u+(rs j).value s (ms r e i) u := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i (h3 i)) j (h3 j)
    simp only [if_pos hij] at h1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 r (hb r)) e (hb e)
    exact check_sound s (rs i) (rs j) (ms r e i) (ms r e j) hs hz h2
  intro i j r e u hu
  rcases le_total i j with hij|hji
  · exact go i j hij r e u hu
  · simpa only [add_comm] using go j i hji r e u hu
end
end Kuramoto.Middle.SignedScalar
