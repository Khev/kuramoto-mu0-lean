import Kuramoto.Middle.PriceLayout
import Kuramoto.Middle.LowAssembly
import Kuramoto.Middle.OrderedBudget
namespace Kuramoto.Middle.LowLayout
open Kuramoto.Near Mu0 Finset SignedScalar
open PrismAssembly
open PolygonAssembly (point)
noncomputable def qextra (c : Fin 7 → ℚ) (X : Fin 4 → ℝ) (z F : ℝ) :=
  (∑ d : Fin 4,(c ⟨d.val,by omega⟩:ℝ)*X d)+(c 4:ℝ)*z+(c 5:ℝ)+(c 6:ℝ)*F

def PaidVerified (ps : List Patch) (N : ℕ) (t : Fin 4) (r : Bool)
    (plain qcoeff : Fin 7 → ℚ) (omega : ℚ) (j : Fin 4) (H : ℚ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ), O.sheets.z≤(H:ℝ)^2 →
    ∀ f : V → Atom,
      (∀ v, ∃ p ∈ ps, ∃ u ∈ UnitI, f v=point N p u) →
      (∀ v, (f v).j=axes t r (O.label v)) →
      (∀ v, (f v).x=Cone.sign r*chart (O.offset v)) →
      avg (fun v => (∑ k,(f v).r.a (axes t r k)*O.X k)-(f v).r.d*O.sheets.z+
        qextra plain O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
        O.sheets.q v*qextra qcoeff O.X O.sheets.z (Middle.debit j (Exterior.abc O)))+
        (omega:ℝ)/2*OrderedBudget.opposite O≤0

theorem paid_congr {ps N t r p q omega j H p' q' omega'}
    (h : PaidVerified ps N t r p q omega j H)
    (hp : ∀ d,p d=p' d) (hq : ∀ d,q d=q' d) (hw : omega=omega') :
    PaidVerified ps N t r p' q' omega' j H := by
  have hp' := funext hp
  have hq' := funext hq
  rw [← hp',← hq',← hw]
  exact h

structure Recipe (j : Fin 4) (H : ℚ) where
  n : ℕ
  patches : Fin n → List Patch
  denom : Fin n → ℕ
  weight : Fin n → ℤ
  nonneg : ∀ i, 0 ≤ weight i
  turn : Fin n → Fin 4
  reflect : Fin n → Bool
  plain : Fin n → Fin 7 → ℚ
  qcoeff : Fin n → Fin 7 → ℚ
  omega : Fin n → ℚ
  checked : ∀ i, PaidVerified (patches i) (denom i) (turn i) (reflect i)
    (plain i) (qcoeff i) (omega i) j H
  budget : 0≤∑ i,(weight i:ℚ)*omega i
  ids : Fin 5 → ℤ

variable {j : Fin 4} {H : ℚ}
structure TermFits (R : Recipe j H) (i : Fin R.n) (s : Source) (t : Term) : Prop where
  mem : t.patch ∈ R.patches i
  weight : t.weight=R.weight i
  perm : t.perm=axes (R.turn i) (R.reflect i)
  left : 0 ≤ t.left ∧ t.left ≤ s.den
  right : 0 ≤ t.right ∧ t.right ≤ s.den
  tag : t.patch.j=axes (R.turn i) (R.reflect i) s.label
  xleft : ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.left:ℚ)/s.den)/(R.denom i:ℚ) =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zl:ℚ)/s.zden)
  xright : ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.right:ℚ)/s.den)/(R.denom i:ℚ) =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zr:ℚ)/s.zden)

/-- Computable layout obligations are batched; base membership remains explicit. -/
def NumericFits (R : Recipe j H) (i : Fin R.n) (s : Source) (t : Term) : Prop :=
  t.weight=R.weight i ∧ (∀ j, t.perm j=axes (R.turn i) (R.reflect i) j) ∧
  (0 ≤ t.left ∧ t.left ≤ s.den) ∧ (0 ≤ t.right ∧ t.right ≤ s.den) ∧
  t.patch.j=axes (R.turn i) (R.reflect i) s.label ∧
  ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.left:ℚ)/s.den)/(R.denom i:ℚ) =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zl:ℚ)/s.zden) ∧
  ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.right:ℚ)/s.den)/(R.denom i:ℚ) =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zr:ℚ)/s.zden)

instance (R : Recipe j H) (i : Fin R.n) (s : Source) (t : Term) :
    Decidable (NumericFits R i s t) := by unfold NumericFits; infer_instance

lemma TermFits.of_numeric {R : Recipe j H} {i : Fin R.n} {s : Source} {t : Term}
    (hm : t.patch ∈ R.patches i) (h : NumericFits R i s t) : TermFits R i s t :=
  ⟨hm,h.1,funext h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

structure Layout (R : Recipe j H) (s : Source) (r : LowScalar.Row) where
  terms : Fin R.n → Term
  eq : r.affine.terms=List.ofFn terms
  ids : r.affine.ids=R.ids
  fits : ∀ i, TermFits R i s (terms i)
  plain : ∀ d,(r.plain d:ℚ)=∑ i,(R.weight i:ℚ)*R.plain i d
  qcoeff : ∀ d,(r.qcoeff d:ℚ)=∑ i,(R.weight i:ℚ)*R.qcoeff i d

noncomputable section

lemma TermFits.unit {R : Recipe j H} {i : Fin R.n} {s : Source} {t : Term}
    (h : TermFits R i s t) (hs : 0<s.den) {u : ℝ} (hu : u ∈ UnitI) :
    (t.left+(t.right-t.left)*u)/(s.den:ℝ) ∈ UnitI := by
  have hd : (0:ℝ)<s.den := by exact_mod_cast hs
  have h0 : (0:ℝ) ≤ t.left := by exact_mod_cast h.left.1
  have h1 : (t.left:ℝ) ≤ s.den := by exact_mod_cast h.left.2
  have h2 : (0:ℝ) ≤ t.right := by exact_mod_cast h.right.1
  have h3 : (t.right:ℝ) ≤ s.den := by exact_mod_cast h.right.2
  have hl := mul_nonneg h0 (sub_nonneg.mpr hu.2)
  have hr := mul_nonneg h2 hu.1
  have hl' := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu.2)
  have hr' := mul_nonneg (sub_nonneg.mpr h3) hu.1
  constructor
  · apply div_nonneg _ hd.le; nlinarith only [hl,hr]
  · apply (div_le_one hd).mpr; nlinarith only [hl',hr']

lemma TermFits.coordinate {R : Recipe j H} {i : Fin R.n} {s : Source} {t : Term}
    (h : TermFits R i s t) (u : ℝ) :
    (point (R.denom i) t.patch ((t.left+(t.right-t.left)*u)/(s.den:ℝ))).x=(Cone.sign (R.reflect i):ℝ)*(s.sg:ℝ)*s.z u := by
  have hl := congrArg (fun q : ℚ => (q:ℝ)) h.xleft
  have hr := congrArg (fun q : ℚ => (q:ℝ)) h.xright
  push_cast at hl hr
  unfold point Source.z
  dsimp only
  push_cast
  linear_combination (1-u)*hl+u*hr

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

/-- All selected source cases must implement the same fixed recipe. -/
theorem recipe_safe (R : Recipe j H) (O : OrderedSheets s.θ) (hd : DegreeGE s m)
    (src : V → Source) (rows : V → LowScalar.Row) (u : V → ℝ)
    (lay : ∀ v, Layout R (src v) (rows v))
    (hs : ∀ v, 0<(src v).den) (hu : ∀ v, u v ∈ UnitI)
    (hj : ∀ v, (src v).label=O.label v)
    (hx : ∀ v, ((src v).sg:ℝ)*(src v).z (u v)=chart (O.offset v))
    (hq : ∀ v, (src v).qq (u v)=(1-Real.cos (4*O.offset v))/8)
    (hp : ∀ v, ((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4)
    (hqactual : ∀ v,(src v).qq (u v)=O.sheets.q v)
    (hz : O.sheets.z≤(H:ℝ)^2) :
    avg (fun v => LowAssembly.eval (rows v) (src v) O.X O.sheets.z
      (Middle.debit j (Exterior.abc O)) (u v)) ≤ 0 := by
  let f (i : Fin R.n) (v : V) := point (R.denom i) ((lay v).terms i).patch
    ((((lay v).terms i).left+(((lay v).terms i).right-((lay v).terms i).left)*u v)/((src v).den:ℝ))
  have fj (i : Fin R.n) (v : V) : (f i v).j=axes (R.turn i) (R.reflect i) (O.label v) := by
    change ((lay v).terms i).patch.j= _
    rw [((lay v).fits i).tag,hj v]
  have fx (i : Fin R.n) (v : V) :
      (f i v).x=(Cone.sign (R.reflect i):ℝ)*chart (O.offset v) := by
    change (point (R.denom i) ((lay v).terms i).patch
      ((((lay v).terms i).left+(((lay v).terms i).right-((lay v).terms i).left)*u v)/((src v).den:ℝ))).x= _
    rw [((lay v).fits i).coordinate,mul_assoc,hx v]
  have safe (i : Fin R.n) := R.checked i V s hd O hz (f i)
    (fun v => ⟨_,((lay v).fits i).mem,_,((lay v).fits i).unit (hs v) (hu v),rfl⟩)
    (fj i) (fx i)
  have eq (v : V) : PrismAssembly.eval (rows v).affine (src v) O.X O.sheets.z (u v)=
      (∑ i,(R.weight i:ℝ)*((∑ j,(f i v).r.a (axes (R.turn i) (R.reflect i) j)*O.X j)-
        (f i v).r.d*O.sheets.z))+SignedIdentities.correction O (fun j => (R.ids j:ℝ)) v := by
    unfold eval SignedIdentities.correction
    rw [(lay v).eq,List.map_ofFn,List.sum_ofFn,(lay v).ids,hq v]
    simp only [hj v,Function.comp_apply]
    simp_rw [mul_assoc,hp v]
    have ht : (∑ i, (((lay v).terms i).weight:ℝ)*
        ((∑ j, (((lay v).terms i).at (src v) (u v)).r.a (((lay v).terms i).perm j)*O.X j)-
          (((lay v).terms i).at (src v) (u v)).r.d*O.sheets.z))=
      ∑ i,(R.weight i:ℝ)*((∑ j,(f i v).r.a (axes (R.turn i) (R.reflect i) j)*O.X j)-
        (f i v).r.d*O.sheets.z) := by
      apply sum_congr rfl; intro i _
      rw [((lay v).fits i).weight,((lay v).fits i).perm]
      simp [f,point,Term.at,Patch.pt,Row.map,Int.cast_sub]
    rw [ht]
    generalize (∑ i,(R.weight i:ℝ)*((∑ j,(f i v).r.a (axes (R.turn i) (R.reflect i) j)*O.X j)-
      (f i v).r.d*O.sheets.z))=C
    have label_id (j : Fin 4) :
        (if j=0 then 0 else (R.ids ⟨j.val-1,by omega⟩:ℝ)) =
          (R.ids 0:ℝ)*(if j=1 then 1 else 0)+
          (R.ids 1:ℝ)*(if j=2 then 1 else 0)+
          (R.ids 2:ℝ)*(if j=3 then 1 else 0) := by
      fin_cases j <;> norm_num
    rw [label_id]
    ring
  have ex (c : Fin 7 → ℤ) (cc : Fin R.n → Fin 7 → ℚ)
      (hc : ∀ d,(c d:ℚ)=∑ i,(R.weight i:ℚ)*cc i d) :
      LowAssembly.extra c O.X O.sheets.z (Middle.debit j (Exterior.abc O))=
        ∑ i,(R.weight i:ℝ)*qextra (cc i) O.X O.sheets.z (Middle.debit j (Exterior.abc O)) := by
    have hh (d : Fin 7) : (c d:ℝ)=∑ i,(R.weight i:ℝ)*(cc i d:ℝ) := by
      exact_mod_cast hc d
    unfold LowAssembly.extra qextra
    simp only [Fin.sum_univ_four]
    simp_rw [hh,sum_mul]
    simp only [qextra,Fin.sum_univ_four,mul_add,sum_add_distrib,mul_assoc]
  have full (v : V) :
      LowAssembly.eval (rows v) (src v) O.X O.sheets.z (Middle.debit j (Exterior.abc O)) (u v)=
      (∑ i,(R.weight i:ℝ)*((∑ k,(f i v).r.a (axes (R.turn i) (R.reflect i) k)*O.X k)-
        (f i v).r.d*O.sheets.z+qextra (R.plain i) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
        O.sheets.q v*qextra (R.qcoeff i) O.X O.sheets.z (Middle.debit j (Exterior.abc O))))+
        SignedIdentities.correction O (fun k => (R.ids k:ℝ)) v := by
    unfold LowAssembly.eval
    rw [eq,ex _ _ (lay v).plain,ex _ _ (lay v).qcoeff,hqactual]
    simp only [mul_add,sum_add_distrib]
    rw [mul_sum]
    have heq : (∑ i,O.sheets.q v*((R.weight i:ℝ)*qextra (R.qcoeff i) O.X O.sheets.z (Middle.debit j (Exterior.abc O))))=
        ∑ i,(R.weight i:ℝ)*(O.sheets.q v*qextra (R.qcoeff i) O.X O.sheets.z (Middle.debit j (Exterior.abc O))) := by
      apply sum_congr rfl; intro i _; ring
    rw [heq]
    ring
  simp_rw [full]
  apply SignedIdentities.with_correction
  rw [avg_sum]
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) =>
    mul_le_mul_of_nonneg_left (show avg (fun v =>
      (∑ k,(f i v).r.a (axes (R.turn i) (R.reflect i) k)*O.X k)-(f i v).r.d*O.sheets.z+
      qextra (R.plain i) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
      O.sheets.q v*qextra (R.qcoeff i) O.X O.sheets.z (Middle.debit j (Exterior.abc O)))≤
      -(R.omega i:ℝ)/2*OrderedBudget.opposite O by linarith only [safe i])
      (show (0:ℝ)≤R.weight i by exact_mod_cast R.nonneg i))
  simp_rw [avg_mul]
  apply hsum.trans
  have hb : (0:ℝ)≤∑ i,(R.weight i:ℝ)*(R.omega i:ℝ) := by exact_mod_cast R.budget
  have hop := OrderedBudget.opposite_nonneg O
  have he : (∑ i,(R.weight i:ℝ)*(-(R.omega i:ℝ)/2*OrderedBudget.opposite O))=
      -(∑ i,(R.weight i:ℝ)*(R.omega i:ℝ))/2*OrderedBudget.opposite O := by
    calc
      _ = ∑ i,((R.weight i:ℝ)*(R.omega i:ℝ))*(-OrderedBudget.opposite O/2) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [← sum_mul]; ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by norm_num)) hop

end
end Kuramoto.Middle.LowLayout
