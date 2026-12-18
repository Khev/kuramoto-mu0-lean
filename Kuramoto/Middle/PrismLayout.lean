import Kuramoto.Middle.PrismAssembly
/-! Explicit layouts connect scalar patch choices to fixed integrated recipes. -/
namespace Kuramoto.Middle.PrismAssembly
open Kuramoto.Near Mu0 Finset SignedScalar

structure Recipe where
  n : ℕ
  patches : Fin n → List Patch
  checked : ∀ i, BaseVerified (patches i)
  weight : Fin n → ℤ
  nonneg : ∀ i, 0 ≤ weight i
  turn : Fin n → Fin 4
  reflect : Fin n → Bool
  ids : Fin 5 → ℤ

structure TermFits (R : Recipe) (i : Fin R.n) (s : Source) (t : Term) : Prop where
  mem : t.patch ∈ R.patches i
  weight : t.weight=R.weight i
  perm : t.perm=axes (R.turn i) (R.reflect i)
  left : 0 ≤ t.left ∧ t.left ≤ s.den
  right : 0 ≤ t.right ∧ t.right ≤ s.den
  tag : t.patch.j=axes (R.turn i) (R.reflect i) s.label
  xleft : ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.left:ℚ)/s.den)/1000 =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zl:ℚ)/s.zden)
  xright : ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.right:ℚ)/s.den)/1000 =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zr:ℚ)/s.zden)

/-- Computable layout obligations are batched; base membership remains explicit. -/
def NumericFits (R : Recipe) (i : Fin R.n) (s : Source) (t : Term) : Prop :=
  t.weight=R.weight i ∧ (∀ j, t.perm j=axes (R.turn i) (R.reflect i) j) ∧
  (0 ≤ t.left ∧ t.left ≤ s.den) ∧ (0 ≤ t.right ∧ t.right ≤ s.den) ∧
  t.patch.j=axes (R.turn i) (R.reflect i) s.label ∧
  ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.left:ℚ)/s.den)/1000 =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zl:ℚ)/s.zden) ∧
  ((t.patch.lo:ℚ)+(t.patch.hi-t.patch.lo:ℤ)*(t.right:ℚ)/s.den)/1000 =
    (Cone.sign (R.reflect i):ℚ)*s.sg*((s.zr:ℚ)/s.zden)

instance (R : Recipe) (i : Fin R.n) (s : Source) (t : Term) :
    Decidable (NumericFits R i s t) := by unfold NumericFits; infer_instance

lemma TermFits.of_numeric {R : Recipe} {i : Fin R.n} {s : Source} {t : Term}
    (hm : t.patch ∈ R.patches i) (h : NumericFits R i s t) : TermFits R i s t :=
  ⟨hm,h.1,funext h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

structure Layout (R : Recipe) (s : Source) (r : SignedScalar.Row) where
  terms : Fin R.n → Term
  eq : r.terms=List.ofFn terms
  ids : r.ids=R.ids
  fits : ∀ i, TermFits R i s (terms i)

noncomputable section

lemma TermFits.unit {R : Recipe} {i : Fin R.n} {s : Source} {t : Term}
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

lemma TermFits.coordinate {R : Recipe} {i : Fin R.n} {s : Source} {t : Term}
    (h : TermFits R i s t) (u : ℝ) :
    (t.at s u).x=(Cone.sign (R.reflect i):ℝ)*(s.sg:ℝ)*s.z u := by
  have hl := congrArg (fun q : ℚ => (q:ℝ)) h.xleft
  have hr := congrArg (fun q : ℚ => (q:ℝ)) h.xright
  push_cast at hl hr
  unfold Term.at Patch.pt Source.z
  dsimp only
  push_cast
  linear_combination (1-u)*hl+u*hr

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

/-- All selected source cases must implement the same fixed recipe. -/
theorem recipe_safe (R : Recipe) (O : OrderedSheets s.θ) (hd : DegreeGE s m)
    (src : V → Source) (rows : V → SignedScalar.Row) (u : V → ℝ)
    (lay : ∀ v, Layout R (src v) (rows v))
    (hs : ∀ v, 0<(src v).den) (hu : ∀ v, u v ∈ UnitI)
    (hj : ∀ v, (src v).label=O.label v)
    (hx : ∀ v, ((src v).sg:ℝ)*(src v).z (u v)=chart (O.offset v))
    (hq : ∀ v, (src v).qq (u v)=(1-Real.cos (4*O.offset v))/8)
    (hp : ∀ v, ((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4) :
    avg (fun v => eval (rows v) (src v) O.X O.sheets.z (u v)) ≤ 0 := by
  let f (i : Fin R.n) (v : V) := ((lay v).terms i).at (src v) (u v)
  have hf (i : Fin R.n) := (R.checked i).sound
  have hb (i : Fin R.n) (v : V) : 0 ≤ (f i v).r.b :=
    (hf i).1 _ ((lay v).fits i).mem _ (((lay v).fits i).unit (hs v) (hu v))
  have he (i : Fin R.n) (v w : V) : Middle.PairGood (f i v) (f i w) :=
    (hf i).2 _ ((lay v).fits i).mem _ ((lay w).fits i).mem
      _ (((lay v).fits i).unit (hs v) (hu v)) _ (((lay w).fits i).unit (hs w) (hu w))
  have fj (i : Fin R.n) (v : V) : (f i v).j=axes (R.turn i) (R.reflect i) (O.label v) := by
    change ((lay v).terms i).patch.j= _
    rw [((lay v).fits i).tag,hj v]
  have fx (i : Fin R.n) (v : V) :
      (f i v).x=(Cone.sign (R.reflect i):ℝ)*chart (O.offset v) := by
    change (((lay v).terms i).at (src v) (u v)).x= _
    rw [((lay v).fits i).coordinate,mul_assoc,hx v]
  have safe (i : Fin R.n) := SignedTransport.sampled_safe O (R.turn i) (R.reflect i)
    (f i) (fj i) (fx i) (hb i) (he i) hd
  have eq (v : V) : eval (rows v) (src v) O.X O.sheets.z (u v)=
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
  simp_rw [eq]
  apply SignedIdentities.with_correction
  rw [avg_sum]
  apply sum_nonpos; intro i _
  rw [avg_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast R.nonneg i) (safe i)
end
end Kuramoto.Middle.PrismAssembly
