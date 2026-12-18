import Kuramoto.Middle.HomPriceProxy
import Kuramoto.Middle.PriceLayout
import Kuramoto.Middle.TiltedAssembly
/-! Fixed raw/dense recipes with the actual constant incident credit used by M6. -/
namespace Kuramoto.Middle.PaidLayout
open Kuramoto.Near Mu0 Homogeneous Finset SignedScalar
noncomputable section
set_option maxHeartbeats 500000
set_option autoImplicit false

structure Ingredient (j : Fin 4) where
  n : ℕ
  r : ℕ
  packet : Packet n r
  signs : PacketSigns packet
  factor : ℤ
  factor_nonneg : 0 ≤ factor
  weight : ℤ
  weight_nonneg : 0 ≤ weight
  theta : ℚ
  turn : Fin 4
  reflect : Bool
  incident : packet.inc=4 ∨ packet.inc.val=(axes turn reflect j).val

structure Fits {j : Fin 4} (G : Ingredient j) (s : Source) (t : Term) where
  q : Piece
  mem : q∈G.packet.pieces
  weight : t.weight=G.weight
  perm : t.perm=axes G.turn G.reflect
  left : 0 ≤ t.left ∧ t.left ≤ s.den
  right : 0 ≤ t.right ∧ t.right ≤ s.den
  tag : q.j=axes G.turn G.reflect s.label
  xleft : q.lo+(q.hi-q.lo)*(t.left:ℚ)/s.den=
    (Cone.sign G.reflect:ℚ)*s.sg*((s.zl:ℚ)/s.zden)
  xright : q.lo+(q.hi-q.lo)*(t.right:ℚ)/s.den=
    (Cone.sign G.reflect:ℚ)*s.sg*((s.zr:ℚ)/s.zden)
  matched : HomPriceProxy.check G.packet q G.factor G.theta G.turn G.reflect t.patch=true

def NumericFits {j : Fin 4} (G : Ingredient j) (s : Source) (t : Term) (q : Piece) : Prop :=
  q∈G.packet.pieces ∧ t.weight=G.weight ∧ (∀ k,t.perm k=axes G.turn G.reflect k) ∧
  (0 ≤ t.left ∧ t.left ≤ s.den) ∧ (0 ≤ t.right ∧ t.right ≤ s.den) ∧
  q.j=axes G.turn G.reflect s.label ∧
  q.lo+(q.hi-q.lo)*(t.left:ℚ)/s.den=(Cone.sign G.reflect:ℚ)*s.sg*((s.zl:ℚ)/s.zden) ∧
  q.lo+(q.hi-q.lo)*(t.right:ℚ)/s.den=(Cone.sign G.reflect:ℚ)*s.sg*((s.zr:ℚ)/s.zden) ∧
  HomPriceProxy.check G.packet q G.factor G.theta G.turn G.reflect t.patch=true
instance {j} (G : Ingredient j) (s : Source) (t : Term) (q : Piece) :
    Decidable (NumericFits G s t q) := by unfold NumericFits; infer_instance
def Fits.of_numeric {j} {G : Ingredient j} {s : Source} {t : Term} (q : Piece)
    (h : NumericFits G s t q) : Fits G s t := by
  rcases h with ⟨hm,hw,hp,hl,hr,hj,hx,hy,hc⟩
  exact ⟨q,hm,hw,funext hp,hl,hr,hj,hx,hy,hc⟩

def Position {j : Fin 4} (G : Ingredient j) (s : Source) (t : Term) (q : Piece) : Prop :=
  t.weight=G.weight ∧ (∀ k,t.perm k=axes G.turn G.reflect k) ∧
  (0 ≤ t.left ∧ t.left ≤ s.den) ∧ (0 ≤ t.right ∧ t.right ≤ s.den) ∧
  q.j=axes G.turn G.reflect s.label ∧
  q.lo+(q.hi-q.lo)*(t.left:ℚ)/s.den=(Cone.sign G.reflect:ℚ)*s.sg*((s.zl:ℚ)/s.zden) ∧
  q.lo+(q.hi-q.lo)*(t.right:ℚ)/s.den=(Cone.sign G.reflect:ℚ)*s.sg*((s.zr:ℚ)/s.zden)
instance {j} (G : Ingredient j) (s : Source) (t : Term) (q : Piece) :
    Decidable (Position G s t q) := by unfold Position; infer_instance
def Fits.of_position {j} {G : Ingredient j} {s : Source} {t : Term} (q : Piece)
    (hm : q∈G.packet.pieces) (h : Position G s t q)
    (hc : HomPriceProxy.check G.packet q G.factor G.theta G.turn G.reflect t.patch=true) : Fits G s t := by
  rcases h with ⟨hw,hp,hl,hr,hj,hx,hy⟩
  exact ⟨q,hm,hw,funext hp,hl,hr,hj,hx,hy,hc⟩

def localAt (t : Term) (s : Source) (u : ℝ) :=
  (t.left+(t.right-t.left)*u)/(s.den:ℝ)
lemma Fits.unit {j} {G : Ingredient j} {s : Source} {t : Term} (h : Fits G s t)
    (hs : 0 < s.den) {u : ℝ} (hu : u∈UnitI) : localAt t s u∈UnitI := by
  have hd : (0:ℝ)<s.den := by exact_mod_cast hs
  have h0 : (0:ℝ) ≤ t.left := by exact_mod_cast h.left.1
  have h1 : (t.left:ℝ) ≤ s.den := by exact_mod_cast h.left.2
  have h2 : (0:ℝ) ≤ t.right := by exact_mod_cast h.right.1
  have h3 : (t.right:ℝ) ≤ s.den := by exact_mod_cast h.right.2
  have a := mul_nonneg h0 (sub_nonneg.mpr hu.2)
  have b := mul_nonneg h2 hu.1
  have c := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu.2)
  have d := mul_nonneg (sub_nonneg.mpr h3) hu.1
  constructor
  · apply div_nonneg _ hd.le; nlinarith only [a,b]
  · apply (div_le_one hd).mpr; nlinarith only [c,d]
lemma Fits.coordinate {j} {G : Ingredient j} {s : Source} {t : Term}
    (h : Fits G s t) (u : ℝ) :
    h.q.x (localAt t s u)=(Cone.sign G.reflect:ℝ)*(s.sg:ℝ)*s.z u := by
  have hl := congrArg (fun q : ℚ => (q:ℝ)) h.xleft
  have hr := congrArg (fun q : ℚ => (q:ℝ)) h.xright
  push_cast at hl hr
  unfold Piece.x localAt Source.z
  push_cast
  linear_combination (1-u)*hl+u*hr

def termCost (t : Term) (s : Source) (X : Fin 4 → ℝ) (z u : ℝ) :=
  (∑ k,(t.at s u).r.a (t.perm k)*X k)-(t.at s u).r.d*z

lemma debit_eq (j : Fin 4) (X : Fin 4 → ℝ) (hs : ∑ k,X k=1) (hj : j=1 ∨ j=2) :
    Near.Middle.debit j (X 1,X 2,X 3)=X j*(m-X j)-(X 0+X 3)^2/2 := by
  rw [Fin.sum_univ_four] at hs
  rcases hj with rfl|rfl <;> norm_num [Near.Middle.debit,Near.Middle.maxcoord,Near.Middle.totalWC]
  all_goals rw [show X 0=1-X 1-X 2-X 3 by linarith only [hs]]; ring

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
theorem dense_safe {j : Fin 4} (G : Ingredient j) (hj : j=1 ∨ j=2)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (src : V → Source) (ts : V → Term) (u : V → ℝ)
    (fits : ∀ v,Fits G (src v) (ts v)) (hs : ∀ v,0 < (src v).den)
    (hu : ∀ v,u v∈UnitI) (hl : ∀ v,(src v).label=O.label v)
    (hx : ∀ v,((src v).sg:ℝ)*(src v).z (u v)=chart (O.offset v)) :
    avg (fun v => termCost (ts v) (src v) O.X O.sheets.z (u v)+
      (G.factor:ℝ)*(G.packet.fee:ℝ)*Near.Middle.debit j (Exterior.abc O)) ≤ 0 := by
  let q := fun v => (fits v).q
  let vlocal := fun v => localAt (ts v) (src v) (u v)
  have htag (v) : (q v).j=axes G.turn G.reflect (O.label v) := by
    rw [show (q v).j=axes G.turn G.reflect (src v).label from (fits v).tag,hl]
  have hcoord (v) : (q v).x (vlocal v)=(Cone.sign G.reflect:ℝ)*chart (O.offset v) := by
    rw [show (q v).x (vlocal v)=(Cone.sign G.reflect:ℝ)*((src v).sg:ℝ)*(src v).z (u v)
      from (fits v).coordinate (u v),mul_assoc,hx]
  have h := M6Transport.credited G.packet G.signs hd O j G.turn G.reflect G.incident
    q vlocal (fun v => (fits v).mem) (fun v => (fits v).unit (hs v) (hu v)) htag hcoord
    G.theta (fun _ => 1) (fun _ => zero_le_one) (by rw [avg_const])
  simp only [one_mul] at h
  have hg : (0:ℝ) ≤ G.packet.omega := by
    have hc := G.signs.valid
    simp only [checked,Bool.and_eq_true] at hc
    exact_mod_cast (of_decide_eq_true hc.1.2).2.1
  have hn : -((G.packet.omega:ℝ)/2)*OrderedBudget.opposite O ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hg (by norm_num))) (OrderedBudget.opposite_nonneg O)
  have hc := mul_le_mul_of_nonneg_left (h.trans hn) (show (0:ℝ) ≤ G.factor by exact_mod_cast G.factor_nonneg)
  rw [← avg_mul] at hc
  have he (v : V) :
      termCost (ts v) (src v) O.X O.sheets.z (u v)+
        (G.factor:ℝ)*(G.packet.fee:ℝ)*Near.Middle.debit j (Exterior.abc O) =
      (G.factor:ℝ)*((q v).x (vlocal v)^2*(m*(q v).b.val (vlocal v)-
        (∑ k,((q v).a (axes G.turn G.reflect k)).val (vlocal v)*O.X k)+
        (q v).d.val (vlocal v)*((G.packet.H:ℝ)^2-O.sheets.z))+
        (G.packet.fee:ℝ)*massTilt j G.theta O.X) := by
    unfold termCost Term.at
    change (∑ k,Poly4.val (vlocal v) ((ts v).patch.row.a ((ts v).perm k))*O.X k)-
      Poly4.val (vlocal v) (ts v).patch.row.d*O.sheets.z+_= _
    rw [(fits v).perm,HomPriceProxy.sound G.packet (q v) G.factor G.theta G.turn G.reflect
      (ts v).patch (fits v).matched O.X O.mass_one O.sheets.z (vlocal v)]
    change _+(G.factor:ℝ)*(G.packet.fee:ℝ)*Near.Middle.debit j (O.X 1,O.X 2,O.X 3)=_
    rw [debit_eq j O.X O.mass_one hj]
    unfold massTilt
    ring
  simpa only [he,mul_zero] using hc

structure Recipe (j : Fin 4) where
  raw : PolygonAssembly.Recipe
  n : ℕ
  dense : Fin n → Ingredient j
structure Layout {j} (R : Recipe j) (s : Source) (r : TiltedScalar.Row) where
  raw : SignedScalar.Row
  rawLayout : PolygonAssembly.Layout R.raw s raw
  terms : Fin R.n → Term
  fits : ∀ i,Fits (R.dense i) s (terms i)
  terms_eq : r.affine.terms=raw.terms++List.ofFn terms
  ids_eq : r.affine.ids=raw.ids
  fee_eq : (r.fee:ℚ)=∑ i,((R.dense i).weight:ℚ)*(R.dense i).factor*(R.dense i).packet.fee

lemma eval_split {j} {R : Recipe j} {s : Source} {r : TiltedScalar.Row}
    (h : Layout R s r) (X : Fin 4 → ℝ) (z F u : ℝ) :
    TiltedAssembly.eval r s X z F u=PrismAssembly.eval h.raw s X z u+
      ∑ i,((R.dense i).weight:ℝ)*(termCost (h.terms i) s X z u+
        ((R.dense i).factor:ℝ)*((R.dense i).packet.fee:ℝ)*F) := by
  have hf : (r.fee:ℝ)=∑ i,((R.dense i).weight:ℝ)*((R.dense i).factor:ℝ)*((R.dense i).packet.fee:ℝ) := by
    exact_mod_cast h.fee_eq
  have hw (i : Fin R.n) : (h.terms i).weight=(R.dense i).weight := (h.fits i).weight
  have ha : PrismAssembly.eval r.affine s X z u=PrismAssembly.eval h.raw s X z u+
      ∑ i,((R.dense i).weight:ℝ)*termCost (h.terms i) s X z u := by
    unfold PrismAssembly.eval
    rw [h.terms_eq,h.ids_eq,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,hw]
    unfold termCost
    ring
  unfold TiltedAssembly.eval
  rw [ha,hf]
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  ring

theorem recipe_safe {j : Fin 4} (R : Recipe j) (hj : j=1 ∨ j=2)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (src : V → Source) (rs : V → TiltedScalar.Row) (u : V → ℝ)
    (lay : ∀ v,Layout R (src v) (rs v))
    (hs : ∀ v,0 < (src v).den) (hu : ∀ v,u v∈UnitI)
    (hl : ∀ v,(src v).label=O.label v)
    (hx : ∀ v,((src v).sg:ℝ)*(src v).z (u v)=chart (O.offset v))
    (hqq : ∀ v,(src v).qq (u v)=(1-Real.cos (4*O.offset v))/8)
    (hpp : ∀ v,((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4) :
    avg (fun v => TiltedAssembly.eval (rs v) (src v) O.X O.sheets.z
      (Near.Middle.debit j (Exterior.abc O)) (u v)) ≤ 0 := by
  have hr := PolygonAssembly.recipe_safe R.raw O hd src (fun v => (lay v).raw) u
    (fun v => (lay v).rawLayout) hs hu hl hx hqq hpp
  have hh (i : Fin R.n) := dense_safe (R.dense i) hj hd O src
    (fun v => (lay v).terms i) u (fun v => (lay v).fits i) hs hu hl hx
  have he (v : V) := eval_split (lay v) O.X O.sheets.z (Near.Middle.debit j (Exterior.abc O)) (u v)
  simp_rw [he]
  rw [avg_add,avg_sum]
  simp_rw [avg_mul]
  have ht : (∑ i,((R.dense i).weight:ℝ)*avg (fun v =>
      termCost ((lay v).terms i) (src v) O.X O.sheets.z (u v)+
      ((R.dense i).factor:ℝ)*((R.dense i).packet.fee:ℝ)*Near.Middle.debit j (Exterior.abc O))) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast (R.dense i).weight_nonneg) (hh i)
  linarith only [hr,ht]
end
end Kuramoto.Middle.PaidLayout
