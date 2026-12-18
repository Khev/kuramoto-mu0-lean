import Kuramoto.Middle.LowScalar
import Kuramoto.Middle.PrismAssembly
import Kuramoto.Near.Polar
/-! Seven-moment normalization and actual polyhedral finite-law assembly. -/
namespace Kuramoto.Middle.LowAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
noncomputable section
set_option maxHeartbeats 200000

def extra (c : Fin 7 → ℤ) (X : Fin 4 → ℝ) (z F : ℝ) :=
  (∑ d : Fin 4,(c ⟨d.val,by omega⟩:ℝ)*X d)+(c 4:ℝ)*z+(c 5:ℝ)+(c 6:ℝ)*F

def eval (r : LowScalar.Row) (s : Source) (X : Fin 4 → ℝ) (z F u : ℝ) :=
  PrismAssembly.eval r.affine s X z u+extra r.plain X z F+s.qq u*extra r.qcoeff X z F

def fee (r : LowScalar.Row) (s : Source) (u : ℝ) := (r.plain 6:ℝ)+s.qq u*(r.qcoeff 6:ℝ)

lemma dot_match (c : Fin 7 → ℤ) (a : LowScalar.Moment) (X : Fin 4 → ℝ) (z F : ℝ)
    (h : LowScalar.Matches a X z F) :
    (LowScalar.dot c a:ℝ)=(a.affine.one:ℝ)*extra c X z F := by
  norm_num [LowScalar.dot,LowScalar.moment,extra,Fin.sum_univ_succ]
  rw [h.2.1 0,h.2.1 1,h.2.1 2,h.2.1 3,h.2.2.1,h.2.2.2]
  ring

lemma moment_eval (r : LowScalar.Row) (s : Source) (a : LowScalar.Moment)
    (X : Fin 4 → ℝ) (z F u : ℝ) (h : LowScalar.Matches a X z F) :
    r.value s a u=(a.affine.one:ℝ)*eval r s X z F u := by
  have hn : a.affine.one≠0 := ne_of_gt h.1
  have hnR : (a.affine.one:ℝ)≠0 := by exact_mod_cast hn
  have hx : (fun j => (a.affine.x j:ℝ)/a.affine.one)=X := by
    funext j; rw [h.2.1 j,mul_div_cancel_left₀ _ hnR]
  have hz : (a.affine.z:ℝ)/a.affine.one=z := by
    rw [h.2.2.1,mul_div_cancel_left₀ _ hnR]
  unfold LowScalar.Row.value eval
  rw [PrismAssembly.moment_eval _ _ _ _ hn,hx,hz,dot_match _ _ _ _ _ h,dot_match _ _ _ _ _ h]
  ring

lemma endpoint_pair (r t : LowScalar.Row) (s : Source) (a b : LowScalar.Moment)
    (X Y : Fin 4 → ℝ) (z F G u : ℝ)
    (ha : LowScalar.Matches a X z F) (hb : LowScalar.Matches b Y z G)
    (hone : a.affine.one=b.affine.one)
    (hp : 0<r.value s b u+t.value s a u) :
    0<eval r s Y z G u+eval t s X z F u := by
  rw [moment_eval r s b Y z G u hb,moment_eval t s a X z F u ha,hone,← mul_add] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast hb.1.le)

lemma eval_combo (r : SignedScalar.Row) (s : Source) (w : Fin 4 → ℝ)
    (hw : ∑ i,w i=1) (X : Fin 4 → Fin 4 → ℝ) (z u : ℝ) :
    PrismAssembly.eval r s (fun j => ∑ i,w i*X i j) z u =
      ∑ i,w i*PrismAssembly.eval r s (X i) z u := by
  have ht : (r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j,(t.at s u).r.a (t.perm j)*(∑ i,w i*X i j))-(t.at s u).r.d*z))).sum =
      ∑ i,w i*(r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*X i j)-(t.at s u).r.d*z))).sum := by
    simp only [Fin.sum_univ_four] at hw ⊢
    induction r.terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons] at *
      rw [ih]
      linear_combination (t.weight:ℝ)*(t.at s u).r.d*z*hw
  unfold PrismAssembly.eval
  rw [ht]
  simp only [Fin.sum_univ_four] at hw ⊢
  linear_combination -
    ((if s.label=0 then 0 else (r.ids ⟨s.label.val-1,by omega⟩:ℝ))-
      (r.ids 3:ℝ)*z+(r.ids 3:ℝ)*s.qq u+(r.ids 4:ℝ)*(s.sg:ℝ)*s.p u)*hw

def unitMass (i j : Fin 4) : ℝ := if j=i then 1 else 0

def masses (x : Poly.Vec) : Fin 4 → ℝ :=
  ![1-x.1-x.2.1-x.2.2,x.1,x.2.1,x.2.2]

lemma masses_one (x : Poly.Vec) : ∑ i,masses x i=1 := by
  simp [masses,Fin.sum_univ_four]; ring

lemma mass_actual {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} (O : OrderedSheets s.θ) :
    masses (Exterior.abc O)=O.X := by
  have he := O.mass_one
  rw [Fin.sum_univ_four] at he
  funext j; fin_cases j <;> simp [masses,Exterior.abc]
  linarith only [he]

def surface (r : LowScalar.Row) (s : Source) (z u : ℝ) : Near.Middle.Surface :=
  let f := fun i => eval r s (unitMass i) z 0 u
  ⟨⟨f 0,f 1-f 0,f 2-f 0,f 3-f 0⟩,fee r s u⟩

lemma surface_eval (r : LowScalar.Row) (s : Source) (z u : ℝ)
    (j : Fin 4) (x : Poly.Vec) :
    (surface r s z u).val j x=eval r s (masses x) z (Near.Middle.debit j x) u := by
  have he := eval_combo r.affine s (masses x) (masses_one x) unitMass z u
  have hm : (fun k => ∑ i,masses x i*unitMass i k)=masses x := by
    funext k; simp [unitMass]
  rw [hm] at he
  unfold surface Near.Middle.Surface.val Central.Bill.eval eval fee extra
  rw [he,Fin.sum_univ_four]
  simp [masses,unitMass,Fin.sum_univ_four]
  ring

lemma eval_mix (r : LowScalar.Row) (s : Source) (X : Fin 4 → ℝ) (l h F a u : ℝ) :
    eval r s X ((1-a)*l+a*h) F u=
      (1-a)*eval r s X l F u+a*eval r s X h F u := by
  have hh := PrismAssembly.eval_mix r.affine s X X l h a u
  have hm : (fun k => (1-a)*X k+a*X k)=X := by funext k; ring
  rw [hm] at hh
  unfold eval extra
  rw [hh]
  ring

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

/-- Generic finite-law closure, with actual nonpositive source means and exact
seven-moment endpoint matches. Concrete zone roots must instantiate every input. -/
theorem exclude (O : OrderedSheets s.θ) (hp : 0<O.sheets.width)
    (j : Fin 4) (b : Poly.Box) (hb : b.Contains (Exterior.abc O) O.sheets.width)
    (src : V → Source) (rs : V → Fin b.vs.length → LowScalar.Row) (u : V → ℝ)
    (ms : Bool → Fin b.vs.length → LowScalar.Moment)
    (hfee : ∀ v i,0≤fee (rs v i) (src v) (u v))
    (hsafe : ∀ i,avg (fun v => eval (rs v i) (src v) O.X O.sheets.z
      (Near.Middle.debit j (Exterior.abc O)) (u v))≤0)
    (hmatch : ∀ e i,LowScalar.Matches (ms e i) (masses (Near.Middle.vertex b i))
      (if e then Near.Middle.hi b else Near.Middle.lo b) (Near.Middle.debit j (Near.Middle.vertex b i)))
    (hone : ∀ e i k,(ms e i).affine.one=(ms e k).affine.one)
    (hpair : ∀ v i k e,0<(rs v i).value (src v) (ms e k) (u v)+
      (rs v k).value (src v) (ms e i) (u v)) : False := by
  obtain ⟨t,ht0,ht1,hez⟩ := Near.Middle.interpolate hb
  rw [O.sheets.width_sq] at hez
  let f := fun (i : Fin b.vs.length) (e : Bool) (v : V) => surface (rs v i) (src v)
    (if e then Near.Middle.hi b else Near.Middle.lo b) (u v)
  have hf : Near.Middle.Valid O j b t f := by
    constructor
    · intro i e v
      exact hfee v i
    · intro i
      have he (v : V) : Near.Middle.value (f i) t j (Exterior.abc O) v=
          eval (rs v i) (src v) O.X O.sheets.z (Near.Middle.debit j (Exterior.abc O)) (u v) := by
        change Near.Middle.mix t
          ((surface (rs v i) (src v) (Near.Middle.lo b) (u v)).val j (Exterior.abc O))
          ((surface (rs v i) (src v) (Near.Middle.hi b) (u v)).val j (Exterior.abc O))=_
        rw [surface_eval,surface_eval,mass_actual]
        unfold Near.Middle.mix
        have hz := eval_mix (rs v i) (src v) O.X (Near.Middle.lo b) (Near.Middle.hi b)
          (Near.Middle.debit j (Exterior.abc O)) t (u v)
        rw [← hez] at hz
        exact hz.symm
      change avg (fun v => Near.Middle.value (f i) t j (Exterior.abc O) v)≤0
      simp_rw [he]
      exact hsafe i
    · intro i k e v
      unfold Near.Middle.polar
      change 0≤(surface _ _ _ _).val _ _+(surface _ _ _ _).val _ _
      rw [surface_eval,surface_eval]
      exact (endpoint_pair (rs v i) (rs v k) (src v) (ms e i) (ms e k) _ _ _ _ _ _
        (hmatch e i) (hmatch e k) (hone e i k) (hpair v i k e)).le
    · intro i k e v _
      unfold Near.Middle.polar
      change 0<(surface _ _ _ _).val _ _+(surface _ _ _ _).val _ _
      rw [surface_eval,surface_eval]
      exact endpoint_pair (rs v i) (rs v k) (src v) (ms e i) (ms e k) _ _ _ _ _ _
        (hmatch e i) (hmatch e k) (hone e i k) (hpair v i k e)
  have he : Poly.Point.atVec '' {v | v ∈ b.vs}=Set.range (Near.Middle.vertex b) := by
    ext x; simp only [Set.mem_image,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨_,List.get_mem _ i,rfl⟩
  have hh := hb.2.2
  unfold Poly.hull at hh
  rw [he] at hh
  obtain ⟨w,h0,h1,hw⟩ := Exterior.coordinates (Near.Middle.vertex b) hh
  apply Exterior.no_mixture w (fun i k => avg (Near.Middle.value (f i) t j (Near.Middle.vertex b k))) h0 h1
    (Near.Middle.positive_pair O hp ht0 ht1 hf)
  intro i
  apply (Near.Middle.Jensen (f i) j t ht0 ht1 (hf.fee i) w (Near.Middle.vertex b) h0 h1).trans
  rw [← hw]
  exact hf.safe i
end
end Kuramoto.Middle.LowAssembly
