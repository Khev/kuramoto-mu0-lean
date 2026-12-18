import Kuramoto.Middle.PriceLayout
import Kuramoto.Middle.PrismPacket
import Kuramoto.Middle.H25Semantic
namespace Kuramoto.Middle.PolygonAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
open PrismAssembly

def checkRows {n} (w : ℕ) (s : Source) (rs : Bool → Fin n → SignedScalar.Row)
    (ms : Bool → Fin n → Moment) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if i≤j then [false,true].all fun e =>
      test (fun a _ => SignedScalar.check w a s (rs e i) (rs e j) (ms e i) (ms e j)) Tree.tip
    else true

def massQ (b : Poly.Box) (i : Fin b.vs.length) (j : Fin 4) : ℚ :=
  H25Semantic.massQ (b.vs.get i) j.val
noncomputable def massR (b : Poly.Box) (i : Fin b.vs.length) (j : Fin 4) : ℝ :=
  let x := Middle.vertex b i
  if j=0 then 1-x.1-x.2.1-x.2.2 else
  if j=1 then x.1 else if j=2 then x.2.1 else x.2.2

def checkMoments (b : Poly.Box) (ms : Bool → Fin b.vs.length → Moment) : Bool :=
  [false,true].all fun e => (List.finRange b.vs.length).all fun i =>
    decide (0 < (ms e i).one ∧ (∀ j : Fin 4, ((ms e i).x j:ℚ)/(ms e i).one=massQ b i j) ∧
      ((ms e i).z:ℚ)/(ms e i).one=((if e then b.hi else b.lo:ℚ)/10000)^2)

noncomputable section
lemma checkRows_sound {n} (s : Source) (rs : Bool → Fin n → SignedScalar.Row)
    (ms : Bool → Fin n → Moment) (hs : 0<s.den) (hz : 0<s.zden)
    {w} (h : checkRows w s rs ms = true) :
    ∀ i j e, ∀ u ∈ UnitI, 0<(rs e i).value s (ms e j) u+(rs e j).value s (ms e i) u := by
  have go (i j : Fin n) (hij : i≤j) (e : Bool) :
      ∀ u ∈ UnitI, 0<(rs e i).value s (ms e j) u+(rs e j).value s (ms e i) u := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp)
    simp only [if_pos hij] at h1
    have h2 := List.all_eq_true.mp h1 e (by cases e <;> simp)
    exact SignedScalar.check_sound s (rs e i) (rs e j) (ms e i) (ms e j) hs hz h2
  intro i j e u hu
  rcases le_total i j with hij|hji
  · exact go i j hij e u hu
  · simpa only [add_comm] using go j i hji e u hu

lemma mass_cast (b : Poly.Box) (i : Fin b.vs.length) (j : Fin 4) :
    (massQ b i j:ℝ)=massR b i j := by
  fin_cases j <;> norm_num [massQ,H25Semantic.massQ,massR,Middle.vertex,Poly.Point.atVec]

lemma moments_sound {b : Poly.Box} {ms : Bool → Fin b.vs.length → Moment}
    (h : checkMoments b ms=true) (e : Bool) (i : Fin b.vs.length) :
    0<(ms e i).one ∧
    (∀ j, ((ms e i).x j:ℝ)/(ms e i).one=massR b i j) ∧
    ((ms e i).z:ℝ)/(ms e i).one=(if e then Middle.hi b else Middle.lo b) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h e (by cases e <;> simp)) i (by simp))
  refine ⟨hh.1,?_,?_⟩
  · intro j
    have hc := congrArg (fun q : ℚ => (q:ℝ)) (hh.2.1 j)
    simpa only [Rat.cast_div,Rat.cast_intCast,mass_cast] using hc
  · have hc := congrArg (fun q : ℚ => (q:ℝ)) hh.2.2
    cases e <;> norm_num [Middle.hi,Middle.lo] at hc ⊢ <;> exact hc

lemma endpoint_pair {b : Poly.Box} (ms : Bool → Fin b.vs.length → Moment)
    (matched : checkMoments b ms=true)
    (common : ∀ e i j, (ms e i).one=(ms e j).one)
    (s : Source) (rs : Bool → Fin b.vs.length → SignedScalar.Row)
    (positive : ∀ i j e, ∀ u ∈ UnitI,
      0<(rs e i).value s (ms e j) u+(rs e j).value s (ms e i) u)
    (i j : Fin b.vs.length) (e : Bool) (u : ℝ) (hu : u ∈ UnitI) :
    0<eval (rs e i) s (massR b j) (if e then Middle.hi b else Middle.lo b) u+
      eval (rs e j) s (massR b i) (if e then Middle.hi b else Middle.lo b) u := by
  obtain ⟨hi,hxi,hzi⟩ := moments_sound matched e i
  obtain ⟨hj,hxj,hzj⟩ := moments_sound matched e j
  have hp := positive i j e u hu
  rw [moment_eval _ _ _ _ (ne_of_gt hj),moment_eval _ _ _ _ (ne_of_gt hi)] at hp
  simp_rw [hxi,hxj] at hp
  rw [hzi,hzj,common e j i,← mul_add] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast hi.le)

lemma eval_endpoints (r0 r1 : SignedScalar.Row) (s : Source) (X : Fin 4 → ℝ)
    (terms : r0.terms=r1.terms) (ids3 : r0.ids 3=r1.ids 3)
    (zl zh z a u : ℝ) (hz : z=(1-a)*zl+a*zh) :
    (1-a)*eval r0 s X zl u+a*eval r1 s X zh u=
      (1-a)*eval r0 s X z u+a*eval r1 s X z u := by
  have step (r : SignedScalar.Row) (v : ℝ) :
      eval r s X v u=eval r s X z u+(z-v)*
        ((r.terms.map (fun t => (t.weight:ℝ)*(t.at s u).r.d)).sum+(r.ids 3:ℝ)) := by
    have hterm : (r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*X j)-(t.at s u).r.d*v))).sum =
      (r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*X j)-(t.at s u).r.d*z))).sum+
      (z-v)*(r.terms.map (fun t => (t.weight:ℝ)*(t.at s u).r.d)).sum := by
      induction r.terms with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; ring
    unfold eval
    rw [hterm]
    ring
  rw [step r0 zl,step r1 zh]
  rw [terms,ids3]
  rw [hz]
  ring

lemma eval_combo {I : Type} [Fintype I] (r : SignedScalar.Row) (s : Source)
    (w : I → ℝ) (hw : ∑ i,w i=1) (X : I → Fin 4 → ℝ) (z u : ℝ) :
    eval r s (fun j => ∑ i,w i*X i j) z u=∑ i,w i*eval r s (X i) z u := by
  have hterm (t : Term) :
      (∑ j,(t.at s u).r.a (t.perm j)*(∑ i,w i*X i j))-(t.at s u).r.d*z =
      ∑ i,w i*((∑ j,(t.at s u).r.a (t.perm j)*X i j)-(t.at s u).r.d*z) := by
    simp_rw [mul_sum,mul_sub,sum_sub_distrib]
    rw [sum_comm]
    have he : (∑ i,w i*((t.at s u).r.d*z))=(t.at s u).r.d*z := by rw [← sum_mul,hw,one_mul]
    rw [he]
    congr 1
    apply sum_congr rfl; intro i _
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    ring
  have ht : (r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*(∑ i,w i*X i j))-(t.at s u).r.d*z))).sum =
      ∑ i,w i*(r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*X i j)-(t.at s u).r.d*z))).sum := by
    induction r.terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
      rw [ih,hterm,mul_sum]
      congr 1
      apply sum_congr rfl; intro i _; ring
  unfold eval
  rw [ht]
  have hc (c : ℝ) : (∑ i,w i*c)=c := by rw [← sum_mul,hw,one_mul]
  have hx (k : Fin 4) (c : ℝ) : (∑ i,w i*(c*X i k))=c*(∑ i,w i*X i k) := by
    rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hc,hx]

end
end Kuramoto.Middle.PolygonAssembly
