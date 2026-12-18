import Kuramoto.Middle.Base
import Kuramoto.Middle.SignedTransport
import Kuramoto.Envelope
/-! Product-coordinate extension of the existing raw API.
Atom, Patch, phase realization, 23-coordinate Hessian and all original modules
are retained. Only the number of product coordinates is an explicit parameter. -/
namespace Kuramoto.Middle.ProductRows
open Kuramoto.Near Mu0 Finset

def major (n : ℕ) (l r : Lift) : Pack :=
  side l r+side r l-dot n l.r.u r.r.u*l.a*r.a*fourth l.h*fourth r.h*K den

def pairCheck (n w : ℕ) (x y : Sub) (p q : Patch) : Bool :=
  let l := lift w 1 x p
  let r := lift w 17 y q
  let a := major n l r
  Hom.accept w 289 a && Hom.accept w 289 (a-Middle.cost l r)

noncomputable section
def remainder (n : ℕ) (l r : Atom) : ℝ :=
  part l r+part r l-∑ i ∈ range n, l.r.u i*r.r.u i

def Pair (n : ℕ) (l r : Atom) : Prop :=
  0≤remainder n l r ∧ Middle.kern l r≤remainder n l r

lemma Pair.swap {n : ℕ} {l r : Atom} (h : Pair n l r) : Pair n r l := by
  have he : remainder n r l=remainder n l r := by
    unfold remainder; rw [add_comm]; congr 1
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hk : Middle.kern r l=Middle.kern l r := by
    unfold Middle.kern; simp_rw [sub_sq_comm (r.r.v _) (l.r.v _)]; ring
  simpa only [Pair,he,hk] using h

lemma Pair.mirror {n : ℕ} {l r : Atom} (h : Pair n l r) :
    Pair n (Cone.mirror l) (Cone.mirror r) := by
  have he : remainder n (Cone.mirror l) (Cone.mirror r)=remainder n l r := by
    unfold remainder
    rw [Cone.part_mirror,Cone.part_mirror]
    rfl
  have hk : Middle.kern (Cone.mirror l) (Cone.mirror r)=Middle.kern l r := by
    unfold Middle.kern
    rw [(Cone.mirrored l).1,(Cone.mirrored r).1,(Cone.mirrored l).2.1,(Cone.mirrored r).2.1]
    simp only [Cone.mirror]; ring
  simpa only [Pair,he,hk] using h

lemma majorRep {w : ℕ} {x y A B H G : ℝ} {f g : Lift} {l r : Atom}
    (hl : LiftRep w x y 1 0 f l A H) (hr : LiftRep w x y 0 1 g r B G) (n : ℕ) :
    Hom w x y 16 16 (major n f g) (scl A B H G*remainder n l r) := by
  have h1 := sideRep hl hr rfl
  have h2 := sideRep hr hl rfl
  have h3 := (((((Hom.dotProd hl.r.u hr.r.u n).mul hl.a).mul hr.a).mul
    hl.h.pow4).mul hr.h.pow4).scale den
  apply ((h1.add h2).sub h3).changeVal
  unfold remainder scl; ring

theorem pair_sound {n w : ℕ} {p q : Patch} {t : Tree}
    (h : test (fun a b => pairCheck n w a b p q) t = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, Pair n (p.pt x) (q.pt y) := by
  apply test_sound (P:=fun x y => Pair n (p.pt x) (q.pt y)) h
  intro a b ha hb he x hx y hy
  simp only [pairCheck,Bool.and_eq_true] at he
  have hf := (xAxis w x y ha).realize p
  have hg := (yAxis w x y hb).realize q
  have hm := majorRep hf hg n
  have hc := Middle.costRep hf hg
  have h1 := hm.sound (by decide) (by decide : slot 16 16<289) hx hy he.1
  have h2 := (hm.sub hc).sound (by decide) (by decide : slot 16 16<289) hx hy he.2
  have hs := scl_pos (Sub.Apos ha) (Sub.Apos hb)
    (Sub.Hpos ha (p.pt (a.atPt x))) (Sub.Hpos hb (q.pt (b.atPt y)))
  refine ⟨Kuramoto.Envelope.free hs rfl h1,?_⟩
  have hh := Kuramoto.Envelope.linked (J:=0) hs
    (show scl a.A b.A (a.H (p.pt (a.atPt x))) (b.H (q.pt (b.atPt y)))*
      remainder n (p.pt (a.atPt x)) (q.pt (b.atPt y))-
      scl a.A b.A (a.H (p.pt (a.atPt x))) (b.H (q.pt (b.atPt y)))*
      Middle.kern (p.pt (a.atPt x)) (q.pt (b.atPt y)) =
      scl a.A b.A (a.H (p.pt (a.atPt x))) (b.H (q.pt (b.atPt y)))*
      (remainder n (p.pt (a.atPt x)) (q.pt (b.atPt y))-
        Middle.kern (p.pt (a.atPt x)) (q.pt (b.atPt y))-0) by ring) h2
  simpa only [add_zero] using hh

variable {V : Type} [Fintype V] [Nonempty V]
lemma product_nonneg (f : V → Atom) (n : ℕ) :
    0≤pairAvg (fun a b => ∑ i ∈ range n, (f a).r.u i*(f b).r.u i) := by
  rw [pair_eq]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Kernel.pair_gram _ (fun (i : Fin n) v => (f v).r.u i)]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem row_bound {s : Far.St V} {Q : FullSheets s.θ} {i : Fin 4} {f : V → Atom}
    (n : ℕ) (hd : DegreeGE s m) (h : Represents Q i f) (hb : ∀ v,0≤(f v).r.b)
    (he : ∀ v u, Pair n (f v) (f u)) : avg (fun v => price Q i (f v))≤0 := by
  let B := fun v => (f v).r.b
  let T := fun v => (f v).r.t
  let U := fun v (b : Fin 23) => (f v).r.v b
  let R := fun v u => remainder n (f v) (f u)
  have hlo := kernel_lower s hd B T U hb
  have hup : pairAvg (fun v u => s.A v u*kernel s B T U v u)≤pairAvg R := by
    apply pairAvg_mono; intro v u
    exact link_majorant (s.nonneg v u) (s.le_one v u) (he v u).1
      ((Middle.kernel_eq h v u).le.trans (he v u).2)
  have er : pairAvg R = 2*(m*avg B-avg (fun v => price Q i (f v)))-
      pairAvg (fun a b => ∑ k ∈ range n,(f a).r.u k*(f b).r.u k) := by
    unfold R remainder
    rw [pair_sub,pairAvg_add,pairAvg_swap (fun v u => part (f v) (f u)),← two_mul]
    congr 2
    unfold pairAvg
    simp_rw [h.part_mean]
    rw [avg_sub,avg_mul]
  rw [er] at hup
  linarith only [hlo,hup,product_nonneg f n]

theorem sampled_safe {s : Far.St V} (n : ℕ) (O : OrderedSheets s.θ)
    (t : Fin 4) (r : Bool) (f : V → Atom)
    (hj : ∀ u,(f u).j=axes t r (O.label u))
    (hx : ∀ u,(f u).x=Cone.sign r*chart (O.offset u))
    (hb : ∀ u,0≤(f u).r.b) (he : ∀ u v,Pair n (f u) (f v)) (hd : DegreeGE s m) :
    avg (fun u => (∑ j,(f u).r.a (axes t r j)*O.X j)-(f u).r.d*O.sheets.z)≤0 := by
  let g := fun u => Cone.flip (O.reflect ^^ r) (f u)
  have rep : Represents O.sheets (Cone.about O.base t (O.reflect ^^ r)) g := by
    constructor
    · intro u
      rw [← O.label_transport u,← Cone.reindex,← hj u]
      dsimp [g,Cone.flip]; split <;> rfl
    · intro u
      cases ho : O.reflect <;> cases r <;>
        simp [g,Cone.flip,ho,Cone.mirror,hx,Cone.sign,OrderedSheets.offset,chart,neg_div]
  have bg (u : V) : 0≤(g u).r.b := by dsimp [g,Cone.flip]; split <;> exact hb u
  have eg (u v : V) : Pair n (g u) (g v) := by
    dsimp [g,Cone.flip]; split
    · exact (he u v).mirror
    · exact he u v
  have price_eq (u : V) : price O.sheets (Cone.about O.base t (O.reflect ^^ r)) (g u)=
      (∑ j,(f u).r.a (axes t r j)*O.X j)-(f u).r.d*O.sheets.z := by
    unfold price
    rw [← Equiv.sum_comp (axes O.base O.reflect)]
    dsimp [g]; simp_rw [Cone.axes_price]
    cases O.reflect ^^ r <;> rfl
  simpa only [price_eq] using row_bound n hd rep bg eg
end

/-- The same recursive certificate, now with explicit product count. -/
def sweep (n : ℕ) (p : Patch) : List Patch → List Tree → Bool
  | [],[] => true
  | q::qs,t::ts => test (fun x y => pairCheck n 960 x y p q) t && sweep n p qs ts
  | _,_ => false

def Verified (n : ℕ) : List Patch → Prop
  | [] => True
  | p::ps => (∃ t ts, test (fun x _ => bCheck 300 x p) t=true ∧ sweep n p (p::ps) ts=true) ∧ Verified n ps

lemma sweep_sound {n : ℕ} {p : Patch} {ps : List Patch} {ts : List Tree}
    (h : sweep n p ps ts=true) :
    ∀ q ∈ ps, ∀ x ∈ UnitI, ∀ y ∈ UnitI, Pair n (p.pt x) (q.pt y) := by
  induction ps generalizing ts with
  | nil => simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [sweep] at h
    | cons t ts =>
      simp only [sweep,Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact pair_sound h.1
      · exact ih h.2 r hr

theorem Verified.sound {n : ℕ} {ps : List Patch} (h : Verified n ps) :
    (∀ p ∈ ps, ∀ x ∈ UnitI,0≤(p.pt x).r.b) ∧
    (∀ p ∈ ps,∀ q ∈ ps,∀ x ∈ UnitI,∀ y ∈ UnitI, Pair n (p.pt x) (q.pt y)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨⟨t,ts,hb,hp⟩,hs⟩ := h
    obtain ⟨h1,h2⟩ := ih hs
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact b_sound hb
      · exact h1 q hq
    · intro q hq r hr x hx y hy
      rcases List.mem_cons.mp hq with rfl|hq2
      · exact sweep_sound hp r hr x hx y hy
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (sweep_sound hp q (List.mem_cons_of_mem _ hq2) y hy x hx).swap
      · exact h2 q hq2 r hr x hx y hy
theorem Verified.row {n : ℕ} {ps : List Patch} {xs : List ℤ}
    (h : Verified n ps) (hp : spans ps 1 0 xs = true) (hn : spans ps (-1) 0 xs = true)
    {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} (hd : DegreeGE s m)
    (P : FullSheets s.θ) (i : Fin 4) :
    ∃ f : V → Atom, Represents P i f ∧
      (∀ v, ∃ p ∈ ps, ∃ x ∈ UnitI, f v = p.pt x) ∧
      avg (fun v => price P i (f v)) ≤ 0 := by
  have hits (v : V) := chart_hits hp hn (chart_bound (P.abs_u v))
  unfold Hits at hits
  choose u f hu hf hg using hits
  let p (v : V) := f v (P.corner v-i)
  have hm (v : V) : p v ∈ ps := (hf v _).1
  obtain ⟨hb,hr⟩ := h.sound
  have rep : Represents P i (fun v => (p v).pt (u v)) :=
    ⟨fun v => (hf v _).2.1,fun v => (hf v _).2.2⟩
  refine ⟨fun v => (p v).pt (u v),rep,?_,?_⟩
  · intro v; exact ⟨p v,hm v,u v,hu v,rfl⟩
  · exact row_bound n hd rep (fun v => hb _ (hm v) _ (hu v))
      (fun v w => hr _ (hm v) _ (hm w) _ (hu v) _ (hu w))
end Kuramoto.Middle.ProductRows
