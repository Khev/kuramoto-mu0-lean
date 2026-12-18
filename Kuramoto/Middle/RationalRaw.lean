import Kuramoto.Middle.ProductRows
import Kuramoto.Middle.PriceLayout
/-! Exact rational endpoints and arbitrary product count over the unchanged raw
row/Atom API. The chart denominator is a positive packet parameter. -/
namespace Kuramoto.Middle.RationalRaw
open Kuramoto.Near Mu0 Finset
open PolygonAssembly (point PriceVerified)

def lift (N w stride : ℕ) (box : Sub) (d : Patch) : Lift :=
  let u := coord w stride box
  let a := common w stride box
  let z := a*K d.lo+u*K (d.hi-d.lo)
  let h := sq a*K (4*(N:ℤ)^2)+sq z
  let c := sq a*K (4*(N:ℤ)^2)-sq z
  let s := a*z*K (4*(N:ℤ))
  let t := turn d.j c s
  ⟨d.j,cutrow w stride box d,fourth a*K D,h,t.1,t.2,c*s*(sq c-sq s),sq c*sq s⟩

def pairCheck (n N w : ℕ) (x y : Sub) (p q : Patch) : Bool :=
  let l := lift N w 1 x p
  let r := lift N w 17 y q
  let a := ProductRows.major n l r
  Hom.accept w 289 a && Hom.accept w 289 (a-Middle.cost l r)

noncomputable section
def H (q : Sub) (N : ℕ) (l : Atom) := (q.d:ℝ)^2*4*(N:ℝ)^2*chartD l.x
lemma Hpos {q : Sub} {N : ℕ} (hq : 0<q.d) (hN : 0<N) (l : Atom) : 0<H q N l := by
  unfold H
  exact mul_pos (by positivity) (chartD_pos _)

lemma realize {w n e stride : ℕ} {x y t : ℝ} {q : Sub}
    (h : Axis w x y n e stride q t) (N : ℕ) (hN : 0<N) (d : Patch) :
    LiftRep w x y n e (lift N w stride q d) (point N d t) q.A (H q N (point N d t)) := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  let L := point N d t
  have hz := ((h.a.scale d.lo).add (h.u.scale (d.hi-d.lo))).changeVal
    (b:=(q.d:ℝ)*(N:ℝ)*L.x) (by simp only [L,point,Int.cast_sub]; field_simp <;> ring)
  have hh := ((h.a.squared.scale (4*(N:ℤ)^2)).add hz.squared).changeVal
    (b:=H q N L) (by unfold H chartD; push_cast; ring)
  have hc := ((h.a.squared.scale (4*(N:ℤ)^2)).sub hz.squared).changeVal
    (b:=H q N L*L.co) (by
      unfold H Atom.co
      have := (chartD_pos L.x).ne'
      push_cast; field_simp; unfold chartC; ring)
  have hs := ((h.a.mul hz).scale (4*(N:ℤ))).changeVal
    (b:=H q N L*L.si) (by
      unfold H Atom.si
      have := (chartD_pos L.x).ne'
      push_cast; field_simp <;> ring)
  have ht := turns hc hs L.j
  refine ⟨rfl,h.row d,h.a.pow4.scale D,hh,ht.1,ht.2,?_,?_⟩
  · apply ((hc.mul hs).mul (hc.squared.sub hs.squared)).changeVal
    change _ = H q N L ^ 4*L.p
    unfold Atom.p; ring
  · apply (hc.squared.mul hs.squared).changeVal
    change _ = H q N L ^ 4*L.q
    unfold Atom.q; ring

theorem pair_sound {n N w : ℕ} {p q : Patch} {t : Tree} (hN : 0<N)
    (h : test (fun a b => pairCheck n N w a b p q) t=true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, ProductRows.Pair n (point N p x) (point N q y) := by
  apply test_sound (P:=fun x y => ProductRows.Pair n (point N p x) (point N q y)) h
  intro a b ha hb he x hx y hy
  simp only [pairCheck,Bool.and_eq_true] at he
  have hf := realize (xAxis w x y ha) N hN p
  have hg := realize (yAxis w x y hb) N hN q
  have hm := ProductRows.majorRep hf hg n
  have hc := Middle.costRep hf hg
  have h1 := hm.sound (by decide) (by decide : slot 16 16<289) hx hy he.1
  have h2 := (hm.sub hc).sound (by decide) (by decide : slot 16 16<289) hx hy he.2
  have hs := scl_pos (Sub.Apos ha) (Sub.Apos hb)
    (Hpos ha hN (point N p (a.atPt x))) (Hpos hb hN (point N q (b.atPt y)))
  constructor
  · exact Kuramoto.Envelope.free hs rfl h1
  · have hh := Kuramoto.Envelope.linked (J:=0) hs
      (show scl a.A b.A (H a N (point N p (a.atPt x))) (H b N (point N q (b.atPt y)))*
        ProductRows.remainder n (point N p (a.atPt x)) (point N q (b.atPt y))-
        scl a.A b.A (H a N (point N p (a.atPt x))) (H b N (point N q (b.atPt y)))*
        Middle.kern (point N p (a.atPt x)) (point N q (b.atPt y)) =
        scl a.A b.A (H a N (point N p (a.atPt x))) (H b N (point N q (b.atPt y)))*
        (ProductRows.remainder n (point N p (a.atPt x)) (point N q (b.atPt y))-
          Middle.kern (point N p (a.atPt x)) (point N q (b.atPt y))-0) by ring) h2
    simpa only [add_zero] using hh
end

def sweep (n N : ℕ) (p : Patch) : List Patch → List Tree → Bool
  | [],[] => true
  | q::qs,t::ts => test (fun x y => pairCheck n N 1280 x y p q) t && sweep n N p qs ts
  | _,_ => false

def Verified (n N : ℕ) : List Patch → Prop
  | [] => True
  | p::ps => (∃ t ts, test (fun x _ => bCheck 300 x p) t=true ∧ sweep n N p (p::ps) ts=true) ∧ Verified n N ps

noncomputable section
lemma sweep_sound {n N : ℕ} {p : Patch} {ps : List Patch} {ts : List Tree} (hN : 0<N)
    (h : sweep n N p ps ts=true) :
    ∀ q ∈ ps, ∀ x ∈ UnitI, ∀ y ∈ UnitI, ProductRows.Pair n (point N p x) (point N q y) := by
  induction ps generalizing ts with
  | nil => simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [sweep] at h
    | cons t ts =>
      simp only [sweep,Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact pair_sound hN h.1
      · exact ih h.2 r hr

theorem Verified.sound {n N : ℕ} {ps : List Patch} (hN : 0<N) (h : Verified n N ps) :
    (∀ p ∈ ps, ∀ x ∈ UnitI,0≤(point N p x).r.b) ∧
    (∀ p ∈ ps,∀ q ∈ ps,∀ x ∈ UnitI,∀ y ∈ UnitI,ProductRows.Pair n (point N p x) (point N q y)) := by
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
      · exact sweep_sound hN hp r hr x hx y hy
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (sweep_sound hN hp q (List.mem_cons_of_mem _ hq2) y hy x hx).swap
      · exact h2 q hq2 r hr x hx y hy

theorem Verified.priceVerified {n N : ℕ} {ps : List Patch} (hN : 0<N) (h : Verified n N ps) :
    PriceVerified ps N := by
  intro V _ _ s hd O t b f hf hj hx
  have hh := h.sound hN
  apply ProductRows.sampled_safe n O t b f hj hx _ _ hd
  · intro v
    obtain ⟨p,hp,u,hu,he⟩ := hf v
    rw [he]; exact hh.1 p hp u hu
  · intro v w
    obtain ⟨p,hp,u,hu,he⟩ := hf v
    obtain ⟨q,hq,y,hy,hf⟩ := hf w
    rw [he,hf]; exact hh.2 p hp q hq u hu y hy
end
end Kuramoto.Middle.RationalRaw
