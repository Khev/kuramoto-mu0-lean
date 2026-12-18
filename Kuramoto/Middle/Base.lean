import Kuramoto.Middle.Integration
/-! PROVED. Pure signed base checks, without imposing a mass rectangle.
All rows are extracted from the same patches used for pair comparison. -/
namespace Kuramoto.Middle
open Kuramoto.Near Mu0

def pairSweep (p : Patch) : List Patch → List Tree → Bool
  | [], [] => true
  | q::qs,t::ts => test (fun x y => pairCheck 960 x y p q) t && pairSweep p qs ts
  | _, _ => false

def BaseVerified : List Patch → Prop
  | [] => True
  | p::ps => (∃ t ts, test (fun x _ => bCheck 300 x p) t = true ∧
      pairSweep p (p::ps) ts = true) ∧ BaseVerified ps

lemma pairSweep_sound {p : Patch} {ps : List Patch} {ts : List Tree}
    (h : pairSweep p ps ts = true) :
    ∀ q ∈ ps, ∀ x ∈ UnitI, ∀ y ∈ UnitI, PairGood (p.pt x) (q.pt y) := by
  induction ps generalizing ts with
  | nil => simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [pairSweep] at h
    | cons t ts =>
      simp only [pairSweep,Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact pair_sound h.1
      · exact ih h.2 r hr

theorem BaseVerified.sound {ps : List Patch} (h : BaseVerified ps) :
    (∀ p ∈ ps, ∀ x ∈ UnitI, 0 ≤ (p.pt x).r.b) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, ∀ x ∈ UnitI, ∀ y ∈ UnitI, PairGood (p.pt x) (q.pt y)) := by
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
      · exact pairSweep_sound hp r hr x hx y hy
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (pairSweep_sound hp q (List.mem_cons_of_mem _ hq2) y hy x hx).swap
      · exact h2 q hq2 r hr x hx y hy

/-- A compiled signed base defines a concrete nonpositive row for every frame.
No nominal mass or width restriction is needed. -/
theorem BaseVerified.row {ps : List Patch} {xs : List ℤ}
    (h : BaseVerified ps) (hp : spans ps 1 0 xs = true) (hn : spans ps (-1) 0 xs = true)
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
  · exact row_bound hd rep (fun v => hb _ (hm v) _ (hu v))
      (fun v w => hr _ (hm v) _ (hm w) _ (hu v) _ (hu w))
end Kuramoto.Middle
