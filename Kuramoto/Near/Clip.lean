import Kuramoto.Near.Incremental
namespace Kuramoto.Near.Poly
inductive Split where
  | endp
  | height (h : ℕ) (l r : Split)
  | plane (p : Plane) (v w : List Point) (l r : Split)

def Split.verify (ps : List Plane) (vs : List Point) : Split → Bool
  | .endp => true
  | .height _ l r => l.verify ps vs && r.verify ps vs
  | .plane p v w l r =>
    (extendCheck ps p vs v && extendCheck ps (rev p) vs w) &&
      (l.verify (p::ps) v && r.verify (rev p::ps) w)

structure Box where
  lo : ℕ
  hi : ℕ
  vs : List Point
def Split.leaves (b : Box) : Split → List Box
  | .endp => [b]
  | .height k l r => l.leaves {b with hi := k} ++ r.leaves {b with lo := k}
  | .plane _ v w l r => l.leaves {b with vs := v} ++ r.leaves {b with vs := w}
def Box.Contains (b : Box) (x : Vec) (h : ℝ) :=
  b.lo ≤ h*10000 ∧ h*10000 ≤ b.hi ∧ x ∈ hull b.vs

theorem Split.cover {t : Split} {ps : List Plane} {b : Box} {x : Vec} {h : ℝ}
    (hb : Bounded ps) (hx : Feasible ps x) (hl : b.lo ≤ h*10000) (hr : h*10000 ≤ b.hi)
    (c : Complete ps b.vs) (ok : t.verify ps b.vs = true) :
    ∃ u ∈ t.leaves b, u.Contains x h := by
  induction t generalizing ps b with
  | endp => exact ⟨b,by simp [leaves],hl,hr,c.hull hb hx⟩
  | height k l r il ir =>
    simp only [verify,Bool.and_eq_true] at ok
    rcases le_total (h*10000) k with h1|h1
    · obtain ⟨u,hu,he⟩ := il (b:={b with hi := k}) hb hx hl h1 c ok.1
      exact ⟨u,List.mem_append_left _ hu,he⟩
    · obtain ⟨u,hu,he⟩ := ir (b:={b with lo := k}) hb hx h1 hr c ok.2
      exact ⟨u,List.mem_append_right _ hu,he⟩
  | plane p v w l r il ir =>
    simp only [verify,Bool.and_eq_true] at ok
    by_cases he : p.val x ≤ 0
    · obtain ⟨u,hu,he'⟩ := il (b:={b with vs := v}) (extend p hb) (by simpa [Feasible,he] using hx)
        hl hr (extend_ok c ok.1.1) ok.2.1
      exact ⟨u,List.mem_append_left _ hu,he'⟩
    · have hf : (rev p).val x ≤ 0 := by
        simp only [rev,Plane.val,Plane.dir,Int.cast_neg] at *; linarith
      obtain ⟨u,hu,he'⟩ := ir (b:={b with vs := w}) (extend _ hb) (by simpa [Feasible,hf] using hx)
        hl hr (extend_ok c ok.1.2) ok.2.2
      exact ⟨u,List.mem_append_right _ hu,he'⟩

structure Root where
  ps : List Plane
  vs : List Point
  t : Split
def Root.verify (d : Root) := enumerate d.ps d.vs d.ps && d.t.verify d.ps d.vs
def Root.leaves (d : Root) (l h : ℕ) := d.t.leaves ⟨l,h,d.vs⟩
theorem Root.cover {d : Root} {x : Vec} {h : ℝ} {l r : ℕ}
    (hb : Bounded d.ps) (hx : Feasible d.ps x) (hl : l ≤ h*10000) (hr : h*10000 ≤ r)
    (ok : d.verify = true) : ∃ u ∈ d.leaves l r, u.Contains x h := by
  simp only [verify,Bool.and_eq_true] at ok
  exact Split.cover (b:=⟨l,r,d.vs⟩) hb hx hl hr (enum_ok ok.1) ok.2
end Kuramoto.Near.Poly
