import Kuramoto.Near.Polyhedron

namespace Kuramoto.Near.Poly
structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ
  deriving Inhabited
noncomputable def Point.atVec (p : Point) : Vec := (p.x/p.d,p.y/p.d,p.z/p.d)
def Point.same (p q : Point) : Bool :=
  decide (0 < q.d) && p.x*q.d == q.x*p.d && p.y*q.d == q.y*p.d && p.z*q.d == q.z*p.d
def Point.out (p : Point) (q : Plane) : Bool :=
  decide (0 < p.d*(p.x*q.a+p.y*q.b+p.z*q.c+p.d*q.d))

def det (a b c d e f g h i : ℤ) := a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)
def vertex (p q r : Plane) : Point :=
  ⟨det (-p.d) p.b p.c (-q.d) q.b q.c (-r.d) r.b r.c,
   det p.a (-p.d) p.c q.a (-q.d) q.c r.a (-r.d) r.c,
   det p.a p.b (-p.d) q.a q.b (-q.d) r.a r.b (-r.d),
   det p.a p.b p.c q.a q.b q.c r.a r.b r.c⟩

def triple (ps : List Plane) (vs : List Point) (p q r : Plane) : Bool :=
  let w := vertex p q r
  w.d == 0 || ps.any w.out || vs.any w.same
def check (ps : List Plane) (vs : List Point) : Bool :=
  ps.all fun p => ps.all fun q => ps.all fun r => triple ps vs p q r
noncomputable def hull (vs : List Point) := convexHull ℝ (Point.atVec '' {v | v ∈ vs})

variable {p q r : Plane} {x : Vec} {v w : Point}
lemma vertex_d : ((vertex p q r).d:ℝ) = r.dir (cross p q) := by
  unfold vertex det Plane.dir cross
  dsimp; push_cast; ring

lemma solve (a : p.val x = 0) (b : q.val x = 0) (c : r.val x = 0) :
    let u := vertex p q r
    (u.x:ℝ) = x.1*u.d ∧ (u.y:ℝ) = x.2.1*u.d ∧ (u.z:ℝ) = x.2.2*u.d := by
  have ha : (p.d:ℝ) = -p.dir x := by unfold Plane.val at a; linarith
  have hb : (q.d:ℝ) = -q.dir x := by unfold Plane.val at b; linarith
  have hc : (r.d:ℝ) = -r.dir x := by unfold Plane.val at c; linarith
  simp only [vertex,det]
  push_cast
  rw [ha,hb,hc]; unfold Plane.dir
  constructor
  · ring
  constructor <;> ring

lemma Point.ok (hd : (v.d : ℝ) ≠ 0) (he : v.same w = true) : v.atVec = w.atVec := by
  simp only [Point.same, Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq] at he
  have hw : (w.d:ℝ) ≠ 0 := by exact_mod_cast he.1.1.1.ne'
  unfold Point.atVec
  exact Prod.ext ((div_eq_div_iff hd hw).mpr (by exact_mod_cast he.1.1.2))
    (Prod.ext ((div_eq_div_iff hd hw).mpr (by exact_mod_cast he.1.2))
      ((div_eq_div_iff hd hw).mpr (by exact_mod_cast he.2)))

lemma checked {ps : List Plane} {vs : List Point} (hb : Bounded ps) (hx : Feasible ps x)
    (ok : check ps vs = true) : x ∈ hull vs := by
  apply vertices (convex_convexHull ℝ _) hb hx
  intro p hp q hq r hr hd y hy e1 e2 e3
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq) r hr
  let u := vertex p q r
  have hu : (u.d : ℝ) ≠ 0 := by rw [show u = vertex p q r by rfl,vertex_d]; exact hd
  have hd' : u.d ≠ 0 := by exact_mod_cast hu
  obtain ⟨ha,hb,hc⟩ := solve e1 e2 e3
  change (u.x:ℝ) = _*u.d at ha
  change (u.y:ℝ) = _*u.d at hb
  change (u.z:ℝ) = _*u.d at hc
  change (u.d == 0 || ps.any u.out || vs.any u.same) = true at h
  simp only [Bool.or_eq_true,beq_iff_eq,hd',false_or,List.any_eq_true] at h
  rcases h with ⟨a,hmem,he⟩|⟨v,hmem,he⟩
  · simp only [Point.out,decide_eq_true_eq] at he
    have h' : (0:ℝ) < u.d*((u.x:ℝ)*a.a+u.y*a.b+u.z*a.c+u.d*a.d) := by exact_mod_cast he
    rw [ha,hb,hc] at h'
    have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u.d:ℝ)) (hy a hmem)
    unfold Plane.val Plane.dir at ht
    exfalso; linarith only [ht,h']
  · have eq : u.atVec = y := by
      simp [Point.atVec,ha,hb,hc,hu]
    exact subset_convexHull ℝ _ ⟨v,hmem,(u.ok hu he).symm.trans eq⟩

def rev (p : Plane) : Plane := ⟨-p.a,-p.b,-p.c,-p.d⟩
inductive Cell where
  | leaf (vs : List Point)
  | fork (p : Plane) (l r : Cell)
def Cell.verify (ps : List Plane) : Cell → Bool
  | .leaf vs => check ps vs
  | .fork p l r => l.verify (p::ps) && r.verify (rev p::ps)
def Cell.leaves : Cell → List (List Point)
  | .leaf vs => [vs]
  | .fork _ l r => l.leaves ++ r.leaves
lemma extend {ps : List Plane} (p : Plane) (hb : Bounded ps) : Bounded (p::ps) := by
  intro v hv; obtain ⟨a,ha,he⟩ := hb v hv
  exact ⟨a,List.mem_cons_of_mem _ ha,he⟩

theorem Cell.cover {ps : List Plane} {t : Cell} (hb : Bounded ps) (hx : Feasible ps x)
    (ok : t.verify ps = true) : ∃ vs ∈ t.leaves, x ∈ hull vs := by
  induction t generalizing ps with
  | leaf vs => exact ⟨vs,by simp [leaves],checked hb hx ok⟩
  | fork p l r il ir =>
    simp only [verify,Bool.and_eq_true] at ok
    by_cases h : p.val x ≤ 0
    · obtain ⟨vs,hv,he⟩ := il (extend p hb) (by simpa [Feasible,h] using hx) ok.1
      exact ⟨vs,List.mem_append_left _ hv,he⟩
    · have hr : (rev p).val x ≤ 0 := by
        simp only [Plane.val,Plane.dir,rev,Int.cast_neg] at *
        linarith
      obtain ⟨vs,hv,he⟩ := ir (extend (rev p) hb) (by simpa [Feasible,hr] using hx) ok.2
      exact ⟨vs,List.mem_append_right _ hv,he⟩
end Kuramoto.Near.Poly
