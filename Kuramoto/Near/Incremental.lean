import Kuramoto.Near.Hull
/-! PROVED. Extend a verified vertex list by inspecting old vertices and
    only the new intersections involving the added plane. -/
namespace Kuramoto.Near.Poly
noncomputable section
variable {p q r : Plane} {x : Vec} {ps : List Plane} {vs : List Point}

def Listed (vs : List Point) (x : Vec) := ∃ v ∈ vs, 0 < v.d ∧ v.atVec = x
def Complete (ps : List Plane) (vs : List Point) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps, r.dir (cross p q) ≠ 0 →
    ∀ x, Feasible ps x → p.val x = 0 → q.val x = 0 → r.val x = 0 → Listed vs x

lemma Complete.hull {x : Vec} (cert : Complete ps vs) (hb : Bounded ps) (hx : Feasible ps x) :
    x ∈ Poly.hull vs := by
  apply vertices (convex_convexHull ℝ _) hb hx
  intro p hp q hq r hr hd y hy he hf hg
  obtain ⟨v,hv,_,hv'⟩ := cert p hp q hq r hr hd y hy he hf hg
  exact subset_convexHull ℝ _ ⟨v,hv,hv'⟩

lemma triple_ok (ok : triple ps vs p q r = true) (hd : r.dir (cross p q) ≠ 0)
    (hy : Feasible ps x) (e1 : p.val x = 0) (e2 : q.val x = 0) (e3 : r.val x = 0) : Listed vs x := by
  let u := vertex p q r
  have hu : (u.d : ℝ) ≠ 0 := by rw [show u = vertex p q r by rfl,vertex_d]; exact hd
  have hd' : u.d ≠ 0 := by exact_mod_cast hu
  obtain ⟨ha,hb,hc⟩ := solve e1 e2 e3
  change (u.x:ℝ) = _*u.d at ha
  change (u.y:ℝ) = _*u.d at hb
  change (u.z:ℝ) = _*u.d at hc
  change (u.d == 0 || ps.any u.out || vs.any u.same) = true at ok
  simp only [Bool.or_eq_true,beq_iff_eq,hd',false_or,List.any_eq_true] at ok
  rcases ok with ⟨a,hmem,he⟩|⟨v,hmem,he⟩
  · simp only [Point.out,decide_eq_true_eq] at he
    have h' : (0:ℝ) < u.d*((u.x:ℝ)*a.a+u.y*a.b+u.z*a.c+u.d*a.d) := by exact_mod_cast he
    rw [ha,hb,hc] at h'
    have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u.d:ℝ)) (hy a hmem)
    unfold Plane.val Plane.dir at ht
    exfalso; linarith only [ht,h']
  · have eq : u.atVec = x := by simp [Point.atVec,ha,hb,hc,hu]
    have eq' := (u.ok hu he).symm.trans eq
    simp only [Point.same,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨v,hmem,he.1.1.1,eq'⟩

def Faces (a : Plane) (qs ps : List Plane) (vs : List Point) : Prop :=
  ∀ b ∈ qs, ∀ c ∈ qs, c.dir (cross a b) ≠ 0 →
    ∀ x, Feasible ps x → a.val x = 0 → b.val x = 0 → c.val x = 0 → Listed vs x

lemma cyc (p q r : Plane) : r.dir (cross p q) = p.dir (cross q r) := by
  unfold Plane.dir cross; dsimp; ring
lemma rev_dir (p q r : Plane) : r.dir (cross p q) = -r.dir (cross q p) := by
  unfold Plane.dir cross; dsimp; ring
lemma dup (p q : Plane) : q.dir (cross p p) = 0 := by simp [Plane.dir,cross]; ring

def corners (a : Plane) (ps : List Plane) (vs : List Point) : List Plane → Bool
  | [] => true
  | b::qs => qs.all (triple ps vs a b) && corners a ps vs qs

lemma corners_ok {qs : List Plane} (h : corners p ps vs qs = true) : Faces p qs ps vs := by
  induction qs with
  | nil => simp [Faces]
  | cons b qs ih =>
    simp only [corners,Bool.and_eq_true,List.all_eq_true] at h
    intro c hc d hd hn y hy h1 h2 h3
    simp only [List.mem_cons] at hc hd
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
    · exfalso; apply hn; rw [cyc,dup]
    · exact triple_ok (h.1 _ hd) hn hy h1 h2 h3
    · apply triple_ok (h.1 _ hc) _ hy h1 h3 h2
      rwa [cyc,rev_dir,neg_ne_zero,← cyc]
    · exact ih h.2 _ hc _ hd hn y hy h1 h2 h3

lemma by_faces {a : Plane} {qs : List Plane} (f : Faces a qs ps vs)
    (h : ∀ p ∈ qs, ∀ q ∈ qs, ∀ r ∈ qs, r.dir (cross p q) ≠ 0 →
      ∀ x, Feasible ps x → p.val x = 0 → q.val x = 0 → r.val x = 0 → Listed vs x) :
    ∀ p ∈ a::qs, ∀ q ∈ a::qs, ∀ r ∈ a::qs, r.dir (cross p q) ≠ 0 →
      ∀ x, Feasible ps x → p.val x = 0 → q.val x = 0 → r.val x = 0 → Listed vs x := by
  intro b hb c hc d hd hn y hy h1 h2 h3
  simp only [List.mem_cons] at hb hc hd
  rcases hb with rfl|hb <;> rcases hc with rfl|hc <;>
    rcases hd with rfl|hd
  · exact (hn (dup _ _)).elim
  · exact (hn (dup _ _)).elim
  · exfalso; apply hn; rw [← cyc,dup]
  · exact f _ hc _ hd hn y hy h1 h2 h3
  · exfalso; apply hn; rw [cyc,dup]
  · rw [cyc] at hn; exact f _ hd _ hb hn y hy h2 h3 h1
  · rw [← cyc] at hn; exact f _ hb _ hc hn y hy h3 h1 h2
  · exact h _ hb _ hc _ hd hn y hy h1 h2 h3

def enumerate (ps : List Plane) (vs : List Point) : List Plane → Bool
  | [] => true
  | a::qs => corners a ps vs qs && enumerate ps vs qs
lemma enum_ok (h : enumerate ps vs ps = true) : Complete ps vs := by
  suffices aux : ∀ qs, enumerate ps vs qs = true →
      ∀ p ∈ qs, ∀ q ∈ qs, ∀ r ∈ qs, r.dir (cross p q) ≠ 0 →
      ∀ x, Feasible ps x → p.val x = 0 → q.val x = 0 → r.val x = 0 → Listed vs x from aux ps h
  intro qs
  induction qs with
  | nil => simp
  | cons a qs ih =>
    intro ok; simp only [enumerate,Bool.and_eq_true] at ok
    exact by_faces (corners_ok ok.1) (ih ok.2)

def extendCheck (ps : List Plane) (a : Plane) (vs ws : List Point) :=
  (vs.all fun v => v.out a || ws.any v.same) && corners a (a::ps) ws ps
lemma inherit_vertex {a : Plane} {ws : List Point} (h : vs.all (fun v => v.out a || ws.any v.same) = true)
    (hx : a.val x ≤ 0) (hs : Listed vs x) : Listed ws x := by
  obtain ⟨v,hv,hd,rfl⟩ := hs
  have hd' : (0:ℝ) < v.d := by exact_mod_cast hd
  have e := List.all_eq_true.mp h v hv
  simp only [Bool.or_eq_true,List.any_eq_true] at e
  rcases e with h'|⟨w,hw,he⟩
  · simp only [Point.out,decide_eq_true_eq] at h'
    have h'' : (0:ℝ) < v.d*((v.x:ℝ)*a.a+v.y*a.b+v.z*a.c+v.d*a.d) := by exact_mod_cast h'
    unfold Point.atVec Plane.val Plane.dir at hx
    dsimp at hx; field_simp at hx
    exfalso; linarith only [hx,pos_of_mul_pos_right h'' hd'.le]
  · have hw' := (v.ok hd'.ne' he).symm
    simp only [Point.same,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨w,hw,he.1.1.1,hw'⟩

lemma extend_ok {a : Plane} {ws : List Point} (h : Complete ps vs)
    (ok : extendCheck ps a vs ws = true) : Complete (a::ps) ws := by
  simp only [extendCheck,Bool.and_eq_true] at ok
  apply by_faces (corners_ok ok.2)
  intro b hb c hc d hd hn y hy h1 h2 h3
  exact inherit_vertex ok.1 (hy a (by simp)) (h b hb c hc d hd hn y
    (fun p hp => hy p (List.mem_cons_of_mem _ hp)) h1 h2 h3)
end
end Kuramoto.Near.Poly
