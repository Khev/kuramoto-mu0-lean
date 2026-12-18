import Kuramoto.Near.Clip
/-! PROVED. Only pairs of planes active at an old endpoint can create
    a new vertex. Travel in the direction of the retained halfspace. -/
namespace Kuramoto.Near.Poly

def Point.on (v : Point) (a : Plane) := v.x*a.a+v.y*a.b+v.z*a.c+v.d*a.d == 0

def scan (ps : List Plane) (a : Plane) (vs ws : List Point) :=
  vs.all fun v => v.out a || (ws.any v.same && corners a (a::ps) ws (ps.filter v.on))

variable {ps : List Plane} {vs ws : List Point} {a q r : Plane} {x : Vec}

lemma on_filter {v : Point} (hd : 0 < v.d) (he : v.atVec = x) (hq : q ∈ ps)
    (hx : q.val x = 0) : q ∈ ps.filter v.on := by
  have hd' : (0:ℝ) < v.d := by exact_mod_cast hd
  rw [← he] at hx
  simp only [Point.atVec,Plane.val,Plane.dir] at hx
  field_simp at hx
  refine List.mem_filter.mpr ⟨hq,?_⟩
  rw [Point.on,beq_iff_eq]
  have h : (v.x:ℝ)*q.a+v.y*q.b+v.z*q.c+v.d*q.d = 0 := by linarith
  exact_mod_cast h

lemma out_false {v : Point} (hd : 0 < v.d) (he : v.atVec = x) (hx : a.val x ≤ 0) :
    v.out a = false := by
  have hd' : (0:ℝ) < v.d := by exact_mod_cast hd
  rw [← he] at hx
  simp only [Point.atVec,Plane.val,Plane.dir] at hx
  field_simp at hx
  simp only [Point.out,decide_eq_false_iff_not,not_lt]
  have h : (v.x:ℝ)*a.a+v.y*a.b+v.z*a.c+v.d*a.d ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos hd.le (by exact_mod_cast h)

lemma towards (a q r : Plane) (hd : a.dir (cross q r) ≠ 0) :
    ∃ v : Vec, v ≠ 0 ∧ a.dir v < 0 ∧ q.dir v = 0 ∧ r.dir v = 0 ∧
      ∀ p : Plane, p.dir v ≠ 0 → p.dir (cross q r) ≠ 0 := by
  have hq : q.dir (cross q r) = 0 := by simp [Plane.dir,cross];ring
  have hr : r.dir (cross q r) = 0 := by simp [Plane.dir,cross];ring
  have h : cross q r ≠ 0 := by intro e; apply hd; simp [e,Plane.dir]
  have hn (p : Plane) : p.dir (-cross q r) = -p.dir (cross q r) := by simp [Plane.dir];ring
  rcases lt_or_gt_of_ne hd with e|e
  · exact ⟨_,h,e,hq,hr,fun _ => id⟩
  · exact ⟨_,neg_ne_zero.mpr h,by rw [hn];exact neg_lt_zero.mpr e, by rw [hn,hq,neg_zero],
      by rw [hn,hr,neg_zero],fun p h => neg_ne_zero.mp ((hn p) ▸ h)⟩

lemma scan_ok (hb : Bounded ps) (h : Complete ps vs)
    (ok : scan ps a vs ws = true) : Complete (a::ps) ws := by
  have hu : vs.all (fun v => v.out a || ws.any v.same) = true := by
    simp only [scan,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok ⊢
    intro v hv
    exact (ok v hv).imp_right And.left
  apply by_faces
  · intro q hq r hr hd y hy ha h1 h2
    have hd' : a.dir (cross q r) ≠ 0 := by rwa [cyc] at hd
    obtain ⟨v,hv,hdv,hqv,hrv,he⟩ := towards _ _ _ hd'
    obtain ⟨t,ht,hf,p,hp,hpv,h3⟩ := travel hb
      (fun b hb => hy b (List.mem_cons_of_mem _ hb)) hv
    have hq' : q.val (y+t • v) = 0 := by rw [along,hqv,h1];ring
    have hr' : r.val (y+t • v) = 0 := by rw [along,hrv,h2];ring
    obtain ⟨w,hw,hw',hew⟩ := h q hq r hr p hp (he p hpv) _ hf hq' hr' h3
    have ha' : a.val (y+t • v) ≤ 0 := by rw [along,ha,zero_add];exact mul_nonpos_of_nonneg_of_nonpos ht hdv.le
    have h' := List.all_eq_true.mp ok w hw
    simp only [out_false hw' hew ha',Bool.false_or,Bool.and_eq_true] at h'
    exact corners_ok h'.2 q (on_filter hw' hew hq hq') r (on_filter hw' hew hr hr') hd y hy ha h1 h2
  · intro b h1 c h2 d h3 hd y hy he hf hg
    exact inherit_vertex hu (hy a (by simp)) (h b h1 c h2 d h3 hd y
      (fun p hp => hy p (List.mem_cons_of_mem _ hp)) he hf hg)
end Kuramoto.Near.Poly
