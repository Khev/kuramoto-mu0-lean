import Mathlib
/-! PROVED. A vertex enumeration theorem specialized to three real
    coordinates. Consecutively intersect a line in the feasible set with
    two supporting planes, preserving the selected active constraints. -/
namespace Kuramoto.Near.Poly
open Finset
abbrev Vec := ℝ × ℝ × ℝ
structure Plane where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Inhabited
noncomputable section
def Plane.dir (p : Plane) (x : Vec) := p.a*x.1+p.b*x.2.1+p.c*x.2.2
def Plane.val (p : Plane) (x : Vec) := p.dir x+p.d
def Feasible (ps : List Plane) (x : Vec) := ∀ p ∈ ps, p.val x ≤ 0
def Bounded (ps : List Plane) := ∀ v : Vec, v ≠ 0 → ∃ p ∈ ps, 0 < p.dir v
lemma along (p : Plane) (x v : Vec) (t : ℝ) :
    p.val (x+t • v) = p.val x+t*p.dir v := by
  simp only [Plane.val, Plane.dir, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]; ring

variable {ps : List Plane} {x v : Vec}
lemma travel (hb : Bounded ps) (hx : Feasible ps x) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ Feasible ps (x+t • v) ∧
    ∃ p ∈ ps, p.dir v ≠ 0 ∧ p.val (x+t • v) = 0 := by
  classical
  let f := fun p : Plane => -p.val x / p.dir v
  let A := ps.toFinset.filter (fun p => 0 < p.dir v)
  obtain ⟨a,ha,hd⟩ := hb v hv
  have hA : A.Nonempty := ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hd⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image A f hA
  obtain ⟨hm,hv'⟩ := mem_filter.mp hp
  have hp' := List.mem_toFinset.mp hm
  have ht : 0 ≤ f p := div_nonneg (neg_nonneg.mpr (hx p hp')) hv'.le
  refine ⟨f p,ht,?_,p,hp',hv'.ne',?_⟩
  · intro q hq
    rw [along]
    rcases le_or_gt (q.dir v) 0 with h|h
    · exact add_nonpos (hx _ hq) (mul_nonpos_of_nonneg_of_nonpos ht h)
    · have he := hmin q (mem_filter.mpr ⟨List.mem_toFinset.mpr hq,h⟩)
      have hh := (le_div_iff₀ h).mp he
      linarith
  · rw [along]; unfold f
    rw [div_mul_cancel₀ _ hv'.ne']; ring

lemma endpoints {C : Set Vec} (hc : Convex ℝ C) (hb : Bounded ps)
    (hx : Feasible ps x) (hv : v ≠ 0)
    (endpt : ∀ (t : ℝ) (p : Plane), p ∈ ps → p.dir v ≠ 0 →
        Feasible ps (x+t • v) → p.val (x+t • v) = 0 → x+t • v ∈ C) : x ∈ C := by
  obtain ⟨a,ha,hf,p,hp,hd,he⟩ := travel hb hx hv
  obtain ⟨b,hb',hg,q,hq,hd',he'⟩ := travel hb hx (neg_ne_zero.mpr hv)
  have hu := endpt a p hp hd hf he
  have hh : q.dir v ≠ 0 := by
    have hn : q.dir (-v) = -q.dir v := by simp [Plane.dir]; ring
    rw [hn] at hd'; exact neg_ne_zero.mp hd'
  rw [smul_neg, ← neg_smul] at hg he'
  have hl := endpt (-b) q hq hh hg he'
  rcases ha.eq_or_lt with h0|ha'
  · subst a; simpa using hu
  have hpos := add_pos_of_pos_of_nonneg ha' hb'
  have h := hc hu hl (div_nonneg hb' hpos.le) (div_nonneg ha hpos.le)
    (by rw [← add_div,add_comm b a,div_self hpos.ne'])
  convert h using 1
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,
    ← add_div,add_comm b a,div_self hpos.ne',one_smul]
  rw [show b/(a+b)*a+a/(a+b)*-b = 0 by ring,zero_smul,add_zero]

def ex : Vec := (1,0,0)
def ey : Vec := (0,1,0)
def ez : Vec := (0,0,1)
def ax (p : Plane) : Vec := (-(p.b:ℝ),p.a,0)
def cross (p q : Plane) : Vec :=
  ((p.b:ℝ)*q.c-(p.c:ℝ)*q.b,(p.c:ℝ)*q.a-(p.a:ℝ)*q.c,(p.a:ℝ)*q.b-(p.b:ℝ)*q.a)
lemma vertices {C : Set Vec} (hc : Convex ℝ C) (hb : Bounded ps) (hx : Feasible ps x)
    (h : ∀ p ∈ ps, ∀ q ∈ ps, ∀ r ∈ ps, r.dir (cross p q) ≠ 0 →
      ∀ y, Feasible ps y → p.val y = 0 → q.val y = 0 → r.val y = 0 → y ∈ C) : x ∈ C := by
  apply endpoints hc hb hx (v:=ex) (by simp [ex])
  intro t p hp h1 hx1 he
  have hv1 : ax p ≠ 0 := by
    simp only [Plane.dir,ex,mul_one,mul_zero,add_zero] at h1
    exact fun h0 => h1 (congrArg (fun z : Vec => z.2.1) h0)
  apply endpoints hc hb hx1 hv1
  intro t' q hq h2 hx2 hf
  have hv2 : cross p q ≠ 0 := by
    have hu : q.dir (ax p) = (cross p q).2.2 := by simp [Plane.dir,ax,cross];ring
    rw [hu] at h2
    exact fun h0 => h2 (congrArg (fun z : Vec => z.2.2) h0)
  apply endpoints hc hb hx2 hv2
  intro t'' r hr h3 hx3 hg
  apply h p hp q hq r hr h3 _ hx3 _ _ hg
  · rw [along,along,he]
    simp [Plane.dir,ax,cross]; ring
  · rw [along,hf]
    simp [Plane.dir,cross]; right; ring

def cube : List Plane := [⟨-1,0,0,0⟩,⟨1,0,0,-1⟩,⟨0,-1,0,0⟩,⟨0,1,0,-1⟩,⟨0,0,-1,0⟩,⟨0,0,1,-1⟩]
lemma cube_bounded (ps : List Plane) : Bounded (cube++ps) := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ cube, p.dir v ≤ 0 := fun p hp => h p (by simp [hp])
  simp [cube,Plane.dir] at hh
  apply hv
  ext <;> simp <;> linarith
end
end Kuramoto.Near.Poly
