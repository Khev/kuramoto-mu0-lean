import Kuramoto.Near.ConePair
namespace Kuramoto.Near.Cone
open Mu0
abbrev Field := Fin 4 → Chart

def bcheck (k : ℤ) (p : Chart) (t : Tree) :=
  test (fun x _ =>
    let u := coord 1050 1 x*K k
    let a := common 1050 1 x*K 1000
    Hom.accept 1050 11 (up u a p).r.b && Hom.accept 1050 11 (up u a p).r.d) t

def Bound (p : Chart) : Prop :=
  ∀ z : ℝ, |z| < 829/1000 → 0 ≤ (p.pt z).r.b ∧ 0 ≤ (p.pt z).r.d

lemma hit {x : ℝ} (h : |x| < 829/1000) :
    ∃ k : ℤ, (k = 829 ∨ k = -829) ∧ ∃ u ∈ UnitI, radial k u = x := by
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  rcases le_total 0 x with e|e
  · exact ⟨829, Or.inl rfl,x*1000/829,⟨by linarith,by linarith⟩,by unfold radial;push_cast;ring⟩
  · exact ⟨-829, Or.inr rfl,-x*1000/829,⟨by linarith,by linarith⟩,by unfold radial;push_cast;ring⟩

theorem b_sound {p : Chart} (hp : 0 < p.d) {t r : Tree}
    (a : bcheck 829 p t = true) (b : bcheck (-829) p r = true) : Bound p := by
  intro z hz
  obtain ⟨k,hk,x,hx,rfl⟩ := hit hz
  obtain ⟨s,hs⟩ : ∃ s, bcheck k p s = true := by
    rcases hk with rfl | rfl
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
  apply test_sound (P:=fun u _ => 0 ≤ (p.pt (radial k u)).r.b ∧ 0 ≤ (p.pt (radial k u)).r.d)
    hs _ x hx 0 ⟨le_rfl,zero_le_one⟩
  intro l m hl hm he u hu v hv
  have h := xAxis 1050 u v hl
  have h1 := (h.u.scale k).changeVal (b:=((l.d:ℝ)*1000)*radial k (l.atPt u)) (by unfold radial;ring)
  have h2 := (h.a.scale 1000).changeVal (b:=((l.d:ℝ)*1000)) (by push_cast; rfl)
  have hf := realize h1 h2 p hp
  have ha : 0 < (A ((l.d:ℝ)*1000) p)^2 := by unfold A; positivity
  simp only [Bool.and_eq_true] at he
  exact ⟨nonneg_of_mul_nonneg_right (hf.b.sound (by decide) (by decide : slot 10 0 < 11) hu hv he.1) ha,
    nonneg_of_mul_nonneg_right (hf.d.sound (by decide) (by decide : slot 10 0 < 11) hu hv he.2) ha⟩

lemma ratio {x y : ℝ} (h : |y| ≤ |x|) : ∃ v ∈ UnitI, x*tangent v = y := by
  by_cases ex : x = 0
  · rw [ex,abs_zero,abs_nonpos_iff] at h
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [h,ex,zero_mul]⟩
  have hy : |y/x| ≤ 1 := by rw [abs_div,div_le_one (abs_pos.mpr ex)]; exact h
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  refine ⟨(y/x+1)/2,⟨by linarith,by linarith⟩,?_⟩
  unfold tangent; field_simp; ring

def Wedge (p q : Chart) := ∀ x : ℝ, |x| < 829/1000 →
  ∀ y : ℝ, |y| ≤ |x| → PairGood (p.pt x) (q.pt y)
theorem wedge_sound {p q : Chart} {t r : Tree} {w : ℕ}
    (hp : 0 < p.d) (hq : 0 < q.d)
    (a : tested w 829 p q t = true) (b : tested w (-829) p q r = true) : Wedge p q := by
  intro x hx y hy
  obtain ⟨k,hk,u,hu,rfl⟩ := hit hx
  obtain ⟨v,hv,rfl⟩ := ratio hy
  rcases hk with rfl|rfl
  · exact tri_sound hp hq a u hu v hv
  · exact tri_sound hp hq b u hu v hv

structure Good (f : Field) : Prop where
  j : ∀ i, (f i).j = i
  d : ∀ i, 0 < (f i).d
  b : ∀ i, Bound (f i)
  wedge : ∀ i j, Wedge (f i) (f j)
lemma Good.pairs {f : Field} (h : Good f) (i j : Fin 4) (x y : ℝ)
    (hx : |x| < 829/1000) (hy : |y| < 829/1000) : PairGood ((f i).pt x) ((f j).pt y) := by
  rcases le_total |y| |x| with e|e
  · exact h.wedge _ _ x hx y e
  · exact (h.wedge _ _ y hy x e).swap
end Kuramoto.Near.Cone
