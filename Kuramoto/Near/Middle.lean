import Kuramoto.Near.Clip
import Kuramoto.Near.Domain
import Kuramoto.Near.Route
namespace Kuramoto.Near.Middle
open Mu0 Kuramoto.Near.Poly
open Exterior (form withM withM_eq form_eq simplex sector abc)
noncomputable section

def loss (x H : ℝ) := x*(6929/10000-x) - (614/100*x+566/100*H)*H^2

lemma secant {L R p a b M W C H : ℝ} (hp : 0 ≤ p) (hl : L ≤ M) (hh : M ≤ R)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hw : loss M H ≤ 2*W*C)
    (eL : (a*L+b)^2 ≤ 2*p*loss L H)
    (eH : (a*R+b)^2 ≤ 2*p*loss R H) :
    a*M+b ≤ p*W+C := by
  have he : (a*M+b)^2 ≤ 2*p*loss M H := by
    rcases hl.eq_or_lt with he|he
    · rw [← he]; exact eL
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hh))
    have hn : 0 ≤ (a^2+2*p)*(R-L)*(M-L)*(R-M) := by
      have := sub_nonneg.mpr hh
      have := sub_nonneg.mpr hl
      have := sub_nonneg.mpr (hl.trans hh)
      positivity
    unfold loss at *
    linarith only [mul_le_mul_of_nonneg_left eL (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_left eH (sub_nonneg.mpr hl),hn]
  have he' : (a*M+b)^2 ≤ (p*W+C)^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hw hp,sq_nonneg (p*W-C)]
  nlinarith only [he',add_nonneg (mul_nonneg hp hW) hC]

structure Line where
  p : ℕ
  u : ℤ
  v : ℤ
  d : ℕ
def Line.ok (t : Line) (a b h : ℕ) :=
  0 < t.d ∧ ((t.u:ℝ)/t.d*(a/100000)+(t.v:ℝ)/t.d)^2 ≤ 2*(t.p/100:ℝ)*loss (a/100000) (h/10000) ∧
    ((t.u:ℝ)/t.d*(b/100000)+(t.v:ℝ)/t.d)^2 ≤ 2*(t.p/100:ℝ)*loss (b/100000) (h/10000)
def plane (j : Fin 4) (t : Line) :=
  withM j (-(t.p:ℤ)*t.d) (100*t.u) (-100*(t.d:ℤ)) (100*t.v)

def planes (j : Fin 4) (a b : ℕ) (ts : List Line) :=
  simplex ++ sector j ++ [form (-1000) 0 0 0 99,withM j 0 100000 0 (-b:ℤ),
      withM j 0 (-100000) 0 a] ++ ts.map (plane j)

lemma bounded (j : Fin 4) (a b : ℕ) (ts : List Line) : Bounded (planes j a b ts) := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ simplex, p.dir v ≤ 0 := fun p hp => h p (by simp [planes,hp])
  simp [simplex,Plane.dir] at hh
  apply hv; ext <;> simp <;> linarith

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {j : Fin 4}
  {O : OrderedSheets s.θ} {a b l h : ℕ} {ts : List Line}

lemma root_mem (hd : DegreeGE s m) (hj : j = 1 ∨ j = 2) (hm : ∀ i, O.X i ≤ O.X j)
    (hp : 0 < O.sheets.width) (hz : O.sheets.width ≤ h/10000) (hH : h ≤ 1060)
    (hl : a/100000 ≤ O.X j) (hr : O.X j ≤ b/100000) (g : ∀ t ∈ ts, t.ok a b h) :
    Feasible (planes j a b ts) (abc O) := by
  have hx : O.sheets.width ≤ 53/500 := by
    have : (h:ℝ) ≤ 1060 := by exact_mod_cast hH
    linarith
  have hw := Bounds.lower_mass hd O hp hx 0
  have h1 : Feasible simplex (abc O) := by
    have e := O.mass_one
    rw [Fin.sum_univ_four] at e
    simp [Feasible,simplex,abc,Plane.val,Plane.dir]
    (repeat' apply And.intro) <;> linarith [O.mass_nonneg 0,O.mass_nonneg 1,O.mass_nonneg 2,O.mass_nonneg 3]
  have h2 : Feasible (sector j) (abc O) := by
    rcases hj with rfl | rfl <;> norm_num [Feasible,sector,form_eq] <;>
      (repeat' apply And.intro) <;> linarith [O.C_le_A,O.W_le 2,O.W_le 3,hm 1,hm 2]
  have h3 : Feasible [form (-1000) 0 0 0 99, withM j 0 100000 0 (-b:ℤ),
      withM j 0 (-100000) 0 a] (abc O) := by
    norm_num [Feasible,withM_eq hj,form_eq]
    (repeat' apply And.intro) <;> linarith
  have he := (Bounds.necessary hd hm (hp.trans_le hz) hz).cut j 3
  rw [show (3:Fin 4)+1 = 0 by decide] at he
  have hc : loss (O.X j) (h/10000) ≤ 2*O.X 0*O.X 3 := by
    unfold loss; unfold m at he; linarith only [he,O.mass_nonneg j]
  have h4 : Feasible (ts.map (plane j)) (abc O) := by
    intro p ht; obtain ⟨t,htm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hd',ha,hb⟩ := g t htm
    have ht' := secant (by positivity : 0 ≤ (t.p:ℝ)/100) hl hr
      (O.mass_nonneg 0) (O.mass_nonneg 3) hc ha hb
    have : (0:ℝ) < t.d := by exact_mod_cast hd'
    field_simp at ht'
    unfold plane; rw [withM_eq hj]; push_cast; linarith only [ht']
  intro p ht
  simp only [planes,List.mem_append] at ht
  rcases ht with ((ht|ht)|ht)|ht
  · exact h1 p ht
  · exact h2 p ht
  · exact h3 p ht
  · exact h4 p ht

def Eliminated (j : Fin 4) (cells : List Box) :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, (∀ i, O.X i ≤ O.X j) →
      ∀ box ∈ cells, box.Contains (abc O) O.sheets.width → False

theorem via_root (hj : j = 1 ∨ j = 2) (hp : 0 < l) (hH : h ≤ 1060)
    (g : ∀ t ∈ ts, t.ok a b h) (vs : List Point) (T : Split)
    (e : Root.verify ⟨planes j a b ts,vs,T⟩ = true)
    (ex : Eliminated j (T.leaves ⟨l,h,vs⟩)) :
    Zone j (l/10000) (h/10000) (a/100000) (b/100000) := by
  intro V _ _ s hd O hm h1 h2 ha hb
  have h3 := root_mem hd hj hm (lt_of_lt_of_le (by positivity) h1) h2 hH ha hb g
  obtain ⟨u,hu,he⟩ := Root.cover (l:=l) (r:=h) (d:=⟨planes j a b ts,vs,T⟩)
    (h:=O.sheets.width) (bounded j a b ts) h3 (by linarith) (by linarith) e
  exact ex V s hd O hm u hu he

lemma skip {L H a b : ℝ} (hl : 101/10000 ≤ L) (hh : H ≤ 53/500) (hb : b ≤ 37/100)
    (h : 99/1000*(a+6929/10000-1) > (283/100*b+566/100*H)*H^2/2)
    (ha : 0 ≤ b) : Zone j L H a b := by
  intro V _ _ s hd O hm h1 h2 h3 h4
  have hp : 0 < O.sheets.width := by linarith
  have hz : 0 < H := hp.trans_le h2
  have hw := Bounds.lower_mass hd O hp (h2.trans hh) (j+2)
  have ho := (Bounds.necessary hd hm hz h2).opp
  have he : 0 ≤ O.X j + m - 1 := by
    unfold m; linarith only [h,h3,show 0 ≤ (283/100*b+566/100*H)*H^2/2 by positivity]
  have hu := mul_le_mul_of_nonneg_right hw.le he
  have hf := mul_le_mul_of_nonneg_right (show 284/100*(O.X j + 142/100*H) ≤
    283/100*b+566/100*H by linarith only [h4,hb,h1,h2,hl]) (sq_nonneg H)
  unfold m at hu ho
  linarith only [h,hu,ho,hf,h3]
end
end Kuramoto.Near.Middle
