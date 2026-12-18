import Kuramoto.Near.Exterior
import Kuramoto.Near.Hull
namespace Kuramoto.Near.Exterior
open Kuramoto.Near.Poly Mu0
def form (w a b c n : ℤ) : Plane := ⟨a-w,b-w,c-w,n+w⟩
def simplex : List Plane :=
  [⟨-1,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,0,-1,0⟩,⟨1,1,1,-1⟩]
def sector (i : Fin 4) : List Plane :=
  [form 1 0 0 (-1) 0,form 1 0 (-1) 0 0,form 0 (-1) 0 1 0,
    if i = 1 then form 0 (-1) 1 0 0 else form 0 1 (-1) 0 0]
def withM (i : Fin 4) (w u c d : ℤ) :=
  if i = 1 then form w u 0 c d else form w 0 u c d
def support (i : Fin 4) (t : Line) :=
  withM i (-(t.p:ℤ)*1000) t.u (-100000) t.v
def rangePs (i : Fin 4) (b : Band) :=
  [withM i 0 100000 0 (-b.hi:ℤ),withM i 0 (-100000) 0 b.lo,
   form (-200000) 0 0 (-100000) 69195]
def other (b : Band) (side : Bool) : List Plane :=
  if b.hi ≤ 26741 then
    [if side then form 0 0 0 100000 (-25542) else form 0 0 100000 0 (-25542)]
  else []
def planes (i : Fin 4) (b : Band) (side : Bool) :=
  simplex ++ sector i ++ rangePs i b ++ other b side ++ b.lines.map (support i)

lemma bounded (i : Fin 4) (b : Band) (side : Bool) : Bounded (planes i b side) := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ simplex, p.dir v ≤ 0 := fun p hp => h p (by simp [planes,hp])
  simp [simplex,Plane.dir] at hh
  apply hv; ext <;> simp <;> linarith

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
noncomputable def abc (O : OrderedSheets s.θ) : Vec := (O.X 1,O.X 2,O.X 3)
lemma form_eq (O : OrderedSheets s.θ) (w a b c n : ℤ) :
    (form w a b c n).val (abc O) =
      w*O.X 0+a*O.X 1+b*O.X 2+c*O.X 3+n := by
  have h := O.mass_one
  rw [Fin.sum_univ_four] at h
  simp only [abc,form,Plane.val,Plane.dir]; push_cast
  linear_combination -(w:ℝ)*h

variable {O : OrderedSheets s.θ} {i : Fin 4}
lemma withM_eq (h : i=1 ∨ i=2) (w u c n : ℤ) :
    (withM i w u c n).val (abc O) = w*O.X 0+u*O.X i+c*O.X 3+n := by
  rcases h with h|h <;> subst i <;> simp [withM,form_eq]

lemma feasible {b : Band} (hi : i = 1 ∨ i = 2) (hm : ∀ j, O.X j ≤ O.X i)
    (ht : Inside b (O.X i) (O.X 0) (O.X 2) (O.X 3)) :
    ∃ side, Feasible (planes i b side) (abc O) := by
  obtain ⟨⟨hl,hh⟩,hw,ho,hp⟩ := ht
  have h1 : Feasible simplex (abc O) := by
    have h := O.mass_one
    rw [Fin.sum_univ_four] at h
    simp [Feasible,simplex,abc,Plane.val,Plane.dir]
    (repeat' apply And.intro) <;> linarith [O.mass_nonneg 0,O.mass_nonneg 1,O.mass_nonneg 2,O.mass_nonneg 3]
  have h2 : Feasible (sector i) (abc O) := by
    rcases hi with rfl | rfl <;> norm_num [Feasible,sector,form_eq] <;>
      (repeat' apply And.intro) <;> linarith [O.C_le_A,O.W_le 2,O.W_le 3,hm 1,hm 2]
  have h3 : Feasible (rangePs i b) (abc O) := by
    norm_num [Feasible,rangePs,withM_eq hi,form_eq]
    (repeat' apply And.intro) <;> linarith
  have h4 : ∃ side, Feasible (other b side) (abc O) := by
    by_cases h : b.hi ≤ 26741
    · rcases ho h with h'|h'
      · exact ⟨true, by norm_num [Feasible,other,h,form_eq]; linarith⟩
      · exact ⟨false, by norm_num [Feasible,other,h,form_eq]; linarith⟩
    · exact ⟨false,by simp [Feasible,other,h]⟩
  have h5 : Feasible (b.lines.map (support i)) (abc O) := by
    intro p h
    obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp h
    have he := hp t hmem
    unfold Above at he
    unfold support; rw [withM_eq hi]; push_cast; linarith
  obtain ⟨side,hside⟩ := h4
  refine ⟨side,?_⟩
  intro p h
  simp only [planes,List.mem_append] at h
  rcases h with (((h|h)|h)|h)|h
  · exact h1 p h
  · exact h2 p h
  · exact h3 p h
  · exact hside p h
  · exact h5 p h
end Kuramoto.Near.Exterior
