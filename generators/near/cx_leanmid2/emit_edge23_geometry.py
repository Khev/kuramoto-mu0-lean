from pathlib import Path
exec(Path('emit_m6_edge23.py').read_text().split('# Proxy price rows')[0])
s='''import Kuramoto.Middle.M6Edge23.Moments
import Kuramoto.Middle.M6Join
import Kuramoto.Near.Clip
namespace Kuramoto.Middle.M6Edge23
open Kuramoto.Near Mu0 Poly
set_option maxHeartbeats 200000
set_option maxRecDepth 100000
noncomputable section

def planes : List Plane := Exterior.simplex ++ Exterior.sector 2 ++
  [⟨0,-200,0,53⟩,⟨0,200,0,-57⟩,⟨0,0,200,-47⟩]
def root : Root := ⟨planes,['''+','.join(point(tuple(Q(x,sum(v)) for x in v)) for v in U)+'''],
  .plane ⟨125,125,250,-129⟩ C0.box.vs C1.box.vs .endp .endp⟩
theorem verified : root.verify=true := by decide +kernel
theorem leaves : root.leaves 750 1060=[C0.box,C1.box] := rfl
lemma bounded : Bounded planes := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ Exterior.simplex,p.dir v ≤ 0 := fun p hp => h p (by simp [planes,hp])
  simp [Exterior.simplex,Plane.dir] at hh
  apply hv; ext <;> simp <;> linarith

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
lemma feasible (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X 2)
    (hl : 265/1000 ≤ O.X 2) (hh : O.X 2 ≤ 57/200) (hc : O.X 3 ≤ 235/1000) :
    Feasible planes (Exterior.abc O) := by
  have h1 : Feasible Exterior.simplex (Exterior.abc O) := by
    have h := O.mass_one
    rw [Fin.sum_univ_four] at h
    simp [Feasible,Exterior.simplex,Exterior.abc,Plane.val,Plane.dir]
    (repeat' apply And.intro) <;> linarith [O.mass_nonneg 0,O.mass_nonneg 1,O.mass_nonneg 2,O.mass_nonneg 3]
  have h2 : Feasible (Exterior.sector 2) (Exterior.abc O) := by
    norm_num [Feasible,Exterior.sector,Exterior.form_eq]
    (repeat' apply And.intro) <;> linarith [O.C_le_A,O.W_le 2,O.W_le 3,hm 1,hm 2]
  intro p hp
  simp only [planes,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · exact h1 p hp
  · exact h2 p hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;>
      norm_num [Plane.val,Plane.dir,Exterior.abc] <;> linarith

theorem cover (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X 2)
    (hl : 265/1000 ≤ O.X 2) (hh : O.X 2 ≤ 57/200) (hc : O.X 3 ≤ 235/1000)
    (hw0 : 3/40 ≤ O.sheets.width) (hw1 : O.sheets.width ≤ 53/500) :
    C0.box.Contains (Exterior.abc O) O.sheets.width ∨
    C1.box.Contains (Exterior.abc O) O.sheets.width := by
  obtain ⟨u,hu,he⟩ := root.cover bounded (feasible O hm hl hh hc)
    (show (750:ℝ) ≤ O.sheets.width*10000 by linarith)
    (show O.sheets.width*10000 ≤ (1060:ℝ) by linarith) verified
  rw [leaves] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he
end
end Kuramoto.Middle.M6Edge23
'''
(out/'Geometry.lean').write_text(s)
