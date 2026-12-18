from pathlib import Path
import os
s='import Kuramoto.Middle.ClosedLow\nimport Kuramoto.Middle.W14Geometry\n'+''.join(f'import Kuramoto.Middle.W14Polygons.C{i}\n' for i in range(16,38))
s+='''namespace Kuramoto.Middle.W14Complete
open Mu0 Kuramoto.Near Kuramoto.Near.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lateAll : List Box :=
  (Kuramoto.Near.Middle.W14R2.T.leaves ⟨750,1060,Kuramoto.Near.Middle.W14R2.vs⟩) ++
  (Kuramoto.Near.Middle.W14R3.T.leaves ⟨750,1060,Kuramoto.Near.Middle.W14R3.vs⟩)
def lateBoxes : List Box := lateAll.filter (fun b => !b.vs.isEmpty)
theorem count : lateBoxes.length=22 := by decide +kernel

def Exclusion (b : Box) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, b.Contains (Exterior.abc O) O.sheets.width → False

theorem item (i : Fin 22) : Exclusion (lateBoxes.getD i.val ⟨0,0,[]⟩) := by
  fin_cases i
'''
s+=''.join(f'  · exact W14Polygons.C{i}.exclude\n' for i in range(16,38))
s+='''
theorem exclude {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (b : Box)
    (hb : b ∈ lateBoxes) (hc : b.Contains (Exterior.abc O) O.sheets.width) : False := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  have hn : i.val<22 := by simpa only [count] using i.isLt
  have he : lateBoxes.getD i.val ⟨0,0,[]⟩=b := (List.getD_eq_get _ _ i).trans hi
  have hh := item ⟨i.val,hn⟩ V s hd O
  rw [he] at hh
  exact hh hc

theorem eliminated {j : Fin 4} {cells : List Box}
    (hsub : ∀ b ∈ cells, b ∈ lateAll) : Near.Middle.Eliminated j cells := by
  intro V _ _ s hd O _ b hb hc
  by_cases he : b.vs=[]
  · simpa [he,hull] using hc.2.2
  · have hf : (!b.vs.isEmpty)=true := by
      cases hv : b.vs with
      | nil => exact False.elim (he hv)
      | cons p ps => rfl
    exact exclude hd O b (List.mem_filter.mpr ⟨hsub b hb,hf⟩) hc

theorem left2 : Near.Middle.W14R2.Left := by
  apply eliminated
  intro b hb
  simp only [lateAll,List.mem_append]
  exact Or.inl hb

theorem left3 : Near.Middle.W14R3.Left := by
  apply eliminated
  intro b hb
  simp only [lateAll,List.mem_append]
  exact Or.inr hb

theorem W14_0 : Zone 1 (1/20) (3/40) (1/4) (26189/100000) := ClosedLow.W14_0

theorem W14_2 : Zone 2 (1/20) (3/40) (1/4) (26189/100000) := ClosedLow.W14_2

theorem W14_1 : Zone 1 (3/40) (53/500) (1/4) (26267/100000) := by
  apply (Near.Middle.W14R2.zone left2).weaken <;> norm_num

theorem W14_3 : Zone 2 (3/40) (53/500) (1/4) (26267/100000) := by
  apply (Near.Middle.W14R3.zone left3).weaken <;> norm_num

theorem M6_0_of_U106
    (h : Zone 1 (3/40) (53/500) (26267/100000) (299/1000)) :
    Zone 1 (3/40) (53/500) (26189/100000) (299/1000) := by
  refine Zone.mass (b:=26267/100000) ?_ h
  exact W14_1.weaken (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem M6_1_of_U106
    (h : Zone 2 (3/40) (53/500) (26267/100000) (57/200)) :
    Zone 2 (3/40) (53/500) (26189/100000) (57/200) := by
  refine Zone.mass (b:=26267/100000) ?_ h
  exact W14_3.weaken (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Kuramoto.Middle.W14Complete
'''
p=Path(os.environ.get('W14_GENERATED_ROOT','lean/Kuramoto/Middle'))/'W14Complete.lean'
if not p.exists() or p.read_text()!=s:p.write_text(s)
