"""CERTIFIED propose the full H25 zone from its 86 concrete leaf exclusions."""
from pathlib import Path
s='import Kuramoto.Middle.H25Leaves\nimport Kuramoto.Middle.Primary\n'
s+='namespace Kuramoto.Middle.H25\nopen Mu0 Kuramoto.Near Kuramoto.Near.Poly\n'
s+='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s+='def Exclusion (b : Box) : Prop :=\n  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →\n    ∀ O : OrderedSheets s.θ, 0<O.sheets.width → b.Contains (Exterior.abc O) O.sheets.width → False\n'
s+='theorem item (i : Fin 86) : Exclusion (H25Geometry.boxes.getD i.val ⟨0,0,[]⟩) := by\n  fin_cases i\n'
s+=''.join(f'  · exact H25Leaves.C{i}.exclude\n' for i in range(86))
s+='theorem positive : H25Geometry.boxes.all (fun b => decide (0<b.lo)) = true := by decide +kernel\n'
s+='''theorem exclude {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (b : Box)
    (hb : b ∈ H25Geometry.boxes) (hc : b.Contains (Exterior.abc O) O.sheets.width) : False := by
  have hpos : 0<b.lo := of_decide_eq_true (List.all_eq_true.mp positive b hb)
  have hp : 0<O.sheets.width := by
    have h0 : (0:ℝ)<b.lo := by exact_mod_cast hpos
    linarith only [hc.1,h0]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  have hidx : i.val<86 := by simpa only [H25Geometry.count] using i.isLt
  have he : H25Geometry.boxes.getD i.val ⟨0,0,[]⟩=b := by
    exact (List.getD_eq_get H25Geometry.boxes ⟨0,0,[]⟩ i).trans hi
  have e := item ⟨i.val,hidx⟩ V s hd O hp
  rw [he] at e
  exact e hc

theorem eliminated {j : Fin 4} {cells : List Box}
    (hsub : ∀ b ∈ cells, b ∈ H25Geometry.allBoxes) : Middle.Eliminated j cells := by
  intro V _ _ s hd O hm b hb hc
  by_cases he : b.vs=[]
  · simpa [he,hull] using hc.2.2
  · have hf : (!b.vs.isEmpty)=true := by
      cases hv : b.vs with
      | nil => exact False.elim (he hv)
      | cons p ps => rfl
    exact exclude hd O b (List.mem_filter.mpr ⟨hsub b hb,hf⟩) hc

theorem residual : Middle.PackH25.Residual := by
  constructor
'''
for r in [0,1,2,3,4,7,8,9,10,11]:
 s+='  · apply eliminated\n    intro b hb\n    simp only [H25Geometry.allBoxes,List.mem_append]\n    tauto\n'
s+='''theorem zone (j : Fin 4) (hj : j=1 ∨ j=2) :
    Zone j (101/10000) (63/2500) (27/100) (37/100) := by
  rcases hj with rfl|rfl
  · exact Middle.PackH25.reduce0_1 residual
  · exact Middle.PackH25.reduce0_2 residual

/-- A closed term for the exact H25_0 field of Primary.Remaining. -/
theorem H25_0 : ∀ j : Fin 4, j=1 ∨ j=2 →
    Zone j (101/10000) (63/2500) (27/100) (37/100) := zone
end Kuramoto.Middle.H25
'''
Path('lean/Kuramoto/Middle/H25.lean').write_text(s)
print('CERTIFIED emitted H25 full-root assembly proposal')
