from pathlib import Path
s='import Kuramoto.Middle.H106Right\nimport Kuramoto.Middle.H106Leaves\nimport Kuramoto.Middle.Primary\nimport Kuramoto.Middle.H106Controls\n'
s+='namespace Kuramoto.Middle.H106\nopen Mu0 Kuramoto.Near Kuramoto.Near.Poly\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s+='def Exclusion (b : Box) : Prop :=\n  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →\n    ∀ O : OrderedSheets s.θ, 0<O.sheets.width → b.Contains (Exterior.abc O) O.sheets.width → False\n'
s+='theorem item (i : Fin 49) : Exclusion (HeavyMoments.boxes.getD i.val ⟨0,0,[]⟩) := by\n  fin_cases i\n'
s+=''.join(f'  · exact H106Leaves.C{i}.exclude\n' for i in range(49))
s+='theorem boxes_count : HeavyMoments.boxes.length=49 := by decide +kernel\n'
s+='theorem positive : HeavyMoments.boxes.all (fun b => decide (0<b.lo))=true := by decide +kernel\n'
s+='''theorem exclude {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (b : Box)
    (hb : b∈HeavyMoments.boxes) (hc : b.Contains (Exterior.abc O) O.sheets.width) : False := by
  have hpos : 0<b.lo := of_decide_eq_true (List.all_eq_true.mp positive b hb)
  have hp : 0<O.sheets.width := by
    have h0 : (0:ℝ)<b.lo := by exact_mod_cast hpos
    linarith only [hc.1,h0]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  have hidx : i.val<49 := by simpa only [boxes_count] using i.isLt
  have he : HeavyMoments.boxes.getD i.val ⟨0,0,[]⟩=b :=
    (List.getD_eq_get HeavyMoments.boxes ⟨0,0,[]⟩ i).trans hi
  have e := item ⟨i.val,hidx⟩ V s hd O hp
  rw [he] at e
  exact e hc

theorem eliminated {j : Fin 4} {cells : List Box}
    (hsub : ∀ b∈cells, b∈HeavyMoments.boxes) : Middle.Eliminated j cells := by
  intro V _ _ s hd O hm b hb hc
  exact exclude hd O b (hsub b hb) hc

theorem residual : Middle.PackH106.Residual := by
  constructor
'''
for i in range(8):
 s+='  · apply eliminated\n    intro b hb\n    simp only [HeavyMoments.boxes,List.mem_append]\n    tauto\n'
s+='''theorem H106_0 : Zone 1 (101/10000) (53/500) (8/25) (37/100) :=
  Middle.PackH106.reduce0_1 residual
theorem H106_1 : Zone 1 (63/2500) (53/500) (3/10) (8/25) :=
  Middle.PackH106.reduce1_1 residual
end Kuramoto.Middle.H106
'''
Path('lean/Kuramoto/Middle/H106.lean').write_text(s)
print('CERTIFIED emitted H106 three-zone root proof proposals')
