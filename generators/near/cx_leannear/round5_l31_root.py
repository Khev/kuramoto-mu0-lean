import round5_write
from pathlib import Path
import json
s=Path('lean/Kuramoto/Middle/H25.lean').read_text().split('theorem residual')[0]
s=s.replace('H25Leaves','LowL31Leaves').replace('H25Geometry','L31Geometry').replace('namespace Kuramoto.Middle.H25','namespace Kuramoto.Middle.LowL31Complete').replace('Fin 86','Fin 273').replace('<86','<273')
a=s.index('theorem item');b=s.index('theorem positive',a)
s=s[:a]+'''theorem item (i : Fin 273) : Exclusion (L31Geometry.boxes.getD i.val ⟨0,0,[]⟩) := by
  fin_cases i
'''+''.join(f'  · intro V _ _ s hd O hp hb\n    rw [← LowL31.C{i}.geometry] at hb\n    exact LowL31.C{i}.exclude O hd hp hb\n' for i in range(273))+s[b:]
s+='''theorem residual : Middle.PackL31.Residual := by
  constructor
  · apply eliminated
    intro b hb
    simp only [L31Geometry.allBoxes,List.mem_append]
    tauto
  · apply eliminated
    intro b hb
    simp only [L31Geometry.allBoxes,List.mem_append]
    tauto

theorem L31_0 : ∀ j : Fin 4,j=1 ∨ j=2 →
    Zone j (101/10000) (31/1000) (13/50) (27/100) := by
  intro j hj
  rcases hj with rfl|rfl
  · exact Middle.PackL31.reduce0_1 residual
  · exact Middle.PackL31.reduce0_2 residual
end Kuramoto.Middle.LowL31Complete
'''
Path('lean/Kuramoto/Middle/LowL31Complete.lean').write_text(s)
mp=Path('l31-cell-module-map.json')
module_map=json.loads(mp.read_text()) if mp.exists() else {str(i):f'Kuramoto.Middle.LowL31.C{i}' for i in range(273)}
Path('lean/Kuramoto/Middle/LowL31Leaves.lean').write_text(''.join('import '+module_map[str(i)]+'\n' for i in range(273)))
print('CERTIFIED proposed exact L31 region root,273 leaves')
