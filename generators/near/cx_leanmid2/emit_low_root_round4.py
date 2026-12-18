from pathlib import Path
import json,sys
part=sys.argv[1];assert part in ['core1','core2','edge12'];j=2 if part=='core2' else 1
ns='M6Low'+part.capitalize();geo='M6'+part.capitalize()+'Geometry';n=len(json.load(open(f'm6-{part}-boxes-round4.json')))
head='namespace Kuramoto.Middle.'+ns+'\nopen Kuramoto.Near Mu0 Poly\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnoncomputable section\n'
s=''.join(f'import Kuramoto.Middle.{ns}.MergedC{i}\n' for i in range(n))+f'import Kuramoto.Middle.{geo}\n'+head
s+='''def Exclusion (b : Box) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, 0<O.sheets.width → b.Contains (Exterior.abc O) O.sheets.width → False
lemma exclude_nil : ∀ b∈([] : List Box),Exclusion b := by simp
lemma exclude_cons {b : Box} {bs : List Box} (h : Exclusion b)
    (t : ∀ c∈bs,Exclusion c) : ∀ c∈b::bs,Exclusion c := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact h
  · exact t c hc
'''
s+='def listed : List Box := ['+','.join(f'C{i}.box' for i in range(n))+']\n'
s+=f'theorem listed_eq : listed={geo}.boxes := rfl\n'
term='exclude_nil'
for i in reversed(range(n)):
 term=f'exclude_cons (show Exclusion C{i}.box from fun V _ _ s hd O hp hb => C{i}.exclude O hd hp hb) ('+term+')'
s+='theorem all_cells : ∀ b∈listed,Exclusion b := '+term+'\n'
lo='26189/100000' if part.startswith('core') else '265/1000';hi='57/200' if j==2 else '299/1000';domain='235/1000 ≤ X 2 ∧ 235/1000 ≤ X 3' if part.startswith('core') else 'X 2 ≤ 235/1000'
s+=f'''theorem fragment : M6.Part {j} ({lo}) ({hi}) (fun X => {domain}) := by
  intro V _ _ s hd O hm hw0 hw1 hl hh hc
  have hp : 0<O.sheets.width := by linarith
  obtain ⟨b,hb,hc⟩ := {geo}.cover O hm hl hh hc hw0 hw1
  rw [← listed_eq] at hb
  exact all_cells b hb V s hd O hp hc
end
end Kuramoto.Middle.{ns}
'''
Path(f'lean/Kuramoto/Middle/{ns}Complete.lean').write_text(s)
if part=='core2':
 Path('lean/Kuramoto/Middle/M6Zone2.lean').write_text(f'''import Kuramoto.Middle.{ns}Complete
import Kuramoto.Middle.M6Edge23Complete
namespace Kuramoto.Middle.Completed
open Kuramoto.Near Mu0
theorem M6_1 : Zone 2 (3/40) (53/500) (26189/100000) (57/200) :=
  M6Edge23.zone2_of_core2 {ns}.fragment
end Kuramoto.Middle.Completed
''')
print('CERTIFIED proposed full original fragment root',part,n)
