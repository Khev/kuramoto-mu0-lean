"""CERTIFIED assemble concrete H25 leaf recipes and the two full zone proofs."""
from emit_heavy_controls import *
from emit_grams import qstr
aliases=json.loads(Path('field-aliases.json').read_text())['H25']
out=Path('lean/Kuramoto/Middle/H25Leaves');out.mkdir(exist_ok=True)
for idx,(V,j,L,H,W) in enumerate(heavy('H25')):
 body=f'import Kuramoto.Middle.H25Data.C{idx}\nimport Kuramoto.Middle.H25SourceSafe\n'
 body+=f'namespace Kuramoto.Middle.H25Leaves.C{idx}\nopen H25Recipe H25Data.C{idx}\n'
 body+='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
 for row,w in enumerate(W):
  keys=sorted(w)
  body+=f'theorem sources{row} : ∀ a ∈ terms{row}, ∀ src t r, a.ingredient = .base src t r → SourceSafe src := by\n'
  body+='  intro a ha src t r he\n'
  body+=f'  simp only [terms{row},List.mem_cons,List.not_mem_nil,or_false] at ha\n'
  body+='  rcases ha with '+' | '.join(['rfl']*len(keys))+'\n'
  for key in keys:
   if key.startswith('@'):body+='  · cases he\n'
   else:
    f,p,sgn,t,th=decode('H25',key)
    body+=f'  · cases he; exact H25Data.{aliases[f]}.safe\n'
 body+='theorem sources : ∀ i, ∀ a ∈ recipes i, ∀ src t r, a.ingredient=.base src t r → SourceSafe src := by\n'
 body+='  intro i\n  fin_cases i\n'
 body+=''.join(f'  · exact sources{i}\n' for i in range(len(V)))
 D=QM(len(V)*200,7,[x for w in W for x in heavyrow('H25',j,H,tuple(sorted(w.items())))]).numer_denom()[1]
 _,S=QM([[*x,h*h,1,f0(x,j)] for x in V for h in (L,H)]).transpose().numer_denom()
 body+='theorem exclude (V : Type) [Fintype V] [Nonempty V] (s : Kuramoto.Far.St V)\n'
 body+='    (hd : Mu0.DegreeGE s Kuramoto.Near.m) (O : Mu0.OrderedSheets s.θ)\n'
 body+=f'    (hp : 0<O.sheets.width) (hb : (H25Geometry.boxes.getD {idx} ⟨0,0,[]⟩).Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width) : False := by\n'
 body+=f'  have hh : (H25Geometry.boxes.getD {idx} ⟨0,0,[]⟩).hi=252 := by decide +kernel\n'
 body+='  have hc : box.Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width := by\n'
 body+='    refine ⟨?_,?_,hb.2.2⟩\n'
 body+='    · change (0:ℝ)≤O.sheets.width*10000; positivity\n'
 body+='    · change O.sheets.width*10000≤252\n      have hu := hb.2.1\n      rw [hh] at hu\n      norm_num at hu\n      exact hu\n'
 body+=f'  exact H25Semantic.cell_exclude HeavyControls.H25C{idx}.table HeavyControls.H25C{idx}.checked {D} {S} scale_pos {j} (by decide) box {qstr(H)}\n'
 body+='    (by norm_num) (by norm_num [box]) recipes matched table_moments safe sources hd O hp hc\n'
 body+=f'end Kuramoto.Middle.H25Leaves.C{idx}\n'
 (out/f'C{idx}.lean').write_text(body)
Path('lean/Kuramoto/Middle/H25Leaves.lean').write_text(''.join(f'import Kuramoto.Middle.H25Leaves.C{i}\n' for i in range(86)))
print('CERTIFIED generated H25 leaf assembly proposals',86)
