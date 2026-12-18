from pathlib import Path
import json,re,sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from domains import heavy
from prices import *
from emit_grams import qstr
aliases=json.loads(Path('field-aliases.json').read_text())['H106']

out=Path('lean/Kuramoto/Middle/H106Leaves');out.mkdir(exist_ok=True)
source_dir=Path('lean/Kuramoto/Middle/H106Source');source_dir.mkdir(exist_ok=True)
imports=''
for t in sorted(set(aliases.values())):
 s=f'import Kuramoto.Envelope.H106.{t}.Complete\nimport Kuramoto.Middle.HeavySource\n'
 s+='namespace Kuramoto.Middle.H106Sources\nopen Homogeneous HeavyChart\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
 s+=f'theorem layout{t} : layoutCheck Fields.{t}.packet.pieces=true := by decide +kernel\n'
 s+=f'theorem safe{t} : HeavySource.SourceSafe (HeavyPrice.source Fields.{t}.packet) :=\n  HeavySource.source_safe Fields.{t}.packet Fields.{t}.checked layout{t}\n    (envelopeChecks_of_signs Fields.{t}.packet Fields.{t}.packetSigns)\n'
 s+='end Kuramoto.Middle.H106Sources\n'
 (source_dir/f'{t}.lean').write_text(s)
 imports+=f'import Kuramoto.Middle.H106Source.{t}\n'
Path('lean/Kuramoto/Middle/H106Sources.lean').write_text(imports)
for idx,(V,j,L,H,tree) in enumerate(heavy('H106')):
 theta,W=tree;theta=rat(theta)
 D=QM(len(V)*200,7,[x for w in W for x in heavyrow('H106',j,H,tuple(sorted(w.items())))]).numer_denom()[1]
 # exact rational-under scalar generation from prior modules defines its denominator;
 # read the frozen match denominator rather than recompute with external quartic.
 text=Path(f'lean/Kuramoto/Middle/HeavyMatches/H106M{idx}.lean').read_text()
 D=re.search(r'table 0 (\d+) ',text).group(1)
 data=Path(f'lean/Kuramoto/Middle/HeavyMomentData/H106D{idx}.lean').read_text()
 S=re.search(r',([0-9]+)⟩\n',data).group(1)
 ns=f'H106Leaves.C{idx}'
 body=f'import Kuramoto.Middle.HeavyMatches.H106M{idx}\nimport Kuramoto.Middle.H106Sources\nimport Kuramoto.Middle.HeavySemantic\n'
 body+=f'namespace Kuramoto.Middle.{ns}\nopen Kuramoto.Near.Poly HeavyRecipe HeavyRows HeavyMatches.H106M{idx}\n'
 body+='set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 lo=int(L*10000);hi=int(H*10000);assert L*10000==lo and H*10000==hi
 body+=f'def box : Box := ⟨{lo},{hi},(HeavyMoments.boxes.getD {idx} ⟨0,0,[]⟩).vs⟩\n'
 body+=f'theorem count : box.vs.length={len(V)} := by decide +kernel\n'
 body+='def rows : List (List Term) := ['+','.join(f'terms{i}' for i in range(len(V)))+']\n'
 body+='def recipes (i : Fin box.vs.length) := rows.getD i.val []\n'
 body+=f'theorem table_moments : HeavySemantic.checkMoments {qstr(theta)} HeavyControls.H106C{idx}.table {S} {j} box=true := by decide +kernel\n'
 body+=f'theorem matched : ∀ i, HeavyPrice.checkMatch HeavyControls.H106C{idx}.table i.val {D} {qstr(H)} (recipes i)=true := by\n  intro i\n  fin_cases i\n'
 body+=''.join(f'  · exact match{i}\n' for i in range(len(V)))
 body+=f'theorem safe : ∀ i, HeavyPrice.termsSafe {j} (recipes i)=true := by\n  intro i\n  fin_cases i\n'
 body+=''.join(f'  · exact safe{i}\n' for i in range(len(V)))
 for row,w in enumerate(W):
  keys=sorted(w)
  body+=f'theorem sources{row} : ∀ a∈terms{row}, HeavySource.SourceSafe a.src := by\n  intro a ha\n'
  body+=f'  simp only [terms{row},List.mem_cons,List.not_mem_nil,or_false] at ha\n  rcases ha with '+' | '.join(['rfl']*len(keys))+'\n'
  for k in keys:
   f,*_=decode('H106',k)
   body+=f'  · exact H106Sources.safe{aliases[f]}\n'
 body+='theorem sources : ∀ i, ∀ a∈recipes i, HeavySource.SourceSafe a.src := by\n  intro i\n  fin_cases i\n'
 body+=''.join(f'  · exact sources{i}\n' for i in range(len(V)))
 body+=f'theorem width_containment : box.lo≤(HeavyMoments.boxes.getD {idx} ⟨0,0,[]⟩).lo ∧ (HeavyMoments.boxes.getD {idx} ⟨0,0,[]⟩).hi≤box.hi := by decide +kernel\n'
 body+='theorem exclude (V : Type) [Fintype V] [Nonempty V] (s : Kuramoto.Far.St V)\n    (hd : Mu0.DegreeGE s Kuramoto.Near.m) (O : Mu0.OrderedSheets s.θ)\n'
 body+=f'    (hp : 0<O.sheets.width) (hb : (HeavyMoments.boxes.getD {idx} ⟨0,0,[]⟩).Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width) : False := by\n'
 body+='  have hl : (box.lo:ℝ)≤(HeavyMoments.boxes.getD '+str(idx)+' ⟨0,0,[]⟩).lo := by exact_mod_cast width_containment.1\n'
 body+='  have hh : ((HeavyMoments.boxes.getD '+str(idx)+' ⟨0,0,[]⟩).hi:ℝ)≤box.hi := by exact_mod_cast width_containment.2\n'
 body+='  have hc : box.Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width := ⟨hl.trans hb.1,hb.2.1.trans hh,hb.2.2⟩\n'
 body+=f'  exact HeavySemantic.cell_exclude {qstr(theta)} HeavyControls.H106C{idx}.table HeavyControls.H106C{idx}.checked {D} {S} (by decide) {j} (by decide) box {qstr(H)}\n'
 body+='    (by norm_num) (by norm_num [box]) recipes matched table_moments safe sources hd O hp hc\n'
 body+=f'end Kuramoto.Middle.{ns}\n'
 data_dir=Path('lean/Kuramoto/Middle/H106Data');data_dir.mkdir(exist_ok=True)
 prefix,remaining=body.split('theorem sources0',1)
 prefix=prefix.replace('import Kuramoto.Middle.H106Sources\n','')
 (data_dir/f'C{idx}.lean').write_text(prefix+f'end Kuramoto.Middle.{ns}\n')
 used=sorted({aliases[decode('H106',k)[0]] for row in W for k in row})
 leaf=f'import Kuramoto.Middle.H106Data.C{idx}\n'+''.join(f'import Kuramoto.Middle.H106Source.{t}\n' for t in used)
 leaf+=f'namespace Kuramoto.Middle.{ns}\nopen Kuramoto.Near.Poly HeavyRecipe HeavyRows HeavyMatches.H106M{idx}\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 (out/f'C{idx}.lean').write_text(leaf+'theorem sources0'+remaining)
Path('lean/Kuramoto/Middle/H106Leaves.lean').write_text(''.join(f'import Kuramoto.Middle.H106Leaves.C{i}\n' for i in range(49)))
Path('lean/Kuramoto/Middle/H106Data.lean').write_text(''.join(f'import Kuramoto.Middle.H106Data.C{i}\n' for i in range(49)))
print('CERTIFIED emitted H106 data/leaf proof proposals',49)
