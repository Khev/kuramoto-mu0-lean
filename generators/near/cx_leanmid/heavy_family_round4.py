"""Untrusted generic heavy-family proposals; all arithmetic remains Lean checked.
Run only after recording the selected family claim in the shared ledger.
"""
from emit_heavy_controls import *
from emit_grams import qstr
import re

def roots(key):
 result=[]
 p=Path(f'lean/Kuramoto/Near/Pack{key}.lean').read_text()
 for i in re.findall(r'^  r(\d+) :',p,re.M):
  r=f'{key}R{i}'
  s=Path(f'lean/Kuramoto/Near/{r}.lean').read_text()
  match=re.search(r'def Left : Prop := Eliminated (\d+) \(T.leaves ⟨(\d+),(\d+),vs⟩\)',s)
  assert match,r
  result.append((r,*map(int,match.groups())))
 return result

def geometry(key,C):
 rr=roots(key)
 s=f'import Kuramoto.Near.Pack{key}\nnamespace Kuramoto.Middle.{key}Geometry\nopen Kuramoto.Near.Poly\n'
 s+='def allBoxes : List Box :=\n'+' ++\n'.join(f'  (Kuramoto.Near.Middle.{r}.T.leaves ⟨{lo},{hi},Kuramoto.Near.Middle.{r}.vs⟩)' for r,j,lo,hi in rr)+'\n'
 s+='def boxes : List Box := allBoxes.filter (fun b => !b.vs.isEmpty)\n'
 s+=f'theorem count : boxes.length={len(C)} := by decide +kernel\nend Kuramoto.Middle.{key}Geometry\n'
 Path(f'lean/Kuramoto/Middle/{key}Geometry.lean').write_text(s)

def matches(key,idx,cell):
 V,j,L,H,tree=cell;theta,W=rat(tree[0]),tree[1]
 TT=[heavyrow(key,j,H,tuple(sorted(w.items()))) for w in W]
 _,D=QM(len(V)*200,7,[x for t in TT for x in t]).numer_denom()
 _,S=QM([[*x,h*h,1,f0(x,j)+theta*(x[0]-x[3])-theta**2/2] for x in V for h in (L,H)]).transpose().numer_denom()
 aliases=json.load(open('field-aliases.json'))[key]
 ts=[];fs=set()
 for row in W:
  terms=[]
  for k,wt in sorted(row.items()):
   f,p,s,t,th=decode(key,k);assert th is None
   fn=aliases[f];fs.add(fn)
   terms.append(f'⟨HeavyPrice.source Fields.{fn}.packet,'+('true' if s<0 else 'false')+f',{t},'+('true' if k.startswith('#') else 'false')+f',{wt}⟩')
  ts.append('['+','.join(terms)+']')
 out=Path(f'lean/Kuramoto/Middle/{key}Data');out.mkdir(exist_ok=True)
 ns=f'{key}Data.C{idx}';tab=f'HeavyControls.{key}C{idx}.table'
 s=f'import Kuramoto.Middle.HeavyControls.{key}C{idx}\nimport Kuramoto.Middle.{key}Geometry\nimport Kuramoto.Middle.HeavySemantic\n'
 s+=''.join(f'import Kuramoto.Middle.Fields.{f}\n' for f in sorted(fs))
 s+=f'namespace Kuramoto.Middle.{ns}\nopen HeavyRecipe Kuramoto.Near.Poly\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 lo=int(L*10000);hi=int(H*10000);assert L*10000==lo and H*10000==hi
 s+=f'def box : Box := ⟨{lo},{hi},({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).vs⟩\n'
 s+=f'theorem count : box.vs.length={len(V)} := by decide +kernel\n'
 for i,t in enumerate(ts):
  s+=f'def terms{i} : List Term := {t}\n'
  s+=f'theorem safe{i} : HeavyPrice.termsSafe {j} terms{i}=true := by decide +kernel\n'
  s+=f'theorem match{i} : HeavyPrice.checkMatch {tab} {i} {D} {qstr(H)} terms{i}=true := by decide +kernel\n'
 s+='def rows : List (List Term) := ['+','.join(f'terms{i}' for i in range(len(V)))+']\n'
 s+='def recipes (i : Fin box.vs.length) := rows.getD i.val []\n'
 s+=f'theorem table_moments : HeavySemantic.checkMoments {qstr(theta)} {tab} {S} {j} box=true := by decide +kernel\n'
 s+=f'theorem matched : ∀ i, HeavyPrice.checkMatch {tab} i.val {D} {qstr(H)} (recipes i)=true := by\n  intro i\n  fin_cases i\n'+''.join(f'  · exact match{i}\n' for i in range(len(V)))
 s+=f'theorem safe : ∀ i, HeavyPrice.termsSafe {j} (recipes i)=true := by\n  intro i\n  fin_cases i\n'+''.join(f'  · exact safe{i}\n' for i in range(len(V)))
 s+=f'end Kuramoto.Middle.{ns}\n';(out/f'C{idx}.lean').write_text(s)
 # Source safeties and actual leaf exclusions are intentionally separate.
 leaf=Path(f'lean/Kuramoto/Middle/{key}Leaves');leaf.mkdir(exist_ok=True)
 s=f'import Kuramoto.Middle.{key}Data.C{idx}\n'+''.join(f'import Kuramoto.Middle.{key}Source.{tag}\n' for tag in sorted(fs))
 s+=f'namespace Kuramoto.Middle.{key}Leaves.C{idx}\nopen {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 for i,row in enumerate(W):
  kk=sorted(row)
  s+=f'theorem sources{i} : ∀ a∈terms{i}, HeavySource.SourceSafe a.src := by\n  intro a ha\n'
  s+=f'  simp only [terms{i},List.mem_cons,List.not_mem_nil,or_false] at ha\n  rcases ha with '+' | '.join(['rfl']*len(kk))+'\n'
  for k in kk:s+=f'  · exact {key}Sources.safe{aliases[decode(key,k)[0]]}\n'
 s+='theorem sources : ∀ i, ∀ a∈recipes i, HeavySource.SourceSafe a.src := by\n  intro i\n  fin_cases i\n'+''.join(f'  · exact sources{i}\n' for i in range(len(V)))
 s+=f'theorem width_containment : box.lo≤({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).lo ∧ ({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).hi≤box.hi := by decide +kernel\n'
 s+='theorem exclude (V : Type) [Fintype V] [Nonempty V] (s : Kuramoto.Far.St V)\n    (hd : Mu0.DegreeGE s Kuramoto.Near.m) (O : Mu0.OrderedSheets s.θ)\n'
 s+=f'    (hp : 0<O.sheets.width) (hb : ({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width) : False := by\n'
 s+=f'  have hl : (box.lo:ℝ)≤({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).lo := by exact_mod_cast width_containment.1\n'
 s+=f'  have hh : (({key}Geometry.boxes.getD {idx} ⟨0,0,[]⟩).hi:ℝ)≤box.hi := by exact_mod_cast width_containment.2\n'
 s+='  have hc : box.Contains (Kuramoto.Near.Exterior.abc O) O.sheets.width := ⟨hl.trans hb.1,hb.2.1.trans hh,hb.2.2⟩\n'
 s+=f'  exact HeavySemantic.cell_exclude {qstr(theta)} {tab} HeavyControls.{key}C{idx}.checked {D} {S} (by decide) {j} (by decide) box {qstr(H)}\n'
 s+='    (by norm_num) (by norm_num [box]) recipes matched table_moments safe sources hd O hp hc\n'
 s+=f'end Kuramoto.Middle.{key}Leaves.C{idx}\n';(leaf/f'C{idx}.lean').write_text(s)

def main(key):
 assert key in ['H31','H38','CAPS']
 C=[cell for cell in heavy(key) if cell[0]]
 import emit_heavy_controls as controls
 original_heavy=controls.heavy
 controls.heavy=lambda tag: iter(C) if tag==key else original_heavy(tag)
 geometry(key,C)
 emit(key)
 for i,c in enumerate(C):matches(key,i,c)
 for part in ['Data','Leaves']:
  Path(f'lean/Kuramoto/Middle/{key}{part}.lean').write_text(''.join(f'import Kuramoto.Middle.{key}{part}.C{i}\n' for i in range(len(C))))
 print('CERTIFIED heavy proposals',key,len(C),flush=True)
if __name__=='__main__':
 main(sys.argv[1])
