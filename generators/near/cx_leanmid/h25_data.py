"""CERTIFIED untrusted H25 coefficient, moment, geometry and layout proposals."""
from emit_heavy_controls import *
from emit_grams import qstr
aliases=json.loads(Path('field-aliases.json').read_text())['H25']
out=Path('lean/Kuramoto/Middle/H25Data');out.mkdir(exist_ok=True)

def write_split(s,idx):
 marker='def box : Kuramoto.Near.Poly.Box :='
 prefix,rest=s.split(marker,1)
 wrapper,tail=rest.split('theorem scale_pos :',1)
 scale=tail.split('\n',1)[0]
 end=f'end Kuramoto.Middle.H25Data.C{idx}\n'
 (out/f'C{idx}Core.lean').write_text(prefix+'theorem scale_pos :'+scale+'\n'+end)
 body=f'import Kuramoto.Middle.H25Data.C{idx}Core\nnamespace Kuramoto.Middle.H25Data.C{idx}\nopen H25Recipe\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 body+=marker+wrapper+end
 (out/f'C{idx}.lean').write_text(body)

def sources():
 for name in sorted(set(aliases.values()),key=lambda s:int(s[1:])):
  s=f'import Kuramoto.Middle.Fields.{name}\nimport Kuramoto.Middle.H25Recipe\n'
  s+=f'namespace Kuramoto.Middle.H25Data.{name}\nopen H25Recipe\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
  s+=f'def src : Source := HeavyPrice.source Fields.{name}.packet\n'
  s+='theorem layout : HeavyChart.layoutCheck src.pieces = true := by decide +kernel\n'
  s+=f'theorem zero_fee : Fields.{name}.packet.fee = 0 := by decide +kernel\n'
  s+=f'end Kuramoto.Middle.H25Data.{name}\n'
  (out/f'{name}.lean').write_text(s)

def geometry():
 roots=[0,1,2,3,4,7,8,9,10,11]
 s='import Kuramoto.Near.PackH25\nimport Kuramoto.Middle.HeavyGeometryCover\nnamespace Kuramoto.Middle.H25Geometry\nopen Kuramoto.Near.Poly\n'
 s+='def allBoxes : List Box :=\n'+ ' ++\n'.join(f'  (Kuramoto.Near.Middle.H25R{i}.T.leaves ⟨101,252,Kuramoto.Near.Middle.H25R{i}.vs⟩)' for i in roots)+'\n'
 s+='def boxes : List Box := allBoxes.filter (fun b => !b.vs.isEmpty)\ntheorem count : boxes.length=86 := by decide +kernel\nend Kuramoto.Middle.H25Geometry\n'
 Path('lean/Kuramoto/Middle/H25Geometry.lean').write_text(s)

def emit(idx):
 V,j,L,H,W=list(heavy('H25'))[idx]
 assert L==0
 TT=[heavyrow('H25',j,H,tuple(sorted(w.items()))) for w in W]
 _,D=QM(len(V)*200,7,[x for t in TT for x in t]).numer_denom()
 _,scale=QM([[*x,h*h,1,f0(x,j)] for x in V for h in (L,H)]).transpose().numer_denom()
 terms=[];used=set()
 for row in W:
  tt=[]
  for key,wt in sorted(row.items()):
   if key.startswith('@'):
    ingredient='.aux '+qstr(rat(key[1:]))
   else:
    f,p,sgn,t,th=decode('H25',key);assert th is None
    name=aliases[f];used.add(name)
    ingredient=f'.base {name}.src {t} '+('true' if sgn<0 else 'false')
   tt.append('⟨'+ingredient+','+str(wt)+'⟩')
  terms.append('['+','.join(tt)+']')
 s=f'import Kuramoto.Middle.HeavyControls.H25C{idx}\nimport Kuramoto.Middle.H25Geometry\nimport Kuramoto.Middle.H25Semantic\n'+''.join(f'import Kuramoto.Middle.H25Data.{name}\n' for name in sorted(used))
 s+=f'namespace Kuramoto.Middle.H25Data.C{idx}\nopen H25Recipe\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 vs='['+','.join('['+','.join(qstr(x) for x in v)+']' for v in V)+']'
 tab=f'HeavyControls.H25C{idx}.table'
 s+=f'def data : HeavyMoments.Data := ⟨{vs},{j},{qstr(L)},{qstr(H)},0,{scale}⟩\n'
 s+=f'theorem moments : HeavyMoments.check {tab} data = true := by decide +kernel\n'
 s+=f'theorem geometry : HeavyMoments.coversGeometry data (H25Geometry.boxes.getD {idx} ⟨0,0,[]⟩) = true := by decide +kernel\n'
 for i,ts in enumerate(terms):
  s+=f'def terms{i} : List Term := {ts}\n'
  s+=f'theorem safe{i} : checkSafe terms{i} = true := by decide +kernel\n'
  s+=f'theorem match{i} : checkMatch {tab} {i} {D} terms{i} {j} {qstr(H)} = true := by decide +kernel\n'
 s+=f'def rows : List (List Term) := ['+','.join(f'terms{i}' for i in range(len(terms)))+']\n'
 s+=f'def box : Kuramoto.Near.Poly.Box := ⟨0,252,(H25Geometry.boxes.getD {idx} ⟨0,0,[]⟩).vs⟩\n'
 s+=f'theorem box_count : box.vs.length={len(V)} := by decide +kernel\n'
 s+=f'theorem table_moments : H25Semantic.checkMoments {tab} {scale} {j} box = true := by decide +kernel\n'
 s+='def recipes (i : Fin box.vs.length) : List Term := rows.getD i.val []\n'
 s+=f'theorem matched : ∀ i, checkMatch {tab} i.val {D} (recipes i) {j} {qstr(H)} = true := by\n  intro i\n  fin_cases i\n'
 s+=''.join(f'  · exact match{i}\n' for i in range(len(V)))
 s+='theorem safe : ∀ i, checkSafe (recipes i) = true := by\n  intro i\n  fin_cases i\n'
 s+=''.join(f'  · exact safe{i}\n' for i in range(len(V)))
 s+=f'theorem scale_pos : (0:ℤ) < {D} := by decide +kernel\n'
 s+=f'end Kuramoto.Middle.H25Data.C{idx}\n'
 write_split(s,idx)
 print('CERTIFIED H25 semantic proposals',idx,len(V),len(used),flush=True)

if __name__=='__main__':
 sources();geometry()
 for idx in map(int,sys.argv[1:] or range(86)):emit(idx)
 Path('lean/Kuramoto/Middle/H25Matches.lean').write_text(''.join(f'import Kuramoto.Middle.H25Data.C{i}\n' for i in range(86)))
