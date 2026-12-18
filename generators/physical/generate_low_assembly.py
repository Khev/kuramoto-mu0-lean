"""CERTIFIED closed LOW/band/Far assembly proposals, awaiting all actual physical instances."""
from pathlib import Path
import json,hashlib,re
from fractions import Fraction as Q
from physical_recipe_export import rat
H=Path(__file__).resolve().parent;P=H.parent.parent/'cx_leanfar2/low';bands=json.loads((P/'results/selection.json').read_text())['bands'];rows=[]
def emit(module,imports,body,namespace='Kuramoto.Mu0.LeanFar.LowConcrete'):
 s=''.join('import '+i+'\n' for i in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace '+namespace+'\nopen _root_.LeanFar\n'+body+'\nend '+namespace+'\n';p=H/'lean'/(module.replace('.','/')+'.lean');p.parent.mkdir(exist_ok=True,parents=True);p.write_text(s);rows.append(dict(module=module,imports=imports,sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),kind='unconditional-LOW-assembly'))
for b,band in enumerate(bands):
 imports=[f'LeanFar.Low.B{b:02d}',f'LeanFar.LowFrozenCaps.B{b:02d}.Program'];body='';src=(H/'lean'/f'LeanFar/Low/B{b:02d}.lean').read_text();ks=sorted(set(map(int,re.findall(r'if k = (\d+)',src))))
 for leaf in band['leaves']:
  ID=leaf['id'];F='Low'+ID;imports.append('LeanFar.Frozen.'+F+'.PhysicalLift');body+=f'theorem {ID}_box_eq : Frozen.{F}.box = Low.{ID}Box := by\n  funext k\n'
  for k in ks:body+=f'  by_cases h{k} : k = {k}\n  · subst k; norm_num [Frozen.{F}.box,Low.{ID}Box]\n'
  body+=f'  simp [Frozen.{F}.box,Low.{ID}Box,'+','.join('h'+str(k) for k in ks)+']\n'
  body+=f'noncomputable def {ID}Lift : PhysicalLift Low.{ID}Box LowFar.{ID}.Semantic.packet.finiteModel.toModel := by\n  rw [← {ID}_box_eq]\n  exact Frozen.{F}.lift\n'
 body+=f'theorem B{b:02d}_exclusion {{V : Type}} [Fintype V] [Nonempty V] (s : Far.St V)\n    (hd : DegreeGE s (6929/10000:ℝ)) (hlo : {rat(Q(band["band"][0])).replace(":ℚ",":ℝ")} ≤ D4 s.θ)\n    (hhi : D4 s.θ ≤ {rat(Q(band["band"][1])).replace(":ℚ",":ℝ")}) : False :=\n  Low.B{b:02d}_exclude LowFrozenCaps.B{b:02d}.program '+ ' '.join(l['id']+'Lift' for l in band['leaves'])+' s hd hlo hhi\n'
 emit(f'LeanFar.LowConcrete.B{b:02d}',imports,body)
body='noncomputable def certificates : Low.Certificates where\n'
for b,band in enumerate(bands):
 body+=f'  capsB{b:02d} := LowFrozenCaps.B{b:02d}.program\n'
 for l in band['leaves']:body+=f'  lift{l["id"]} := {l["id"]}Lift\n'
body+='\ntheorem low_exclusion : Low.LowExclusion := Low.low_of_certificates certificates\n#print axioms certificates\n#print axioms low_exclusion\n'
emit('LeanFar.LowConcrete.All',['LeanFar.Low.All',*[f'LeanFar.LowConcrete.B{b:02d}' for b in range(5)]],body)
(H/'results/low-assembly-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='closed proposals; no band claim before all typed instances accepted',modules=rows),indent=2)+'\n');print('CERTIFIED generated',len(rows),'LOW/Far assembly modules')
