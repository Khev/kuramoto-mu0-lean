"""CERTIFIED untrusted concrete HIGH assembly; no assumptions for missing instances."""
from pathlib import Path
import json,hashlib,re
from fractions import Fraction as Q
from physical_recipe_export import rat
import farpaths;H=farpaths.WORK;P=farpaths.WORK;bands=json.loads((P/'results/selection.json').read_text())['bands'];rows=[]
def emit(module,imports,body):
 s=''.join('import '+i+'\n' for i in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace Kuramoto.Mu0.LeanFar.HighConcrete\nopen _root_.LeanFar\n'+body+'\nend Kuramoto.Mu0.LeanFar.HighConcrete\n';p=H/'lean'/(module.replace('.','/')+'.lean');p.parent.mkdir(exist_ok=True,parents=True);p.write_text(s);rows.append(dict(module=module,imports=imports,sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),kind='unconditional-HIGH-assembly'))
for b,band in enumerate(bands):
 imports=[f'LeanFar.High.B{b:02d}',f'LeanFar.FrozenCaps.B{b:02d}.Program'];body='';ks=sorted(set(map(int,re.findall(r'if k = (\d+)',(H/'lean'/f'LeanFar/High/B{b:02d}.lean').read_text()))))
 for leaf in band['leaves']:
  ID=leaf['id'];imports.append('LeanFar.Frozen.'+ID+'.PhysicalLift')
  body+=f'theorem {ID}_box_eq : Frozen.{ID}.box = High.{ID}Box := by\n  funext k\n'
  for k in ks:body+=f'  by_cases h{k} : k = {k}\n  · subst k; norm_num [Frozen.{ID}.box,High.{ID}Box]\n'
  body+=f'  simp [Frozen.{ID}.box,High.{ID}Box,'+','.join('h'+str(k) for k in ks)+']\n'
  body+=f'noncomputable def {ID}Lift : PhysicalLift High.{ID}Box HighFar.{ID}.Semantic.packet.finiteModel.toModel := by\n  rw [← {ID}_box_eq]\n  exact Frozen.{ID}.lift\n'
 body+=f'theorem B{b:02d}_exclusion {{V : Type}} [Fintype V] [Nonempty V] (s : Far.St V)\n    (hd : DegreeGE s (6929/10000:ℝ)) (hlo : {rat(Q(band["band"][0])).replace(":ℚ",":ℝ")} ≤ D4 s.θ)\n    (hhi : D4 s.θ ≤ {rat(Q(band["band"][1])).replace(":ℚ",":ℝ")}) : False :=\n  High.B{b:02d}_exclude FrozenCaps.B{b:02d}.program '+ ' '.join(l['id']+'Lift' for l in band['leaves'])+' s hd hlo hhi\n'
 emit(f'LeanFar.HighConcrete.B{b:02d}',imports,body)
body='noncomputable def certificates : High.Certificates where\n'
for b,band in enumerate(bands):
 body+=f'  capsB{b:02d} := FrozenCaps.B{b:02d}.program\n'
 for l in band['leaves']:body+=f'  lift{l["id"]} := {l["id"]}Lift\n'
body+='\ntheorem high_exclusion : High.HighExclusion := High.high_of_certificates certificates\n#print axioms certificates\n#print axioms high_exclusion\n'
emit('LeanFar.HighConcrete.All',['LeanFar.High.All',*[f'LeanFar.HighConcrete.B{b:02d}' for b in range(12)]],body)
(H/'results/high-assembly-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='closed source proposals; no HIGH claim before all instances checked',modules=rows),indent=2)+'\n');print('CERTIFIED generated',len(rows),'HIGH assembly modules')
