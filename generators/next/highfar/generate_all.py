from pathlib import Path
import farpaths
import json,hashlib
S=json.loads(Path('results/selection.json').read_text())['bands'];mods=[]
def emit(n,imports,body):
 s=''.join('import '+i+'\n' for i in imports)+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace HighFar\n'+body+'\nend HighFar\n';p=Path('lean/HighFar')/(n+'.lean');p.write_text(s);mods.append(dict(module='HighFar.'+n,kind='aggregate',imports=imports,bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest()))
ids=[l['id'] for b in S for l in b['leaves']]
im=['HighFar.'+x+'.Adapter' for x in ids]+['HighFar.Cover.'+f'B{i:02d}' for i in range(12)]+['HighFar.Cover.Bands']
b='noncomputable def AllArithmeticAccepted : Prop :=\n  '+' ∧\n  '.join(x+'.Accepted' for x in ids)+'\ntheorem allArithmeticAccepted : AllArithmeticAccepted :=\n  ⟨'+','.join(x+'.accepted' for x in ids)+'⟩\n#print axioms allArithmeticAccepted\n'
emit('All',im,b)
Path('results/all-manifest.json').write_text(json.dumps(mods,indent=2)+'\n')
