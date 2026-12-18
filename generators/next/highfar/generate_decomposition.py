"""CERTIFIED untrusted structural adapter; every binding is checked by Lean.
No raw-row positivity or physical lift is asserted by generation.
"""
from pathlib import Path
import farpaths
import json,pickle,sys,hashlib,os
BATCH_SIZE=int(os.environ.get('DECOMP_BATCH_SIZE','16'))
assert BATCH_SIZE>0
ID=sys.argv[1] if len(sys.argv)>1 else 'B04L00'
M=json.loads((Path('results')/ID/'generation.json').read_text());D=pickle.loads((Path('results')/ID/'prepared.pkl').read_bytes())
NS=M['namespace'];OUT=Path('lean')/NS.replace('.','/');OUT.mkdir(exist_ok=True)
header='set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
manifest=[]
def emit(name,imports,body):
 s=''.join('import '+i+'\n' for i in dict.fromkeys(imports))+'\n'+header+'namespace '+NS+'.Semantic\nopen LeanBench LeanBench.Sound LeanFar\n'+body+'\nend '+NS+'.Semantic\n'
 p=OUT/(name+'.lean');p.write_text(s);manifest.append(dict(module=NS+'.'+name,imports=list(dict.fromkeys(imports)),kind='decomposition',sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode())))
parts=[x for x in M['modules'] if x['kind']=='part-data'];origin={(g,i):x['module'] for x in parts for g,i in x['rows']}
batch_imports=[]; batch_body='';batch_groups=[];batches=[]
for g,z in enumerate(D['groups']):
 n=len(z['ids']);p=f'G{g:03d}'
 hs='['+','.join(f'{p}H{i}' for i in range(n))+']'
 fs='['+','.join(f'({i},{p}U{i})' for i in range(n))+']'
 rs='['+','.join('('+p+'U'+str(i)+',['+','.join(p+'U'+str(j) for j in range(i,n))+'],'+p+'H'+str(i)+')' for i in range(n))+']'
 body=f'noncomputable def {p}Kernel (i j : Nat) : Lin :=\n  if i ≤ j then ({hs}.getD i []).getD (j-i) []\n  else ({hs}.getD j []).getD (i-j) []\n'
 body+=f'noncomputable def {p}Features : List (Nat × List Int) := {fs}\n'
 body+=f'noncomputable def {p}Rows : List Row := {rs}\n'
 body+=f'theorem {p}binding : {p}Rows = groupRows {p}Kernel {p}Features := by rfl\n'
 body+=f'theorem {p}nonneg (v : Nat → ℝ) (h : Kuramoto.Far.PSDk (kernelValue v {p}Kernel)) :\n    0 ≤ rowsValue v {p}Rows := by\n  rw [{p}binding,groupRows_value]\n  exact groupedKernel_nonneg v {p}Kernel h {p}Features\n'
 batch_body+=body
 batch_imports.extend(origin[g,i] for i in range(n))
 batch_groups.append(p)
 if len(batch_groups)==BATCH_SIZE or g+1==len(D['groups']):
  bn=f'DecompBatch{len(batches):03d}';bp=f'Batch{len(batches):03d}'
  batch_body+=f'noncomputable def {bp}Groups : List (Kernel × List (Nat × List Int)) := ['+','.join(f'({q}Kernel,{q}Features)' for q in batch_groups)+']\n'
  batch_body+=f'noncomputable def {bp}Rows : List Row := ['+','.join(q+'Rows' for q in batch_groups)+'].flatten\n'
  batch_body+=f'theorem {bp}binding : ({bp}Groups.flatMap fun g => groupRows g.1 g.2) = {bp}Rows := by\n'
  batch_body+='  simp only ['+','.join([bp+'Groups','List.flatMap_cons','List.flatMap_nil',*['← '+q+'binding' for q in batch_groups]])+']\n  rfl\n'
  emit(bn,['LeanFar.FiniteModel',*batch_imports],batch_body)
  batches.append((bn,bp))
  batch_imports=[];batch_body='';batch_groups=[]

# All chunk/group joins are identities over the original shared U/H definitions.
scalars=[r['module'].split('.')[-1] for r in M['modules'] if r['kind']=='scalar']
equations=[r['module'].split('.')[-1] for r in M['modules'] if r['kind']=='equation']
pnames=[r['module'].split('.')[-1].removesuffix('Data') for r in parts]
body='noncomputable def packet : GroupedPacket where\n'
body+='  groups := ['+','.join(bp+'Groups' for bn,bp in batches)+'].flatten\n'
body+='  scalarPieces := ['+','.join(n+'Forms' for n in scalars)+']\n'
body+='  equationPieces := ['+','.join(n+'Forms' for n in equations)+']\n'
body+='noncomputable def chunkRows : List (List Row) := ['+','.join(n+'Rows' for n in pnames)+']\n'
body+='noncomputable def batchRows : List (List Row) := ['+','.join(bp+'Rows' for bn,bp in batches)+']\n'
body+='theorem chunkBinding : chunkRows.flatten = batchRows.flatten := by rfl\n'
body+='theorem packetBinding : (packet.groups.flatMap fun g => groupRows g.1 g.2) = batchRows.flatten := by\n'
body+='  simp only [packet,List.flatten_cons,List.flatten_nil,List.flatMap_append,List.flatMap_nil,'+','.join(bp+'binding' for bn,bp in batches)+']\n  rfl\n'
groot=M['gram_root'][:-1]+'Value';sroot=M['scalar_root'][:-1]+'Value'
gmerges=[r['module'].split('.')[-1]+'Value' for r in M['modules'] if r['kind']=='merge' and r['module'].split('.')[-1].startswith('GramMerge')]
smerges=[r['module'].split('.')[-1]+'Value' for r in M['modules'] if r['kind']=='merge' and r['module'].split('.')[-1].startswith('ScalarMerge')]
body+=f'theorem gramDecomposition (v : Nat → ℝ) : Arithmetic.{groot} v = packet.gramValue v := by\n'
body+='  unfold '+ ' '.join('Arithmetic.'+n for n in [*reversed(gmerges),*[n+'Value' for n in pnames]])+'\n'
body+='  rw [GroupedPacket.gramValue,packetBinding,← chunkBinding,rowsValue_flatten]\n'
body+='  simp only [chunkRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]\n  ring\n'
body+=f'theorem scalarDecomposition (v : Nat → ℝ) : Arithmetic.{sroot} v = packet.scalarValue v+packet.equationValue v := by\n'
body+='  unfold '+ ' '.join('Arithmetic.'+n for n in [*reversed(smerges),*[n+'Value' for n in scalars+equations]])+'\n'
body+='  simp only [GroupedPacket.scalarValue,GroupedPacket.equationValue,packet,formsValue_flatten,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]\n  ring\n'
body+='theorem scalarWeights : ∀ fs ∈ packet.scalarPieces, nonnegative (fs.map Prod.fst) = true := by\n'
body+='  intro fs hf\n  change fs ∈ ['+','.join(n+'Forms' for n in scalars)+'] at hf\n'
body+='  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf\n'
body+='  rcases hf with '+ ' | '.join('rfl' for _ in scalars)+'\n'
for n in scalars:body+='  · exact '+n+'nonnegative\n'
body+='theorem packetIdentity (v : Nat → ℝ) : ev v [('+str(D['expected'])+',2)] =\n'
body+='    ('+str(D['E'])+':ℝ)*packet.gramValue v+packet.scalarValue v+packet.equationValue v := by\n'
body+='  rw [Arithmetic.compiledIdentity]\n  unfold Arithmetic.compiledValue\n  rw [gramDecomposition,scalarDecomposition]\n  ring\n'
body+='theorem model_infeasible : ¬ ∃ v, Feasible packet.finiteModel.toModel v := by\n'
body+='  exact packet.infeasible '+str(D['E'])+' ('+str(D['expected'])+') (le_of_lt scalesPositive.2.1) strictNegative scalarWeights packetIdentity\n'
body+='#print axioms model_infeasible\n'
emit('Semantic',[NS+'.Adapter',*[NS+'.'+bn for bn,bp in batches]],body)
(Path('results')/ID/'decomposition-manifest.json').write_text(json.dumps({'label':'CERTIFIED','modules':manifest},indent=2)+'\n')
print('CERTIFIED: generated',len(manifest),'structural adapters; compilation pending')
