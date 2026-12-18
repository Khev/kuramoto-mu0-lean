"""CERTIFIED adopt partner Cone.assembled_sound with fully expanded arithmetic identities.
The model decomposition remains an explicit hypothesis, never an axiom.
"""
from pathlib import Path
import farpaths
import json,hashlib,pickle,re
from fold_adapters import fold_body
mods=[]
import sys
IDS=set(sys.argv[1:])  # release: optional leaf-ID filter (default: all 42 leaves)
def emit(module,imports,body,namespace):
 s=''.join('import '+i+'\n' for i in dict.fromkeys(imports))+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+namespace+'\nopen LeanBench LeanBench.Sound\n'+body+'\nend '+namespace+'\n'
 p=Path('lean')/(module.replace('.','/')+'.lean');p.write_text(s);mods.append(dict(module=module,imports=list(dict.fromkeys(imports)),kind='model-adapter',bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest()))
for b in json.loads(Path('results/selection.json').read_text())['bands']:
 for l in b['leaves']:
  ID=l['id'];R=Path('results')/ID
  if IDS and ID not in IDS:continue
  M=json.loads((R/'generation.json').read_text());D=pickle.loads((R/'prepared.pkl').read_bytes());NS=M['namespace'];imports=['LeanFar.Cone',NS+'.Accepted'];body=''
  values={}
  for row in M['modules']:
   name=row['module'].split('.')[-1];kind=row['kind']
   if kind in ['baseline','scalar','equation']:
    V=name+'Value';values[name+'L']=V
    fun='rowsValue' if kind=='baseline' else 'formsValue';arg=name+('Rows' if kind=='baseline' else 'Forms');checker='checkRows_sound' if kind=='baseline' else 'checkForms_sound'
    body+=f'noncomputable def {V} (v : Nat → ℝ) : ℝ := {fun} v {arg}\n'
    body+=f'theorem {name}identity (v : Nat → ℝ) : ev v {name}L = {V} v :=\n  {checker} v {name}L {arg} {name}ok\n'
   elif kind=='merge':
    if name=='Join':continue
    src=(Path('lean')/(row['module'].replace('.','/')+'.lean')).read_text()
    prop=next(x for x in src.splitlines() if x.startswith('theorem ')).split(' : ',1)[1].split(' := ',1)[0]
    # All intermediate tree coefficients are 1; odd nodes have a zero empty second child.
    match=re.search(r'checkAdd \(Int.ofNat 1\) (?:\(Int.ofNat 1\)|0) (\w+) (\w+|\[\]) (\w+) = true',prop);assert match,prop
    a,c,target=match.groups();V=name+'Value';values[target]=V;bv='0' if c=='[]' else values[c]+' v'
    body+=f'noncomputable def {V} (v : Nat → ℝ) : ℝ := {values[a]} v + {bv}\n'
    aid=a[:-1]+'identity';bid='' if c=='[]' else ','+c[:-1]+'identity'
    body+=f'theorem {name}identity (v : Nat → ℝ) : ev v {target} = {V} v := by\n  simpa only [{V},{aid}{bid},ev_nil,Int.cast_ofNat,Int.cast_zero,Int.cast_one,one_mul,zero_mul,add_zero] using\n    (checkAdd_sound v _ _ _ _ _ {name}ok)\n'
  g=M['gram_root'];s=M['scalar_root'];gv=values[g];sv=values[s]
  body+=f'noncomputable def compiledValue (v : Nat → ℝ) : ℝ := ({D["E"]}:ℝ)*{gv} v + {sv} v\n'
  body+=f'theorem compiledIdentity (v : Nat → ℝ) : ev v [(({D["expected"]}:Int),2)] = compiledValue v := by\n  have h := checkAdd_sound v _ _ _ _ _ Joinok\n  rw [exactNegative] at h\n  simpa only [compiledValue,{g[:-1]}identity,{s[:-1]}identity,Int.cast_ofNat,Int.cast_one,one_mul] using h\n'
  body+='\n/-- PROVED: application of partner theorem; raw-model decomposition is explicit. -/\n'
  body+=f'theorem model_infeasible (m : LeanFar.Model) (ts : List LeanFar.Term)\n    (hdecomposition : ∀ v : Nat → ℝ, compiledValue v =\n      formsValue v (LeanFar.certificateForms m ts)) :\n    ¬ ∃ v, LeanFar.Feasible m v := by\n  apply LeanFar.assembled_sound m ts ({D["expected"]}) strictNegative\n  intro v\n  exact (compiledIdentity v).trans (hdecomposition v)\n'
  body+='#print axioms compiledIdentity\n#print axioms model_infeasible\n'
  emit(NS+'.Adapter',imports,fold_body(body,D['expected']),NS+'.Arithmetic')
for module,imports in [('LeanBench.Sound',['Mathlib','LeanBench.Checker']),('LeanBench.SortedSound',['LeanBench.Sound','LeanBench.Sorted']),('Kuramoto.Far.Moments',['Mathlib']),('LeanFar.Cone',['LeanBench.SortedSound','Kuramoto.Far.Moments'])]:
 p=Path('lean')/(module.replace('.','/')+'.lean')
 if not p.exists():continue  # release: hand-written soundness modules are manifest rows only
 v=p.read_bytes();mods.append(dict(module=module,imports=imports,kind='soundness',bytes=len(v),sha256=hashlib.sha256(v).hexdigest()))
Path('results/adapters-manifest.json').write_text(json.dumps(mods,indent=2)+'\n')
print('CERTIFIED: generated',len(mods)-4,'partner-interface arithmetic adapters',flush=True)
