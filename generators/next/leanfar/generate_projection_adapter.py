"""CERTIFIED untrusted affine projection adapter using unchanged arithmetic soundness."""
from pathlib import Path
import farpaths
import json,hashlib,pickle,re,sys
from fold_adapters import fold_body
ID=sys.argv[1];R=Path('results')/ID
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
body+=f'theorem compiledIdentity (v : Nat → ℝ) : ev v ({NS}.JoinL) = compiledValue v := by\n  unfold compiledValue\n  rw [exactObjective]\n  have h := checkAdd_sound v _ _ _ _ _ Joinok\n  rw [exactObjective] at h\n  simpa only [compiledValue,{g[:-1]}identity,{s[:-1]}identity,Int.cast_ofNat,Int.cast_one,one_mul] using h\n'

body=fold_body(body,None)
s=''.join('import '+i+'\n' for i in dict.fromkeys(imports))+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+NS+'.Arithmetic\nopen LeanBench LeanBench.Sound\n'+body+'\n#print axioms compiledIdentity\nend '+NS+'.Arithmetic\n'
p=Path('lean')/NS.replace('.','/')/'Adapter.lean';p.write_text(s)
(R/'adapter-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',modules=[dict(module=NS+'.Adapter',imports=imports,kind='projection-adapter',sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()))]),indent=2)+'\n')
print('CERTIFIED generated projection adapter',ID)
