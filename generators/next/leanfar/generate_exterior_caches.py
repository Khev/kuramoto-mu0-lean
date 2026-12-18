"""CERTIFIED untrusted exact exterior syntax caches; every equality proved by Lean."""
from pathlib import Path
import re,json,hashlib,itertools,math,ast,sys
from fractions import Fraction as Q
from physical_recipe_export import exterior_gram,rat,rc,X,canon
import farpaths;H=farpaths.WORK;R=H/'lean';S=farpaths.SRC or R;entries={};occurrences=[];rows=[]
paths=sorted((S/'LeanFar/Frozen').glob('*/PhysicalGramBatch*.lean'))+sorted((S/'LeanFar/Frozen').glob('*/PhysicalScalars*.lean'))
for p in paths:
 label=''
 for line in p.read_text().splitlines():
  if line.startswith('-- CERTIFIED frozen '):label=line.split(': ',1)[1]
  if not (re.match(r'def (?:gram|scalar)\d+Recipe :',line) and '.independent ' in line):continue
  m=re.search(r'phase exterior (\(.+\))$',label)
  if m:k,total,fs=ast.literal_eval(m[1])
  else:
   m=re.search(r'TD Toeplitz det/(\(.+\))$',label);assert m,(p,label);I=ast.literal_eval(m[1]);k=len(I);fs=[I]
  a=exterior_gram(k,fs).expr.removeprefix('.independent ');assert '.independent '+a in line,(p,label)
  ID='K'+str(k)+'N'+str(len(fs)).zfill(2)+'_'+hashlib.sha256(a.encode()).hexdigest()[:16];entries.setdefault(ID,dict(id=ID,samples=k,features=fs,expression=a));occurrences.append(dict(path=str(Path('lean')/p.relative_to(S)),recipe=line.split()[1],cache=ID,label=label))

def exact_collapse(f):
 out=[]
 for z,c in reversed(f):
  at=next((i for i,(w,d) in enumerate(out) if canon(c)==canon(d)),None)
  if at is None:
   if z:out.append((z,c))
  else:
   w,d=out[at]
   if z+w:out[at]=(z+w,d)
   else:out.pop(at)
 return out

def emit(NS,name,imports,body):
 imports=list(dict.fromkeys(imports));N='Kuramoto.Mu0.'+NS;s=''.join('import '+x+'\n' for x in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace '+N+'\n'+body+'\nend '+N+'\n';p=R/NS.replace('.','/');p.mkdir(exist_ok=True,parents=True);f=p/(name+'.lean');f.write_text(s);rows.append(dict(module=NS+'.'+name,imports=imports,sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),kind='exact-exterior-form-cache'))

def form(a,b,k):
 perms=list(itertools.permutations(range(k)));sg=lambda p:(-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k));raw=[(Q(sg(p)*sg(q)),X(*[b[q[t]]-a[p[t]] for t in range(k)])) for p in perms for q in perms];return [(z/Q(math.factorial(k)),c) for z,c in exact_collapse(raw)]

def rf(f):return '['+','.join('('+rat(z)+','+rc(c)+')' for z,c in f)+']'
for ID,z in sorted(entries.items()):
 k=z['samples'];fs=z['features'];n=len(fs);NS='LeanFar.ExteriorForms.'+ID;z['module']=NS+'.Cache';z['lemma']='Kuramoto.Mu0.'+NS+'.form_eq_cache';z['dimension']=n
 body='def recipe : IndependentGram := '+z['expression']+'\n';body+='def forms : List (List RawForm) := ['+','.join('['+','.join(rf(form(a,b,k)) for b in fs)+']' for a in fs)+']\n';body+=f'def kernel : Nat → Nat → RawForm := boundedFormKernel {n} forms\n';emit(NS,'Data',['LeanFar.IndependentFormCache'],body)
 for i in range(n):emit(NS,f'Row{i:03d}',[NS+'.Data'],f'theorem row{i:03d} : ((List.range {n}).all fun j => decide (recipe.form {i} j = kernel {i} j)) = true := by decide +kernel\n')
 body=f'theorem cache_check : ((List.range {n}).all fun i => (List.range {n}).all fun j => decide (recipe.form i j = kernel i j)) = true := by\n  apply List.all_eq_true.mpr\n  intro i hi\n  change i ∈ ['+','.join(map(str,range(n)))+'] at hi\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi\n'
 body+='  rcases hi with '+' | '.join('rfl' for _ in range(n))+'\n'
 for i in range(n):body+=f'  · exact row{i:03d}\n'
 body+=f'theorem form_eq_cache : recipe.form = kernel :=\n  IndependentGram.form_eq_of_finite_cache recipe {n} forms (by decide +kernel) cache_check\n#print axioms form_eq_cache\n';emit(NS,'Cache',[NS+f'.Row{i:03d}' for i in range(n)],body)
helper=S/'LeanFar/IndependentFormCache.lean';s=helper.read_text();rows.insert(0,dict(module='LeanFar.IndependentFormCache',imports=['LeanFar.IndependentGrams'],sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),kind='exact-form-cache-helper'))
(H/'results/exterior-cache-registry.json').write_text(json.dumps(dict(label='CERTIFIED',scope='proposed exact syntax equalities, no acceptance until build/replay',entries=entries,occurrences=occurrences),indent=2)+'\n');(H/'results/exterior-cache-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='exact exterior caches; original recipes/checkers unchanged',modules=rows),indent=2)+'\n');print(len(entries),'unique exterior recipes;',len(occurrences),'uses;',len(rows),'modules',flush=True)
