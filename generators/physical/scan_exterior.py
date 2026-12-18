"""CERTIFIED identify exact LOW independent-form recipes without changing sources."""
from pathlib import Path
import re,json,hashlib,ast
from physical_recipe_export import exterior_gram
H=Path(__file__).resolve().parent
S=H.parent.parent/'cx_leanfar/next'
shared=H/'results/exterior-shared-registry.json'
registry=shared if shared.exists() else S/'results/exterior-cache-registry.json'
known=json.loads(registry.read_text())['entries']
entries=dict(known);occurrences=[];missing={}
paths=sorted((H/'lean/LeanFar/Frozen').glob('*/PhysicalGramBatch*.lean'))+sorted((H/'lean/LeanFar/Frozen').glob('*/PhysicalScalars*.lean'))
for p in paths:
    label=''
    for line in p.read_text().splitlines():
        if line.startswith('-- CERTIFIED frozen '):label=line.split(': ',1)[1]
        if not (re.match(r'def (?:gram|scalar)\d+Recipe :',line) and '.independent ' in line):continue
        m=re.search(r'phase exterior (\(.+\))$',label)
        if m:k,total,features=ast.literal_eval(m[1])
        else:
            m=re.search(r'TD Toeplitz det/(\(.+\))$',label);assert m,(p,label)
            indexes=ast.literal_eval(m[1]);k=len(indexes);features=[indexes]
        expression=exterior_gram(k,features).expr.removeprefix('.independent ')
        assert '.independent '+expression in line,(p,label)
        ID='K'+str(k)+'N'+str(len(features)).zfill(2)+'_'+hashlib.sha256(expression.encode()).hexdigest()[:16]
        if ID in known:
            assert known[ID]['expression']==expression
        else:
            missing[ID]=dict(id=ID,samples=k,features=features,expression=expression)
            entries[ID]=missing[ID]
        occurrences.append(dict(path=str(p.relative_to(H)),recipe=line.split()[1],cache=ID,label=label))
out=dict(label='CERTIFIED',scope='source recipe inventory only; missing cache modules must be proved before use',
         known_registry_sha256=hashlib.sha256(registry.read_bytes()).hexdigest(),
         entries=entries,occurrences=occurrences,missing=missing)
(H/'results/exterior-local-scan.json').write_text(json.dumps(out,indent=2)+'\n')
print('CERTIFIED local exterior inventory:',len(occurrences),'uses;',len(missing),'additional recipe families;',len(entries),'total families')
for ID,row in missing.items():print(ID,row['samples'],row['features'])
