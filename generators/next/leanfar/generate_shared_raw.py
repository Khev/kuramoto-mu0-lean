"""CERTIFIED untrusted exact-literal deduplication proposal; Lean validates every new raw check."""
from pathlib import Path
import json,re,hashlib,collections
import farpaths;H=farpaths.WORK;R=H/'lean';S=farpaths.SRC or R;F=S/'LeanFar/Frozen'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def digest(s):return hashlib.sha256(s.encode()).hexdigest()
def records(ID):
    D=F/ID;cp=D/'CoordinateData.lean';cs=cp.read_text()
    table=re.search(r'^def rawTable.*$',cs,re.M)[0];th=digest(table)
    for p in sorted(D.glob('PhysicalGramBatch*.lean')):
        s=p.read_text();recipes=dict(re.findall(r'^def (gram\d+)Recipe : PhysicalGram := (.*)$',s,re.M));data=dict(re.findall(r'^def (gram\d+)Data : List \(List ReadRow\) := (.*)$',s,re.M))
        raw=dict(re.findall(r'^def (gram\d+)Raw : FrozenGram rawTable box :=\n(  .*)$',s,re.M))
        assert recipes.keys()==data.keys()==raw.keys(),p
        for g in recipes:
            if any(t in recipes[g] for t in ['.lower ','.upper ','.point ','.vertexWeight ']):continue
            n=int(re.search(r'FrozenGram.of_cached_reader rawTable box (\d+) ',raw[g])[1])
            assert 'Frozen.' not in raw[g],('unexpected cross-model raw proof',p,g)
            k=digest(table+'\n'+str(n)+'\n'+recipes[g]+'\n'+data[g])
            yield k,dict(model=ID,gram=g,module='LeanFar.Frozen.'+ID+'.'+p.stem,path=str(Path('lean')/p.relative_to(S)),source_sha256=sha(p),table_sha256=th,dimension=n,recipe=recipes[g],data=data[g],raw_body=raw[g])
anchors={}
for ID in ['PB11C00S00','B05L00']:
    for k,z in records(ID):anchors.setdefault(k,z)
table_anchors={};cache_rows=[]
for ID in ['B00L00','B05L00','B10L00','PB11C00S00']:
    p=F/ID/'CoordinateData.lean';table=re.search(r'^def rawTable.*$',p.read_text(),re.M)[0]
    table_anchors[digest(table)]=ID
    if ID in ['B00L00','B10L00']:
        m='LeanFar.Frozen.'+ID+'.TransportCache';p=F/ID/'TransportCache.lean';s=p.read_text()
        cache_rows.append(dict(module=m,imports=re.findall(r'^import\s+(\S+)',s,re.M),sha256=sha(p),bytes=p.stat().st_size,raw_classes=0))
    else:assert farpaths.FRESH or (R/'.lake/build/lib/lean/LeanFar/Frozen'/ID/'TransportCache.olean').exists(),ID
classes={};uses=collections.Counter();inputs={}
for D in sorted(F.iterdir()):
    if not D.is_dir() or not re.fullmatch(r'(?:B\d+L\d+|PB\d+C\d+S\d+)',D.name):continue
    for k,z in records(D.name):
        classes.setdefault(k,z);uses[k]+=1;inputs[z['path']]=z['source_sha256']
assert all(z['table_sha256'] in table_anchors for z in classes.values())
mapping={};new_by_table=collections.defaultdict(list)
for k,z in sorted(classes.items()):
    if k in anchors:
        a=anchors[k];prefix='Kuramoto.Mu0.LeanFar.Frozen.'+a['model'];g=a['gram']
        mapping[k]=dict(kind='accepted-anchor',recipe_ref=prefix+'.'+g+'Recipe',data_ref=prefix+'.'+g+'Data',raw_ref=prefix+'.'+g+'Raw',import_module=a['module'],table_sha256=z['table_sha256'],dimension=z['dimension'],uses=uses[k])
    else:new_by_table[z['table_sha256']].append((k,z))
module_rows=cache_rows[:];counter=0;new_roots=[]
for th,items in sorted(new_by_table.items()):
    ID=table_anchors[th]
    for start in range(0,len(items),8):
        module=f'LeanFar.SharedRaw.Batch{counter:03d}';ns='Kuramoto.Mu0.'+module;counter+=1
        imports=['LeanFar.CachedPackets','LeanFar.Frozen.'+ID+'.TransportCache']
        block=items[start:start+8]
        if any('ExteriorForms.' in z['raw_body'] for _,z in block):imports+=['LeanFar.ExteriorLiterals']
        s=''.join('import '+i+'\n' for i in imports)
        s+='\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option autoImplicit false\nnamespace '+ns+'\nopen _root_.LeanFar LeanBench LeanBench.Sound\n'
        s+=f'abbrev rawTable : List RawCoord := Frozen.{ID}.rawTable\nabbrev cachedRawLookup : Nat → Option RawCoord := Frozen.{ID}.cachedRawLookup\ntheorem raw_eq_cache : (fun i => rawTable[i]?) = cachedRawLookup := Frozen.{ID}.raw_eq_cache\ndef box : MomentBox := fun _ => (0,0)\n'
        for local,(k,z) in enumerate(block):
            g=f'g{local:02d}';old=z['gram'];body=re.sub(r'\b'+re.escape(old)+r'(Recipe|Data)\b',lambda m:g+m[1],z['raw_body'])
            s+=f'def {g}Recipe : PhysicalGram := '+z['recipe']+'\n'
            s+=f'def {g}Data : List (List ReadRow) := '+z['data']+'\n'
            s+=f'def {g}Raw : FrozenGram rawTable box :=\n'+body+'\n#print axioms '+g+'Raw\n'
            mapping[k]=dict(kind='new-shared-check',recipe_ref=ns+'.'+g+'Recipe',data_ref=ns+'.'+g+'Data',raw_ref=ns+'.'+g+'Raw',import_module=module,table_sha256=th,dimension=z['dimension'],uses=uses[k],frozen_source=dict(path=z['path'],sha256=z['source_sha256'],gram=old),recipe_literal_sha256=digest(z['recipe']),data_literal_sha256=digest(z['data']))
            new_roots.append(ns+'.'+g+'Raw')
        s+='end '+ns+'\n';p=R/(module.replace('.','/')+'.lean');p.parent.mkdir(exist_ok=True)
        if p.exists():assert p.read_text()==s,('refuse changed shared proposal',p)
        else:p.write_text(s)
        module_rows.append(dict(module=module,imports=imports,sha256=sha(p),bytes=p.stat().st_size,raw_classes=len(block)))
imports=sorted(set([z['import_module'] for z in mapping.values()]))+['LeanFar.RawGramReuse']
module='LeanFar.SharedRaw.All';s=''.join('import '+i+'\n' for i in imports)
s+='\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace Kuramoto.Mu0.LeanFar.SharedRaw\n'
s+='def entries : List (Σ table : List RawCoord, Σ box : MomentBox, FrozenGram table box) := [\n'
s+=',\n'.join('  ⟨_,_, '+mapping[k]['raw_ref']+'⟩' for k in sorted(mapping))+'\n]\n#print axioms entries\nend Kuramoto.Mu0.LeanFar.SharedRaw\n'
p=R/'LeanFar/SharedRaw/All.lean'
if p.exists():assert p.read_text()==s
else:p.write_text(s)
module_rows.append(dict(module=module,imports=imports,sha256=sha(p),bytes=p.stat().st_size,raw_classes=0))
M=dict(label='CERTIFIED',scope='unaccepted shared box-independent raw check proposals; no production edits',raw_classes=len(mapping),new_raw_classes=len(new_roots),accepted_anchor_classes=len(mapping)-len(new_roots),uses=sum(uses.values()),modules=module_rows)
(H/'results/shared-raw-manifest.json').write_text(json.dumps(M,indent=2)+'\n')
P=dict(label='CERTIFIED',scope='untrusted exact-literal mapping; adoption still requires build/replay/audits and source pin checks',source_inputs=inputs,table_anchors=table_anchors,classes=mapping,public_root='Kuramoto.Mu0.LeanFar.SharedRaw.entries',production_sources_unchanged=True)
(H/'results/shared-raw-plan.json').write_text(json.dumps(P,indent=2)+'\n')
imps='#[{module := `LeanFar.SharedRaw.All}] {} 0'
if not (R/'AuditHighLifts.lean').exists():raise SystemExit(0)  # release: audit-driver templates are not shipped
s=(R/'AuditHighLifts.lean').read_text();s=re.sub(r'#\[.*\] \{\} 0',imps,s);(R/'AuditSharedRaw.lean').write_text(s)
roots=['Kuramoto.Mu0.LeanFar.SharedRaw.entries','Kuramoto.Mu0.LeanFar.FrozenGram.of_reused_check']
s=(R/'ReplayHighLifts.lean').read_text();s=re.sub(r'#\[.*\] \{\} 0',imps,s);s=re.sub(r'    if \[ .* \].contains n then','    if [ '+', '.join('`'+n for n in roots)+' ].contains n then',s);s=s.replace('checked == 84','checked == 2').replace('Expected84 public lift/target checks','Expected2 shared-raw bundle/helper roots');(R/'ReplaySharedRaw.lean').write_text(s)
print(json.dumps({k:v for k,v in M.items() if k!='modules'},indent=2));print('CERTIFIED modules',len(module_rows),'source_bytes',sum(r['bytes'] for r in module_rows))
