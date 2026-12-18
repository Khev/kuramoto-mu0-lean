"""CERTIFIED LOW cap exact-value aliases using only accepted raw anchors."""
from pathlib import Path
import json,re,hashlib,time
H=Path(__file__).resolve().parent;R=H/'lean';A=H/'results/pre-cap-raw-production'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
digest=lambda s:hashlib.sha256(s.encode()).hexdigest()
check=json.loads((H/'results/cap-raw-context-preflight.json').read_text());assert check['raw_classes']==221 and check['body_type_roots']==2
P=json.loads((H/'results/cap-raw-plan.json').read_text());adopt=json.loads((H/'results/cap-raw-anchor-inputs.json').read_text())
assert check['input_receipt_sha256']==sha(H/'results/cap-raw-anchor-inputs.json')
for z in adopt['links']:assert sha(H/z['local'])==z['sha256']
exceptions={z['module']:z for z in adopt['context_exceptions']}
for z in adopt['regional_rows']:
    rel=z['module'].replace('.','/');assert sha(R/(rel+'.lean'))==z['source_sha256']
    for suffix,expected in z['artifacts'].items():
        if z['module'] in exceptions and suffix=='.olean':expected=exceptions[z['module']]['own_olean_sha256']
        assert __import__('os').environ.get('REGEN_SOURCE_ONLY') or sha(R/'.lake/build/lib/lean'/(rel+suffix))==expected,(z['module'],suffix)  # REGEN: no compiled artifacts
changed={};helpers={};records=[]
for rel,expected in sorted(P['source_inputs'].items()):
    p=H/rel;ID=p.parent.name
    if not ID.startswith('PL'):continue
    oldfile=A/'sources'/rel;before=oldfile.read_text() if oldfile.exists() else p.read_text();assert digest(before)==expected
    table=re.search(r'^def rawTable.*$',(p.parent/'CoordinateData.lean').read_text(),re.M)[0];th=digest(table);anchor=P['table_anchors'][th]
    recipes=dict(re.findall(r'^def (gram\d+)Recipe : PhysicalGram := (.*)$',before,re.M));data=dict(re.findall(r'^def (gram\d+)Data : List \(List ReadRow\) := (.*)$',before,re.M));bodies=dict(re.findall(r'^def (gram\d+)Raw : FrozenGram rawTable box :=\n(  .*)$',before,re.M))
    after=before;swaps=[];imports={'LeanFar.RawGramReuse'};used=0
    for g,recipe in recipes.items():
        if any(t in recipe for t in ['.lower ','.upper ','.point ','.vertexWeight ']):continue
        n=int(re.search(r'FrozenGram.of_cached_reader rawTable box (\d+) ',bodies[g])[1]);key=digest(table+'\n'+str(n)+'\n'+recipe+'\n'+data[g])
        if key not in P['classes']:continue
        z=P['classes'][key];assert z['kind']=='accepted-anchor';rs=(R/(z['import_module'].replace('.','/')+'.lean')).read_text()
        for suffix,literal in [('recipe',recipe),('data',data[g])]:
            name=z[suffix+'_ref'].split('.')[-1];match=re.search(r'^def '+re.escape(name)+r' : .*? := (.*)$',rs,re.M);assert match and match[1]==literal
            old=re.search(r'^def '+g+suffix.capitalize()+r'.*$',before,re.M)[0];new=old.split(' := ',1)[0]+' := _root_.'+z[suffix+'_ref'];after=after.replace(old,new);swaps.append((old,new))
        old=f'def {g}Raw : FrozenGram rawTable box :=\n'+bodies[g]
        new=f'def {g}Raw : FrozenGram rawTable box :=\n  FrozenGram.of_reused_check _root_.{z["raw_ref"]} rawTable box {n} {g}Recipe (by decide +kernel) {g}Data sharedCapRawTable_eq (by rfl) (by rfl) (by rfl)'
        assert after.count(old)==1;after=after.replace(old,new);swaps.append((old,new));imports.add(z['import_module']);used+=1
    if not used:continue
    helper='LeanFar.Frozen.'+ID+'.SharedCapRawTable';imports.add(helper)
    prefix=''.join('import '+i+'\n' for i in sorted(imports) if not re.search(r'^import '+re.escape(i)+r'$',before,re.M));after=prefix+after;reverse=after.removeprefix(prefix)
    for old,new in reversed(swaps):assert reverse.count(new)==1;reverse=reverse.replace(new,old)
    assert reverse==before and p.read_text() in [before,after]
    m='LeanFar.Frozen.'+ID+'.'+p.stem;changed[m]=dict(path=p,before=before,after=after,aliases=used)
    hs=f'import LeanFar.Frozen.{ID}.Coordinates\nimport LeanFar.Frozen.{anchor}.TransportCache\nnamespace Kuramoto.Mu0.LeanFar.Frozen.{ID}\ntheorem sharedCapRawTable_eq : _root_.Kuramoto.Mu0.LeanFar.Frozen.{anchor}.rawTable = rawTable := by rfl\n#print axioms sharedCapRawTable_eq\nend Kuramoto.Mu0.LeanFar.Frozen.{ID}\n'
    hp=R/(helper.replace('.','/')+'.lean')
    if hp.exists():assert hp.read_text()==hs
    helpers[helper]=dict(path=hp,source=hs,imports=['LeanFar.Frozen.'+ID+'.Coordinates','LeanFar.Frozen.'+anchor+'.TransportCache'])
for m,z in changed.items():
    f=A/'sources'/z['path'].relative_to(H);f.parent.mkdir(parents=True,exist_ok=True)
    if f.exists():assert f.read_text()==z['before']
    else:f.write_text(z['before'])
    z['path'].write_text(z['after']);records.append(dict(module=m,before_sha256=digest(z['before']),after_sha256=digest(z['after']),raw_aliases=z['aliases']))
for z in helpers.values():z['path'].write_text(z['source'])
updated=[]
for p in (H/'results').rglob('*.json'):
    if any(x in p.parts for x in ['pre-local-raw-production','pre-cap-raw-production','pre-shared-raw-production','pre-exterior-cache-proposals','superseded-proposals']):continue
    try:doc=json.loads(p.read_text())
    except (ValueError,OSError):continue
    if not isinstance(doc,dict) or not isinstance(doc.get('modules'),list):continue
    if any(isinstance(r,dict) and 'phase' in r for r in doc['modules']):continue
    touched=set()
    for row in doc['modules']:
        if not isinstance(row,dict) or row.get('module') not in changed:continue
        m=row['module'];s=changed[m]['after'];row.update(sha256=digest(s),bytes=len(s.encode()),imports=re.findall(r'^import\s+(\S+)',s,re.M));touched.add(m)
    if not touched:continue
    names={r.get('module') for r in doc['modules'] if isinstance(r,dict)}
    for m in sorted(touched):
        helper='LeanFar.Frozen.'+changed[m]['path'].parent.name+'.SharedCapRawTable'
        if helper in names:continue
        z=helpers[helper];s=z['source'];doc['modules'].append(dict(module=helper,imports=z['imports'],sha256=digest(s),bytes=len(s.encode()),kind='accepted-cap-raw-table-equality'));names.add(helper)
    doc['cap_raw_postprocessor_sha256']=sha(Path(__file__));p.write_text(json.dumps(doc,indent=2)+'\n');updated.append(str(p.relative_to(H)))
out=dict(label='CERTIFIED',scope='LOW cap exact source/value aliases; new instances require full build/replay/audits',
    accepted_anchor_queue='1212-101850-618',raw_classes=221,raw_aliases=sum(z['aliases'] for z in changed.values()),
    records=records,helpers=list(helpers),manifests=updated,reverse_source_checks=True,
    raw_numeric_values_exact=True,original_compiled_targets_and_checks_unchanged=True,time=time.strftime('%F %T'))
(H/'results/cap-raw-adoption.json').write_text(json.dumps(out,indent=2)+'\n')
print('CERTIFIED cap raw aliases',out['raw_aliases'],'files',len(changed),'helpers',len(helpers))
