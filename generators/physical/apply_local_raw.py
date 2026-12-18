"""CERTIFIED exact-value raw aliases for unbuilt LOW modules; no core type changes."""
from pathlib import Path
import json,re,hashlib,sys,time,os,fcntl
H=Path(__file__).resolve().parent;R=H/'lean';O=H/'results/production'
digest=lambda s:hashlib.sha256(s.encode()).hexdigest()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
dry='--dry-run' in sys.argv
only=set(x for x in sys.argv[1:] if x!='--dry-run');assert all(x.startswith('LowB') for x in only)
if only and not dry:
    from seed_ahead_gate import wait_for_seed
    for ID in sorted(only):wait_for_seed(H,ID)
if not dry and os.environ.get('PHYSICAL_SOURCE_LOCK_HELD')!='1':
    source_lock=(H/'results/physical-source-generation.lock').open('a')
    fcntl.flock(source_lock,fcntl.LOCK_EX)
if not only and not dry:
    Q=Path(os.environ.get('QUEUE_DIR','queue'));job='1212-115333-183'
    q=json.loads((Q/'done'/(job+'.json')).read_text());assert q['rc']==1
    assert not (Q/'running'/(job+'.json')).exists()
    checkpoint=json.loads((O/'checkpoint.json').read_text());assert checkpoint['drained'] and checkpoint['completed']>=997
elif only:assert (H/'results/local-raw-adoption.json').exists()
P=json.loads((H/'results/local-raw-plan.json').read_text())
prototype=json.loads((H/'results/raw-reuse-probe.json').read_text());assert prototype['queue_wait_output']=='0' and prototype['roots']==10
for m,z in P['source_inputs'].items():assert sha(R/(m.replace('.','/')+'.lean'))==z['source_sha256']
adopt=json.loads((H/'results/raw-helper-adoption.json').read_text())
REGEN=os.environ.get('REGEN_SOURCE_ONLY')  # REGEN: source-only regeneration, no compiled artifacts/build receipts exist
for z in adopt['links']:assert (REGEN and z['local'].endswith('.olean')) or sha(H/z['local'])==z['sha256']
REGEN_RECORDS=json.loads(Path(os.environ['REGEN_LOCAL_RAW_RECORDS']).read_text())['records'] if REGEN and os.environ.get('REGEN_LOCAL_RAW_RECORDS') else []
REGEN_ALLOWED={r['module'] for r in REGEN_RECORDS};REGEN_LEAVES={r['module'].split('.')[2] for r in REGEN_RECORDS}
A=H/'results/pre-local-raw-production';changed={};helpers={};records=[];kept=0
def built(m,p):
    if REGEN:
        # Emulates the original build-state test: table-anchor (seed) leaves were built before
        # their raw plan existed, and in the initial batch application only the recorded modules changed.
        leaf=m.split('.')[2]
        return leaf==P['table_anchors'].get(digest(re.search(r'^def rawTable.*$',(R/'LeanFar/Frozen'/leaf/'CoordinateData.lean').read_text(),re.M)[0])) or (leaf in REGEN_LEAVES and m not in REGEN_ALLOWED)
    rp=O/('build-'+m+'.json');obj=R/'.lake/build/lib/lean'/(m.replace('.','/')+'.olean')
    if not rp.exists() or not obj.exists():return False
    z=json.loads(rp.read_text())
    return z['rc']==0 and z['source_sha256']==sha(p) and z['olean_sha256']==sha(obj)
for d in sorted((R/'LeanFar/Frozen').iterdir()):
    if not d.is_dir() or not d.name.startswith('LowB') or (only and d.name not in only):continue
    split_manifest=H/'results'/d.name/'physical-lift-manifest.json'
    split_doc=json.loads(split_manifest.read_text()) if split_manifest.exists() else {}
    if split_doc.get('round6_split'):
        marker=split_doc['round6_split']
        decision=H/'results/round6-reuse-decision.json'
        assert marker['method']=='packed-symmetry-balanced-upper'
        assert marker['pilot_decision_sha256']==sha(decision) and json.loads(decision.read_text())['accepted']
        assert all(sha(R/(r['module'].replace('.','/')+'.lean'))==r['sha256'] for r in split_doc['modules'])
        # Raw aliases were frozen before the accepted source split. Keep the
        # exact manifest-bound output on the controller's second reuse pass.
        kept+=len(split_doc['modules'])
        continue
    table=re.search(r'^def rawTable.*$',(d/'CoordinateData.lean').read_text(),re.M)[0];th=digest(table)
    if th not in P['table_anchors']:continue
    anchor=P['table_anchors'][th]
    for p in sorted(d.glob('PhysicalGramBatch*.lean')):
        m='LeanFar.Frozen.'+d.name+'.'+p.stem
        if built(m,p):kept+=1;continue
        oldfile=A/'sources'/p.relative_to(H)
        before=oldfile.read_text() if oldfile.exists() else p.read_text()
        recipes=dict(re.findall(r'^def (gram\d+)Recipe : PhysicalGram := (.*)$',before,re.M))
        data=dict(re.findall(r'^def (gram\d+)Data : List \(List ReadRow\) := (.*)$',before,re.M))
        bodies=dict(re.findall(r'^def (gram\d+)Raw : FrozenGram rawTable box :=\n(  .*)$',before,re.M))
        after=before;swaps=[];imports={'LeanFar.RawGramReuse'};used=0
        for g,recipe in recipes.items():
            if any(t in recipe for t in ['.lower ','.upper ','.point ','.vertexWeight ']):continue
            n=int(re.search(r'FrozenGram.of_cached_reader rawTable box (\d+) ',bodies[g])[1])
            key=digest(table+'\n'+str(n)+'\n'+recipe+'\n'+data[g])
            if key not in P['classes']:continue
            z=P['classes'][key];rs=(R/(z['import_module'].replace('.','/')+'.lean')).read_text()
            for suffix,literal in [('recipe',recipe),('data',data[g])]:
                name=z[suffix+'_ref'].split('.')[-1]
                match=re.search(r'^def '+re.escape(name)+r' : .*? := (.*)$',rs,re.M)
                assert match and match[1]==literal,(m,g,suffix)
                field=suffix.capitalize();old=re.search(r'^def '+g+field+r'.*$',before,re.M)[0]
                new=old.split(' := ',1)[0]+' := _root_.'+z[suffix+'_ref']
                after=after.replace(old,new);swaps.append((old,new))
            old=f'def {g}Raw : FrozenGram rawTable box :=\n'+bodies[g]
            new=f'def {g}Raw : FrozenGram rawTable box :=\n  FrozenGram.of_reused_check _root_.{z["raw_ref"]} rawTable box {n} {g}Recipe (by decide +kernel) {g}Data sharedLocalRawTable_eq (by rfl) (by rfl) (by rfl)'
            assert after.count(old)==1;after=after.replace(old,new);swaps.append((old,new));imports.add(z['import_module']);used+=1
        if not used:continue
        helper='LeanFar.Frozen.'+d.name+'.SharedLocalRawTable';imports.add(helper)
        prefix=''.join('import '+i+'\n' for i in sorted(imports) if not re.search(r'^import '+re.escape(i)+r'$',before,re.M))
        after=prefix+after;reverse=after.removeprefix(prefix)
        for old,new in reversed(swaps):assert reverse.count(new)==1;reverse=reverse.replace(new,old)
        assert reverse==before and p.read_text() in [before,after],m
        changed[m]=dict(path=p,before=before,after=after,aliases=used)
        hp=R/(helper.replace('.','/')+'.lean')
        hs=f'import LeanFar.Frozen.{d.name}.Coordinates\nimport LeanFar.Frozen.{anchor}.CoordinateData\nnamespace Kuramoto.Mu0.LeanFar.Frozen.{d.name}\ntheorem sharedLocalRawTable_eq : _root_.Kuramoto.Mu0.LeanFar.Frozen.{anchor}.rawTable = rawTable := by rfl\n#print axioms sharedLocalRawTable_eq\nend Kuramoto.Mu0.LeanFar.Frozen.{d.name}\n'
        if hp.exists():assert hp.read_text()==hs
        helpers[helper]=dict(path=hp,source=hs,imports=['LeanFar.Frozen.'+d.name+'.Coordinates','LeanFar.Frozen.'+anchor+'.CoordinateData'])
if dry:
    result=dict(label='CERTIFIED',scope='dry run; no selected source or manifest writes',files=len(changed),
        raw_aliases=sum(z['aliases'] for z in changed.values()),helpers=len(helpers),preserved_matching_built_modules=kept,
        exact_reverse_source_checks=True,raw_recipe_data_values_exact=True,compiled_checks_unchanged=True)
    (H/'results/local-raw-dry-run.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result));sys.exit(0)
# Only after all frozen-value comparisons pass do writes begin.
for m,z in changed.items():
    oldfile=A/'sources'/z['path'].relative_to(H);oldfile.parent.mkdir(parents=True,exist_ok=True)
    if oldfile.exists():assert oldfile.read_text()==z['before']
    else:oldfile.write_text(z['before'])
    z['path'].write_text(z['after']);records.append(dict(module=m,before_sha256=digest(z['before']),after_sha256=digest(z['after']),raw_aliases=z['aliases']))
for z in helpers.values():z['path'].write_text(z['source'])
updated=[]
for p in (H/'results').rglob('*.json'):
    if any(x in p.parts for x in ['pre-local-raw-production','pre-shared-raw-production','pre-exterior-cache-proposals','superseded-proposals']):continue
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
        helper='LeanFar.Frozen.'+changed[m]['path'].parent.name+'.SharedLocalRawTable'
        if helper in names:continue
        z=helpers[helper];s=z['source'];doc['modules'].append(dict(module=helper,imports=z['imports'],sha256=digest(s),bytes=len(s.encode()),kind='local-raw-table-equality'));names.add(helper)
    doc['local_raw_postprocessor_sha256']=sha(Path(__file__))
    p.write_text(json.dumps(doc,indent=2)+'\n');updated.append(str(p.relative_to(H)))
result=dict(label='CERTIFIED',scope='source/value aliases only; actual LOW physical bands still require full audits',
    prototype_queue='1212-133631-34',plan_sha256=sha(H/'results/local-raw-plan.json'),
    records=records,helpers=list(helpers),manifests=updated,preserved_matching_built_modules=kept,
    raw_values_exact=True,original_compiled_targets_and_checks_unchanged=True,reverse_source_checks=True,time=time.strftime('%F %T'))
tag='-'.join(sorted(only)) if only else 'initial'
(H/'results'/('local-raw-application-'+tag+'.json')).write_text(json.dumps(result,indent=2)+'\n')
if not only:(H/'results/local-raw-adoption.json').write_text(json.dumps(result,indent=2)+'\n')
print('CERTIFIED LOW local raw aliases',sum(z['aliases'] for z in changed.values()),'files',len(changed),'preservedbuilt',kept)
