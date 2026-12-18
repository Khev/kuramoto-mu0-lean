"""CERTIFIED guarded production aliases; exact frozen literal values and compiled checks preserved."""
from pathlib import Path
import json,re,hashlib,sys,datetime
import farpaths,os;H=farpaths.WORK;R=H/'lean';FRESH=farpaths.FRESH;Q=Path(os.environ.get('LEANFAR_QUEUE','.'));A=H/'results/pre-shared-raw-production'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def digest(s):return hashlib.sha256(s.encode()).hexdigest()
if not FRESH:
    C=json.loads((H/'results/high-production-jobs.json').read_text());assert C['state']=='held_for_reader_prototypes'
    job=C['raw_shared'];q=json.loads((Q/'done'/(job+'.json')).read_text());assert q['owner']=='cx_leanfar' and q['rc']==0
    complete=json.loads((H/'results/shared-raw-production/complete.json').read_text());assert complete['raw_classes']==1500
    for name,key in [('shared-raw-manifest.json','manifest_sha256'),('shared-raw-plan.json','plan_sha256')]:assert sha(H/'results'/name)==complete[key]
    assert sha(H/'results/shared-raw-production/final-audit.json')==complete['final_audit_sha256']
    for name in ['AuditSharedRaw.lean.log','ReplaySharedRaw.lean.log']:
        s=(H/'results/shared-raw-production'/name).read_text();assert 'sorryAx' not in s and 'error' not in s
    assert 'kernel checked 2 ' in (H/'results/shared-raw-production/ReplaySharedRaw.lean.log').read_text()
    for p in (Q/'running').glob('*.json'):
        z=json.loads(p.read_text())
        assert not(z.get('owner')=='cx_leanfar' and any(v in str(z.get('cmd')) for v in ['full-high-production','projection-partA-production','projection-partB-production','finish_high.py','finish_far.py'])),('production active',p)
    for row in M['modules']:
        p=R/(row['module'].replace('.','/')+'.lean');assert sha(p)==row['sha256']
        for phase in ['build','replay']:
            z=json.loads((H/'results/shared-raw-production'/(phase+'-'+row['module']+'.json')).read_text());assert z['rc']==0 and z['source_sha256']==row['sha256']
            assert sha(R/'.lake/build/lib/lean'/(row['module'].replace('.','/')+'.olean'))==z['olean_sha256']
P=json.loads((H/'results/shared-raw-plan.json').read_text())
changed={};helpers={};alias_count=0;archive_records=[]
for rel,expected in sorted(P['source_inputs'].items()):
    p=H/rel;ID=p.parent.name
    if FRESH and not p.exists():continue  # release: partial regeneration
    if ID in ['B05L00','PB11C00S00']:continue
    assert p.resolve().is_relative_to(R.resolve()),('refuse external source write',p)
    oldfile=A/'sources'/rel
    before=oldfile.read_text() if oldfile.exists() else p.read_text();assert digest(before)==expected,('frozen original source pin',p)
    cp=R/'LeanFar/Frozen'/ID/'CoordinateData.lean';table=re.search(r'^def rawTable.*$',cp.read_text(),re.M)[0];th=digest(table);anchor=P['table_anchors'][th]
    recipes=dict(re.findall(r'^def (gram\d+)Recipe : PhysicalGram := (.*)$',before,re.M));data=dict(re.findall(r'^def (gram\d+)Data : List \(List ReadRow\) := (.*)$',before,re.M));bodies=dict(re.findall(r'^def (gram\d+)Raw : FrozenGram rawTable box :=\n(  .*)$',before,re.M))
    after=before;changes=[];imports={'LeanFar.RawGramReuse'};used=0
    for g,recipe in recipes.items():
        if any(t in recipe for t in ['.lower ','.upper ','.point ','.vertexWeight ']):continue
        n=int(re.search(r'FrozenGram.of_cached_reader rawTable box (\d+) ',bodies[g])[1]);key=digest(table+'\n'+str(n)+'\n'+recipe+'\n'+data[g]);assert key in P['classes']
        ref=P['classes'][key];assert ref['table_sha256']==th and ref['dimension']==n
        refsource=R/(ref['import_module'].replace('.','/')+'.lean')
        if not refsource.exists() and farpaths.SRC:refsource=farpaths.SRC/(ref['import_module'].replace('.','/')+'.lean')  # release: reference module not regenerated here
        rs=refsource.read_text()
        for suffix,literal in [('Recipe',recipe),('Data',data[g])]:
            name=ref[suffix.lower()+'_ref'].split('.')[-1]
            rm=re.search(r'^def '+re.escape(name)+r' : .*? := (.*)$',rs,re.M);assert rm and rm[1]==literal,('alias literal mismatch',p,g,suffix,refsource)
            old=re.search(r'^def '+g+suffix+r'.*$',before,re.M)[0]
            new=old.split(' := ',1)[0]+' := _root_.'+ref[suffix.lower()+'_ref']
            assert after.count(old)==1;after=after.replace(old,new);changes.append((old,new))
        old=f'def {g}Raw : FrozenGram rawTable box :=\n'+bodies[g]
        valid=re.search(r'^  FrozenGram.of_cached_reader rawTable box \d+ '+g+r'Recipe (\(by decide \+kernel\)) '+g+r'Data ',bodies[g])[1]
        new=f'def {g}Raw : FrozenGram rawTable box :=\n  FrozenGram.of_reused_check _root_.{ref["raw_ref"]} rawTable box {n} {g}Recipe {valid} {g}Data sharedRawTable_eq (by rfl) (by rfl) (by rfl)'
        assert after.count(old)==1;after=after.replace(old,new);changes.append((old,new));imports.add(ref['import_module']);used+=1
    if not used:continue
    helper='LeanFar.Frozen.'+ID+'.SharedRawTable';imports.add(helper)
    prefix=''.join('import '+i+'\n' for i in sorted(imports) if not re.search(r'^import '+re.escape(i)+r'$',before,re.M));after=prefix+after
    reverse=after.removeprefix(prefix)
    for old,new in reversed(changes):assert reverse.count(new)==1;reverse=reverse.replace(new,old)
    assert reverse==before
    assert p.read_text() in [before,after],('unrecognized partial adoption',p)
    module='.'.join(p.relative_to(R).with_suffix('').parts);changed[module]=dict(path=p,before=before,after=after,aliases=used,old_sha256=digest(before),new_sha256=digest(after))
    hp=R/(helper.replace('.','/')+'.lean');hs=f'import LeanFar.Frozen.{ID}.Coordinates\nimport LeanFar.Frozen.{anchor}.TransportCache\nnamespace Kuramoto.Mu0.LeanFar.Frozen.{ID}\ntheorem sharedRawTable_eq : _root_.Kuramoto.Mu0.LeanFar.Frozen.{anchor}.rawTable = rawTable := by rfl\n#print axioms sharedRawTable_eq\nend Kuramoto.Mu0.LeanFar.Frozen.{ID}\n'
    assert hp.resolve().is_relative_to(R.resolve()),('refuse external helper write',hp)
    if hp.exists():assert hp.read_text()==hs
    helpers[helper]=dict(path=hp,source=hs,imports=['LeanFar.Frozen.'+ID+'.Coordinates','LeanFar.Frozen.'+anchor+'.TransportCache'])
    alias_count+=used
# All comparisons above precede production writes. Exact old files remain available for recovery.
for m,z in changed.items():
    rel=z['path'].relative_to(H);oldfile=A/'sources'/rel;oldfile.parent.mkdir(parents=True,exist_ok=True)
    if oldfile.exists():assert oldfile.read_text()==z['before']
    else:oldfile.write_text(z['before'])
    z['path'].write_text(z['after']);archive_records.append(dict(module=m,path=str(rel),before_sha256=z['old_sha256'],after_sha256=z['new_sha256'],raw_aliases=z['aliases']))
for z in helpers.values():z['path'].write_text(z['source'])
manifests=list((H/'results').glob('*manifest.json'))
for d in (H/'results').iterdir():
    if d.is_dir() and re.fullmatch(r'(?:B\d+L\d+|PB\d+C\d+S\d+)',d.name):manifests+=list(d.glob('*manifest.json'))
updated=[]
for p in manifests:
    oldfile=A/'manifests'/p.relative_to(H);before=oldfile.read_text() if oldfile.exists() else p.read_text();doc=json.loads(before);touched=set()
    def refresh(x):
        if isinstance(x,list):
            for v in x:refresh(v)
        elif isinstance(x,dict):
            m=x.get('module')
            if m in changed:
                z=changed[m];s=z['after'];x.update(sha256=z['new_sha256'],bytes=len(s.encode()),imports=list(dict.fromkeys(re.findall(r'^import\s+(\S+)',s,re.M))));touched.add(m)
            for v in list(x.values()):refresh(v)
    refresh(doc)
    if not touched:continue
    assert isinstance(doc.get('modules'),list),('unexpected manifest structure',p)
    names={r['module'] for r in doc['modules']}
    for m in sorted(touched):
        ID=changed[m]['path'].parent.name;helper='LeanFar.Frozen.'+ID+'.SharedRawTable'
        if helper in names:continue
        z=helpers[helper];s=z['source'];doc['modules'].append(dict(module=helper,imports=z['imports'],sha256=digest(s),bytes=len(s.encode()),kind='exact-shared-raw-table-equality'));names.add(helper)
    doc['shared_raw']=dict(plan_sha256=sha(H/'results/shared-raw-plan.json'),exact_frozen_literal_values_preserved=True,generic_helper='LeanFar.RawGramReuse')
    after=json.dumps(doc,indent=2)+'\n'
    assert p.read_text() in [before,after],('unrecognized manifest mutation',p)
    oldfile.parent.mkdir(parents=True,exist_ok=True)
    if not oldfile.exists():oldfile.write_text(before)
    p.write_text(after);updated.append(dict(path=str(p.relative_to(H)),before_sha256=digest(before),after_sha256=digest(after)))
out=dict(label='CERTIFIED',scope='production source aliases only; new physical/cap values still require full build/replay/audits',shared_job=None if FRESH else job,shared_complete_sha256=None if FRESH else sha(H/'results/shared-raw-production/complete.json'),generic_prototype_job='1212-132534-469',raw_aliases=alias_count,files=len(changed),new_table_helpers=len(helpers),manifests=len(updated),exact_reverse_source_checks=True,raw_numeric_values_exactly_preserved_by_literal_checked_aliases=True,compiled_numeric_targets_and_checks_unchanged=True,records=archive_records,manifest_records=updated,timestamp=str(datetime.datetime.now()))
(H/'results/shared-raw-adoption.json').write_text(json.dumps(out,indent=2)+'\n')
if not FRESH:C['raw_shared_adopted']=True;(H/'results/high-production-jobs.json').write_text(json.dumps(C,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['records','manifest_records']},indent=2))
