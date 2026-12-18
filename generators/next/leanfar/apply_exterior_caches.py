"""CERTIFIED source rewrite: imports and proof scripts only; frozen rows/recipes byte-preserved.
Requires drained own HIGH selected builds. Caches must already pass full validation.
"""
from pathlib import Path
import json,hashlib,re,sys,shutil,os
import farpaths;H=farpaths.WORK;R=H/'lean';I=json.loads((H/'results/exterior-cache-registry.json').read_text());scope='low' if '--low' in sys.argv else 'high';fresh='--fresh-regeneration' in sys.argv;two_step='--two-step-history' in sys.argv  # release: reproduce the original named-cache emission (see README)
if not fresh:
 A=json.loads((H/'results/exterior-cache-production/final-audit.json').read_text());assert A['passed'];C=json.loads((H/'results/exterior-cache-production/complete.json').read_text());assert C['families']==len(I['entries'])
if not fresh and scope=='high':
 Q=Path(os.environ['LEANFAR_QUEUE'])  # release: worker job-queue directory (only used without --fresh-regeneration)
 for job in ['1212-073642-190','1212-075623-696','1212-074128-392']:
  q=json.loads((Q/'done'/(job+'.json')).read_text());assert q['rc']==75,(job,q['rc'])
 for job in ['1212-075623-856','1212-073642-190','1212-075623-696','1212-074128-392']:assert not any((Q/s/(job+'.json')).exists() for s in ['running','pending'])
entries=I['entries'];byfile={}
for z in I['occurrences']:
 ID=Path(z['path']).parent.name
 chosen=(ID.startswith('B') or ID.startswith('PB')) if scope=='high' else ID.startswith('Low') or ID.startswith('PL')
 if chosen and (not fresh or (H/z['path']).exists()):byfile.setdefault(z['path'],[]).append(z)
changed={};records=[];archive=H/'results/pre-exterior-cache-proposals';archive.mkdir(exist_ok=True)
for name,uses in sorted(byfile.items()):
 p=H/name;old=p.read_text();new=old;imports=[];replacements=[]
 for z in uses:
  entry=entries[z['cache']];assert fresh or (R/'.lake/build/lib/lean'/(entry['module'].replace('.','/')+'.olean')).exists();imports.extend([entry['module']] if two_step else [entry['module'],'LeanFar.ExteriorLiterals']);rec=z['recipe'];typ='PhysicalScalar.form, ' if rec.startswith('scalar') else '';proof='(by simp only ['+rec+', '+typ+'PhysicalGram.form, '+(entry['lemma'] if two_step else entry['lemma'].replace('.form_eq_cache','.literal_form_eq_cache'))+']; decide +kernel)'
  lines=new.splitlines(keepends=True);hits=0
  for i,l in enumerate(lines):
   if ('FrozenGram.of_cached_reader' in l or 'FrozenScalar.of_cached_reader' in l) and re.search(r'\b'+rec+r'\b',l):
    if proof in l:hits+=1;continue
    target=proof.replace('.literal_form_eq_cache','.form_eq_cache') if proof.replace('.literal_form_eq_cache','.form_eq_cache') in l else '(by decide +kernel)';at=l.rfind(target);assert at>=0,(p,rec);nl=l[:at]+proof+l[at+len(target):];lines[i]=nl;replacements.append((proof,target));hits+=1
  assert hits==1,(p,rec,hits);new=''.join(lines)
 imports=list(dict.fromkeys(imports));original_imports=re.findall(r'^import\s+(\S+)',old,re.M);added=[m for m in imports if m not in original_imports]
 lines=new.splitlines(keepends=True);last=max(i for i,l in enumerate(lines) if l.startswith('import '));lines[last+1:last+1]=['import '+m+'\n' for m in added];new=''.join(lines)
 if new==old:continue
 reverse=new
 for a,b in replacements:reverse=reverse.replace(a,b)
 reverse=''.join(l for l in reverse.splitlines(keepends=True) if l not in ['import '+m+'\n' for m in added]);assert reverse==old,('frozen nonproof source changed',p)
 sha=lambda s:hashlib.sha256(s.encode()).hexdigest();dest=archive/(sha(old)+'-'+p.name+'.txt')
 if not dest.exists():dest.write_text(old)
 module=str(p.relative_to(R)).removesuffix('.lean').replace('/','.')
 for production in ['full-high-production','projection-partA-production','projection-partB-production','projection-pilot-production']:
  receipt=H/'results'/production/('build-'+module+'.json')
  if not receipt.exists():continue
  prior=json.loads(receipt.read_text())
  if prior['source_sha256']!=sha(old):continue
  save=archive/(sha(old)+'-'+module);save.mkdir(exist_ok=True)
  for ext in ['.json','.time','.log']:
   path=receipt.with_suffix(ext)
   if path.exists():shutil.copy2(path,save/(production+ext))
  obj=R/'.lake/build/lib/lean'/(module.replace('.','/')+'.olean')
  if obj.exists() and hashlib.sha256(obj.read_bytes()).hexdigest()==prior['olean_sha256']:
   for ext in ['.olean','.olean.server','.olean.private']:
    path=obj.with_name(obj.stem+ext)
    if path.exists() and not (save/path.name).exists():shutil.copy2(path,save/path.name)
 p.write_text(new);changed[module]=dict(module=module,imports=re.findall(r'^import\s+(\S+)',new,re.M),sha256=sha(new),bytes=len(new.encode()))
 records.append(dict(module=module,old_sha256=sha(old),new_sha256=sha(new),frozen_nonproof_source_preserved=True,caches=imports))
# Update every affected generated manifest without touching LOW handoff inputs in HIGH scope.
updated=[]
for p in (H/'results').rglob('*.json'):
 if any(x in p.parts for x in ['pre-exterior-cache-proposals','superseded-proposals']):continue
 try:m=json.loads(p.read_text())
 except (ValueError,OSError):continue
 if not isinstance(m,dict) or not isinstance(m.get('modules'),list):continue
 if any(isinstance(r,dict) and 'phase' in r for r in m['modules']):continue
 hit=False
 for row in m['modules']:
  if isinstance(row,dict) and row.get('module') in changed:row.update(changed[row['module']]);hit=True
 if hit:m['proof_cache_postprocessor_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();p.write_text(json.dumps(m,indent=2)+'\n');updated.append(str(p.relative_to(H)))
(H/'results'/('exterior-cache-adoption-'+scope+'.json')).write_text(json.dumps(dict(label='CERTIFIED',scope='ONLY exact cached proof rewrites/imports; all frozen nonproof source byte-preserved',rows=records,updated_manifests=updated),indent=2)+'\n');print('CERTIFIED',len(records),'source proof rewrites,',len(updated),'manifests updated; no frozen recipe/data/target change')
