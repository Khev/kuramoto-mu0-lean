"""CERTIFIED proof-only named-cache to literal-cache upgrade after drained production."""
from pathlib import Path
import json,hashlib,re,shutil,sys
exclude="--exclude-pilot" in sys.argv;only="--only-pilot" in sys.argv
assert not(exclude and only)
import farpaths,os;H=farpaths.WORK;R=H/'lean';Q=Path(os.environ.get('LEANFAR_QUEUE','.'))
for job in ['1212-095350-754','1212-095548-198','1212-095548-204','1212-095548-887']:
 if job=='1212-095350-754' and exclude:continue
 assert farpaths.FRESH or not any((Q/s/(job+'.json')).exists() for s in ['running','pending']),job
assert farpaths.FRESH or json.loads((H/'results/exterior-literals-production/final-audit.json').read_text())['passed']
I=json.loads((H/'results/exterior-cache-registry.json').read_text());entries=I['entries'];byfile={}
for z in I['occurrences']:
 ID=Path(z['path']).parent.name
 if exclude and ID=='PB11C00S00':continue
 if only and ID!='PB11C00S00':continue
 if (ID.startswith('B') or ID.startswith('PB')) and (not farpaths.FRESH or (H/z['path']).exists()):byfile.setdefault(z['path'],[]).append(z)
changed={};records=[];archive=H/'results/pre-exterior-literal-proposals';archive.mkdir(exist_ok=True)
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
for name,uses in sorted(byfile.items()):
 p=H/name;old=p.read_text();new=old;replacements=[]
 for z in uses:
  lemma=entries[z['cache']]['lemma'];literal=lemma.replace('.form_eq_cache','.literal_form_eq_cache');assert literal!=lemma
  rec=z['recipe'];typ='PhysicalScalar.form, ' if rec.startswith('scalar') else ''
  former='(by simp only ['+rec+', '+typ+'PhysicalGram.form, '+lemma+']; decide +kernel)'
  latter=former.replace(lemma,literal)
  if latter in new:continue
  assert new.count(former)==1,(name,rec,new.count(former));new=new.replace(former,latter);replacements.append((latter,former))
 added=[]
 if 'import LeanFar.ExteriorLiterals\n' not in new:
  lines=new.splitlines(keepends=True);last=max(i for i,l in enumerate(lines) if l.startswith('import '));lines.insert(last+1,'import LeanFar.ExteriorLiterals\n');new=''.join(lines);added=['import LeanFar.ExteriorLiterals\n']
 if old==new:continue
 reverse=new
 for a,b in replacements:reverse=reverse.replace(a,b)
 reverse=''.join(l for l in reverse.splitlines(keepends=True) if l not in added);assert reverse==old,(name,'nonproof change')
 dest=archive/(sha(old)+'-'+p.name+'.txt')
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
 records.append(dict(module=module,old_sha256=sha(old),new_sha256=sha(new),frozen_nonproof_source_preserved=True))
updated=[]
for p in (H/'results').rglob('*.json'):
 if any(x in p.parts for x in ['pre-exterior-cache-proposals','pre-exterior-literal-proposals','superseded-proposals']):continue
 try:m=json.loads(p.read_text())
 except (ValueError,OSError):continue
 if not isinstance(m,dict) or not isinstance(m.get('modules'),list) or any(isinstance(r,dict) and 'phase' in r for r in m['modules']):continue
 hit=False
 for row in m['modules']:
  if isinstance(row,dict) and row.get('module') in changed:row.update(changed[row['module']]);hit=True
 if hit:m['literal_cache_postprocessor_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();p.write_text(json.dumps(m,indent=2)+'\n');updated.append(str(p.relative_to(H)))
(H/('results/exterior-literal-adoption-'+('pilot' if only else 'nonpilot' if exclude else 'high')+'.json')).write_text(json.dumps(dict(label='CERTIFIED',scope='checked proof bodies/imports ONLY, all frozen nonproof source bytes preserved',rows=records,updated_manifests=updated),indent=2)+'\n');print('CERTIFIED',len(records),'source proof upgrades,',len(updated),'manifests rebound')
