"""Unchanged-body packaging for missing L75 cells; no arithmetic changes."""
from pathlib import Path
import hashlib,json,re
import round5_merge,round5_write

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def render(paths,extra,internal):
 heads=set(extra);bodies=[]
 for path in paths:
  text=Path(path).read_text()
  heads.update(re.findall(r'^import (\S+)\s*$',text,re.M))
  bodies.append(re.sub(r'^import .*\n','',text,flags=re.M))
 return ''.join('import '+m+'\n' for m in sorted(heads-internal))+'\n'.join(bodies)

def generate(original,group):
 round5_merge.verify(original);cell=original['cell'];root=Path('lean')
 base=root/'Kuramoto/Middle/LowL75';prefix='Kuramoto.Middle.LowL75.'
 paths=[r['path'] for r in original['original_modules']]
 internal={'.'.join(Path(p).relative_to(root).with_suffix('').parts) for p in paths}
 rows=[]
 def emit(name,parts,extra):
  module=prefix+name;path=base/(name+'.lean');text=render(parts,extra,internal)
  obj=root/'.lake/build/lib/lean'/(module.replace('.','/')+'.olean')
  assert not obj.exists(),('refusing existing split object',module)
  path.write_text(text)
  row=dict(module=module,path=str(path),source_sha256=sha(path),original_modules=parts,extra_imports=extra)
  rows.append(row);return module
 common=emit(f'SplitC{cell}Base',paths[:2],[])
 intervals=(len(paths)-3)//2;assert len(paths)==2*intervals+3
 parts=[]
 for lo in range(0,intervals,group):
  hi=min(intervals,lo+group)
  parts.append(emit(f'SplitC{cell}Part{lo//group}',paths[2+2*lo:2+2*hi],[common]))
 complete=emit(f'SplitC{cell}Complete',paths[-1:],parts)
 result=dict(cell=cell,group=group,module=complete,original_receipt=original,modules=rows)
 verify(result);return result

def verify(plan):
 original=plan['original_receipt'];round5_merge.verify(original)
 paths=[r['path'] for r in original['original_modules']]
 internal={'.'.join(Path(p).relative_to('lean').with_suffix('').parts) for p in paths}
 assert [p for r in plan['modules'] for p in r['original_modules']]==paths
 assert plan['modules'][-1]['module']==plan['module']
 for row in plan['modules']:
  path=Path(row['path']);assert sha(path)==row['source_sha256']
  assert path.read_text()==render(row['original_modules'],row['extra_imports'],internal)

def apply():
 accepted=Path('round6/split-narrow/accepted.json')
 pilot=json.loads(accepted.read_text());assert pilot['status']==0 and pilot['adopt']
 assert len(pilot['replays'])==7 and all(r['status']==0 and r['receipt'] for r in pilot['replays'])
 assert all(sha(Path(p))==s for p,s in pilot['original_pins'].items())
 original_rows=json.loads(Path('l75-merged-cell-proposals.json').read_text())
 mapping_path=Path('l75-cell-module-map.json');mapping=json.loads(mapping_path.read_text())
 preserved={};plans=[]
 for row in original_rows:
  cell=row['cell'];round5_merge.verify(row)
  module=mapping[str(cell)];assert module==row['module']
  sources=[Path(r['path']) for r in row['original_modules']]+[Path('lean')/(module.replace('.','/')+'.lean')]
  objects=[Path('lean/.lake/build/lib/lean')/p.relative_to('lean').with_suffix('.olean') for p in sources]
  if any(o.exists() for o in objects):
   for s,o in zip(sources,objects):
    preserved[str(s)]=sha(s)
    if o.exists():
     for part in o.parent.glob(o.name+'*'):
      if part.is_file() and (part==o or part.name.startswith(o.name+'.')):preserved[str(part)]=sha(part)
   continue
  info=json.loads(Path(f'l75-cell-{cell}.json').read_text())
  if info['vertices']<8 or info['intervals']<15:continue
  text=Path(f'lean/Kuramoto/Middle/LowL75/C{cell}Recipes.lean').read_text()
  terms=list(map(int,re.findall(r'^  n := (\d+)$',text,re.M)))
  assert len(terms)==info['vertices']
  # Bound each chunk's pair count and term count by the measured C682 chunk.
  ref=Path('lean/Kuramoto/Middle/LowL75/C682Recipes.lean').read_text()
  reference=sum(map(int,re.findall(r'^  n := (\d+)$',ref,re.M)))
  group=max(1,min(5,360//(info['vertices']*(info['vertices']+1)),5*reference//max(1,sum(terms))))
  plan=generate(row,group);plans.append(plan);mapping[str(cell)]=plan['module']
  print('CERTIFIED unchanged-body split proposal',cell,group,len(plan['modules']),flush=True)
 Path('round6/split-preserved-pins.json').write_text(json.dumps(preserved,indent=2)+'\n')
 mapping_path.write_text(json.dumps(mapping,indent=2)+'\n')
 Path('lean/Kuramoto/Middle/LowL75Leaves.lean').write_text(''.join('import '+mapping[str(i)]+'\n' for i in range(1122)))
 for plan in plans:verify(plan)
 assert all(sha(Path(p))==s for p,s in preserved.items())
 result=dict(status=0,classification='CERTIFIED unchanged original declarations in smaller modules; actual builds/final region checks still required',cells=len(plans),plans=plans,preserved_files=len(preserved),pilot_sha256=sha(accepted))
 Path('round6/split-production-proposals.json').write_text(json.dumps(result,indent=2)+'\n')
 with Path('LOG.md').open('a') as f:f.write('\nCERTIFIED ROUND6 after full uniform split pilot0: selected unchanged-body bounded chunks for'+str(len(plans))+'missing slow L75 cells; all prior accepted source/object pins preserved, no original coefficient, checker, width or declaration body changed. Original merged proposals remain pinned as the exact component-body reference; final validation must follow the selected split roots and all parts.\n')
 return result

if __name__=='__main__':apply()
