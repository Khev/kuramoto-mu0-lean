"""Untrusted proposals for additional claimed heavy-family source aliases."""
from env_propose import *
from time import monotonic
import os,concurrent.futures,subprocess,resource

def batch(arg):
 key,tag=arg;D=packet(tag,key)
 rows=[make(D,i) for i in range((len(D.K)-1)*8)]
 checks=[pair(D,rows,i,j) for i in range(len(rows)) for j in range(i,len(rows))]
 Path(f'env_proposals/{tag}.json').write_text(json.dumps(dict(rows=rows,checks=checks)))
 print('CERTIFIED proposed source signs',key,tag,sum(p['count'] for ps in checks for p in ps),flush=True)

def emit_sources(key,tags):
 import env_emit as e,env_arithmetic as a
 def dep(t,s):return f'import Kuramoto.Envelope.{key}.{t}.{s}\n'
 out=Path(f'lean/Kuramoto/Envelope/{key}')
 e.out=out;e.dep=dep;a.out=out;a.dep=dep
 blocks={}
 for tag in tags:
  e.matches(tag);blocks[tag]=a.emit(tag)
 Path(f'env_blocks_{key}.json').write_text(json.dumps(blocks,indent=2)+'\n')
 out.with_suffix('.lean').write_text(''.join(dep(tag,'Complete') for tag in tags))
 return blocks
if __name__=='__main__':
 key=sys.argv[1];n=int(sys.argv[2]);tags=sys.argv[3:]
 assert 1<=n<=6 and tags
 cpus=sorted(os.sched_getaffinity(0));chosen=[int(c) for c in os.environ['LEANMID_EXTRA_CPUSET'].split(',')] if os.environ.get('LEANMID_EXTRA_CPUSET') else cpus[:n]
 assert len(chosen)==n and set(chosen)<=set(cpus)
 os.sched_setaffinity(0,set(chosen));os.environ.update(LEAN_NUM_THREADS=str(n),PYTHONDONTWRITEBYTECODE='1')
 start=monotonic()
 with concurrent.futures.ProcessPoolExecutor(n) as pool:list(pool.map(batch,[(key,t) for t in tags]))
 emit_sources(key,tags)
 rc=subprocess.run([str(Path('~/.elan/bin/lake').expanduser()),'build',f'Kuramoto.Envelope.{key}'],cwd='lean').returncode
 row=dict(status=rc,key=key,tags=tags,wall=monotonic()-start,peak_kb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 Path(f'env-extra-{key}-result.json').write_text(json.dumps(row,indent=2)+'\n');print('CERTIFIED',row,flush=True);sys.exit(rc)
