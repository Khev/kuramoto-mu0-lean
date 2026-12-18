from m6_env_propose import *
from time import monotonic

def batch(tag):
 D=packet(tag);rows=[make(D,i) for i in range((len(D.K)-1)*8)]
 ps=[]
 for i in range(len(rows)):
  for j in range(i,len(rows)):
   ps.append(pair(D,rows,i,j))
 Path('m6_env_proposals').mkdir(exist_ok=True)
 Path(f'm6_env_proposals/{tag}.json').write_text(json.dumps(dict(rows=rows,checks=ps)))
 print('CERTIFIED exact proposals',tag,len(rows),len(ps),sum(p['count'] for s in ps for p in s),flush=True)
 return tag
if __name__=='__main__':
 import concurrent.futures,os
 n=int(sys.argv[1]);os.sched_setaffinity(0,set(sorted(os.sched_getaffinity(0))[:n]))
 with concurrent.futures.ProcessPoolExecutor(n) as pool:list(pool.map(batch,json.loads(Path('m6-envelope-tags.json').read_text())))
 import m6_env_emit,m6_env_arithmetic
 for t in m6_env_emit.tags:m6_env_emit.matches(t)
 blocks={t:m6_env_arithmetic.emit(t) for t in m6_env_emit.tags}
 Path('m6_env_blocks.json').write_text(json.dumps(blocks,indent=2)+'\n')
 Path('lean/Kuramoto/Envelope/M6.lean').write_text(''.join(f'import Kuramoto.Envelope.M6.{t}.Complete\n' for t in m6_env_emit.tags))
