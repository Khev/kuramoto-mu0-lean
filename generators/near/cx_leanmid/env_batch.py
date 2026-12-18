from env_propose import *
from time import monotonic

def batch(tag):
 D=packet(tag);rows=[make(D,i) for i in range((len(D.K)-1)*8)]
 ps=[]
 for i in range(len(rows)):
  for j in range(i,len(rows)):
   ps.append(pair(D,rows,i,j))
 Path('env_proposals').mkdir(exist_ok=True)
 Path(f'env_proposals/{tag}.json').write_text(json.dumps(dict(rows=rows,checks=ps)))
 print('CERTIFIED exact proposals',tag,len(rows),len(ps),sum(p['count'] for s in ps for p in s),flush=True)
 return tag
if __name__=='__main__':
 import concurrent.futures,os
 n=int(sys.argv[1]);os.sched_setaffinity(0,set(sorted(os.sched_getaffinity(0))[:n]))
 with concurrent.futures.ProcessPoolExecutor(n) as pool:list(pool.map(batch,als['H106'].values()))
 import env_emit,env_arithmetic
 for t in env_emit.tags:env_emit.matches(t)
 blocks={t:env_arithmetic.emit(t) for t in env_emit.tags}
 Path('env_blocks.json').write_text(json.dumps(blocks,indent=2)+'\n')
 Path('lean/Kuramoto/Envelope/H106.lean').write_text(''.join(f'import Kuramoto.Envelope.H106.{t}.Complete\n' for t in env_emit.tags))
