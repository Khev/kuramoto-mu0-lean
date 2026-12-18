import sys,os,time,subprocess,json,concurrent.futures
from pathlib import Path
sys.dont_write_bytecode=True
from l31_env_propose import *
tags=['F20','F9','F5','F6','F10','F19','F21']
def batch(tag):
 D=packet(tag,'L31');rows=[make(D,i) for i in range(40)]
 ps=[pair(D,rows,i,j) for i in range(40) for j in range(i,40)]
 Path('l31-env-proposals').mkdir(exist_ok=True)
 Path(f'l31-env-proposals/{tag}.json').write_text(json.dumps(dict(rows=rows,checks=ps)))
 print('CERTIFIED proposal',tag,flush=True)
if __name__=='__main__':
 n=int(sys.argv[1]);os.sched_setaffinity(0,set(__import__('round5_affinity').choose(n)));os.environ['LEAN_NUM_THREADS']='1'
 st=time.monotonic()
 with concurrent.futures.ProcessPoolExecutor(n) as pool:list(pool.map(batch,tags))
 import l31_env_emit as e,l31_env_arithmetic as a
 blocks={}
 for t in tags:e.matches(t);blocks[t]=a.emit(t)
 Path('l31-env-blocks.json').write_text(json.dumps(blocks,indent=2))
 Path('lean/Kuramoto/Envelope/LowL31.lean').write_text(''.join(f'import Kuramoto.Envelope.LowL31.{t}.Complete\n' for t in tags))
 rc=subprocess.run(['python3','round5_compile.py',str(n),'Kuramoto.Envelope.LowL31']).returncode
 Path('l31-env-result.json').write_text(json.dumps(dict(status=rc,wall=time.monotonic()-st)))
 sys.exit(rc)
