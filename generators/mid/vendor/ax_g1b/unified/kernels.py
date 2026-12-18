"""Replay every listed base once per packet. Independent of the price replay."""
from fields import *
from multiprocessing import get_context
from time import monotonic_ns
import sys

middle='W5 W6 W8 W9 W11 L31 L38 L50 L75 H25 H31 H38 H106 CAPS M6 U106 W14'.split()
def names(key):
    root=(ROOT/pins[key]['file']).parent
    return sorted(p.relative_to(root).with_suffix('').as_posix() for p in pin(key)
                  if p.suffix=='.cert' or p.suffix=='.json' and p.parent.name in ('f','test'))
def code(*fs):
    return {f:digest(HERE/(f+'.py')) for f in fs}
def record(tag,result,clock,source):
    d=dict(result=result,ms=(monotonic_ns()-clock)//1000000,code=source)
    print('CERTIFIED',tag,d['ms'],'ms',flush=True)
    (HERE/'receipts'/(tag+'.json')).write_text(json.dumps(d,sort_keys=True,indent=1)+'\n')
def run(key,nproc):
    start=monotonic_ns()
    source=code('core','fields','kernels')
    assert key in middle and 1<=nproc<=6
    files=names(key)
    with get_context('fork').Pool(nproc) as pool:
        result=pool.starmap(base,[(key,f) for f in files],chunksize=1)
    for k in ['hom','signed']:
        selected=[v[1:] for v in result if v[0]==k]
        print(key,k,len(selected),list(map(sum,zip(*selected))),flush=True)
    record(key+'-pair',dict(zip(files,result)),start,source)
if __name__=='__main__':
    for key in sys.argv[2:] or middle:run(key,int(sys.argv[1]))
