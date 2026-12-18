"""Check a closed cover, or one finite component for later comparison."""
from prices import *
from kernels import get_context,monotonic_ns,names,record,code,sys
def collect(key):
    C=list((prisms if key in shells else heavy if key in heavykeys else rectangular)(key))
    used=set()
    for V,j,L,H,W in C:
        if V:used.update(basekeys(key,W[1] if key in heavykeys and key!='H25' else W))
    assert used==set(names(key))
    return C
def work(i):
    return (heavycheck if key0 in heavykeys else mixed)(key0,*cells0[i])
def run(key,nproc,start=0,stop=None):
    global key0,cells0
    clock=monotonic_ns()
    source=code('core','fields','kernels','domains','prices','cells')
    key0=key
    cells0=C=collect(key)
    if stop is None:stop=len(C)
    assert 0<=start<stop<=len(C) and 1<=nproc<=6
    with get_context('fork').Pool(nproc) as pool:
        result=pool.map(work,range(start,stop),chunksize=3)
    counts=[stop-start,sum(len(c[0]) for c in C[start:stop]),*map(sum,zip(*result))]
    print(key,len(C),start,stop,counts,flush=True)
    tag=key+'-scalar'+('' if (start,stop)==(0,len(C)) else f'-{start}-{stop}')
    record(tag,counts,clock,source)
if __name__=='__main__':
    for k in sys.argv[2:]:
        key,*ab=k.split(':')
        run(key,int(sys.argv[1]),*map(int,ab))
