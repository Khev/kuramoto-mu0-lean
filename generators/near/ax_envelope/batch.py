"""Generate untrusted proposals on a single CPU."""
from propose import *
from time import monotonic
def batch(tag):
 D=packet(tag)
 assert D.fee==0
 k=len(D.K)-1
 rows=[make(D,i) for i in range(k*8)]
 ps=[]
 for i in range(len(rows)):
  for j in range(i,len(rows)):
   try:ps.append(pair(D,rows,i,j))
   except Exception:
    print('Unresolved',tag,i,j,flush=True)
    raise
 Path('proposals').mkdir(exist_ok=True)
 Path(f'proposals/{tag}.json').write_text(json.dumps(dict(rows=rows,checks=ps)))
 print('CERTIFIED exact proposals only',tag,len(rows),len(ps),sum(map(len,ps)),sum(p['count'] for s in ps for p in s),max(p['dep'] for s in ps for p in s),max(p['w'] for s in ps for p in s),flush=True)
if __name__=='__main__':
 t=monotonic()
 for tag in sys.argv[1:] or als['H25'].values():
  batch(tag)
  print('NUMERICAL elapsed',round(monotonic()-t,3),flush=True)
