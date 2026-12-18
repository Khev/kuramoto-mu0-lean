"""Try radial splits and low-negativity subdivisions on nontrivial leaves.
Keep the smaller tree. Both algorithms only propose untrusted data."""
from propose import *
from time import monotonic
def smaller(A,tri,limit):
 x,y,X,Y=(32,16,36,18) if tri else (16,16,16,16)
 if tri:A=radial(A)
 @cache
 def test(i,d,j,e):
  T=trans(x,X,i,d)*A*trans(y,Y,j,e).transpose()
  aa=bb=cc=0
  if tri and i==0 and all(A[k,l]==0 for k in [0,1] for l in range(A.ncols())):
   aa=int(T[2,0])
   bb=int(T[2,1])-16*aa
   cc=int(T[2,18])
   if quadratic(aa,bb,cc):
    for z in range(19):
     T[2,z]-=sum(q*comb(16,z-k) for k,q in enumerate((aa,bb,cc)) if 0<=z-k<=16)
   else:aa=bb=cc=0
  return sum(z<0 for z in T),aa,bb,cc
 leaves=[];maxdep=0
 def go(i,d,j,e,dep):
  nonlocal maxdep
  if dep>15 or len(leaves)>=limit-1:raise ValueError()
  k,a,b,c0=test(i,d,j,e)
  maxdep=max(maxdep,dep)
  if k==0:
   leaves.append((i,d,j,e,a,b,c0))
   return ('leaf',a,b,c0)
  xx=[(2*i+z,2*d,j,e) for z in range(2)]
  yy=[(i,d,2*j+z,2*e) for z in range(2)]
  def score(ch):
   bad=[test(*p)[0] for p in ch]
   return sum(int(v>0) for v in bad),sum(bad)
  if (tri and dep<6) or score(xx)<=score(yy):ax,ch='splitX',xx
  else:ax,ch='splitY',yy
  return ax,go(*ch[0],dep+1),go(*ch[1],dep+1)
 try:
  tr=go(0,1,0,1,0)
  return tr,leaves,maxdep
 except ValueError:return None

def better(tag,save=False):
 p=json.loads(Path(f'proposals/{tag}.json').read_text())
 rows=p['rows']
 total=0;kept=0
 for plans in p['checks']:
  for q in plans:
   total+=q['count']
   if q['count']<3:continue
   i,j,n=q['i'],q['j'],q['n']
   l=rows[i][1];r=rows[j][3]
   if q['rev']:l,r=r,l
   h=smaller(matrix(l,r,n),q['tri'],q['count'])
   if h:
    tr,leaves,dep=h
    kept+=q['count']-len(leaves)
    q.update(t=tr,dep=dep,w=width(l,r,n,leaves,q['tri']),count=len(leaves))
 if save:
  Path('optimized').mkdir(exist_ok=True)
  Path(f'optimized/{tag}.json').write_text(json.dumps(p))
 print('CERTIFIED candidate leaf counts',tag,total,total-kept,flush=True)
if __name__=='__main__':
 for tag in sys.argv[1:] or list(als['H25'].values())[1:]:better(tag,True)
