"""Propose rational heavy minorants and packed H scalar data; Lean checks every sign.
This emitter alone supplies no semantic packet matching theorem or exclusion."""
import sys,time
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
sys.path.insert(0,'../ax_g1b/unified')
import prices
from prices import *
from domains import heavy
from math import lcm
out=Path('lean/Kuramoto/Middle/HeavyControls');out.mkdir(exist_ok=True)
GRID=10**30
def rational_y(l,h,first):
 x=P([l,h-l]);O=(1+x*x/4)**4;c=(1-x*x/4)**2
 y=(1-3*x*x/4)**2 if first else lag([c(Q(i,4))/O(Q(i,4)) for i in range(5)])-rat('.0001')
 return P([Q(int((y[i]*GRID).floor()),GRID) for i in range(5)])
@cache
def rational_under(K,first):
 out=[]
 for l,h in zip(K,K[1:]):
  x=P([l,h-l]);O=(1+x*x/4)**4;c=(1-x*x/4)**2
  y=rational_y(l,h,first)
  scalar(y,False);scalar(c-O*y,False)
  out+=list(bern(4)*matrix([y],4))
 return out*8
prices.under=rational_under

def ilist(xs):return '['+','.join(map(str,xs))+']'
def hx(x):return ('(-0x'+hex(-x)[2:]+')') if x<0 else hex(x)
def encode(v,w):
 return sum(x<<((w+1)*i) for i,x in enumerate(v)),sum(abs(x) for x in v)
def emit(key,start=0,stop=None):
 C=list(heavy(key));stat=[]
 if stop is None:stop=len(C)
 for idx in range(start,stop):
  V,j,L,H,tree=C[idx]
  assert V
  theta,W=(Q(0),tree) if key=='H25' else (rat(tree[0]),tree[1])
  TT=[heavyrow(key,j,H,tuple(sorted(w.items()))) for w in W]
  n=len(V);T=integer(QM(n*200,7,[x for t in TT for x in t]));M=moments(V,L,H,j,theta)
  A=T*M
  assert all(A[200*i+c,2*k+e]+A[200*k+c,2*i+e]>0 for i in range(n) for k in range(i,n) for e in range(2) for c in range(200))
  vals=[[[int(T[200*i+c,d]) for c in range(200)] for d in range(7)] for i in range(n)]
  mom=[[[int(M[d,2*i+e]) for d in range(7)] for e in range(2)] for i in range(n)]
  mag=[[sum(sum(abs(x) for x in vals[i][d])*abs(mom[k][e][d]) for d in range(7)) for k in range(n) for e in range(2)] for i in range(n)]
  bound=2*max(x for row in mag for x in row)+200;w=bound.bit_length()+1
  name=key+'C'+str(idx)
  s='import Kuramoto.Middle.ControlTable\nnamespace Kuramoto.Middle.HeavyControls.'+name+'\nopen Controls Kuramoto.Near\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
  for i in range(n):
   for d in range(7):
    v=vals[i][d];z,b=encode(v,w);p='⟨'+hx(z)+','+str(b)+'⟩'
    s+=f'def v{i}_{d} : List ℤ := {ilist(v)}\n'
    s+=f'def c{i}_{d} : Column {w} 200 := ⟨fun k => v{i}_{d}.getD k 0,{p},by\n'
    s+=f'  have he : encode {w} v{i}_{d} = ({p} : Pack) := by decide +kernel\n'
    s+=f'  have hr : Rep {w} 200 (encode {w} v{i}_{d}) (fun k => v{i}_{d}.getD k 0) := ofList {w} v{i}_{d}\n'
    s+='  rw [he] at hr\n  exact hr⟩\n'
  s+=f'def table : Table {w} 200 := ⟨[\n'+',\n'.join('['+','.join(f'c{i}_{d}' for d in range(7))+']' for i in range(n))+'],\n'
  s+='['+','.join('['+','.join(ilist(row) for row in m)+']' for m in mom)+']⟩\n'
  s+='theorem checked : table.check = true := by decide +kernel\n'
  s+='theorem positive : ∀ i < table.rows.length, ∀ j < table.rows.length, ∀ e, ∀ c < 200,\n  0 < table.value i j e c := table.sound checked\n'
  s+='end Kuramoto.Middle.HeavyControls.'+name+'\n'
  (out/(name+'.lean')).write_text(s)
  stat.append(dict(cell=idx,vertices=n,width_bits=w,tests=n*(n+1)*200,bytes=len(s.encode())))
 print('CERTIFIED generated',key,'cells',len(stat),'positive control proposals',sum(x['tests'] for x in stat),'bytes',sum(x['bytes'] for x in stat),flush=True)
 Path(f'controls-{key}-{start}-{stop}.json').write_text(json.dumps(stat,indent=1)+'\n')
 Path(f'lean/Kuramoto/Middle/{key}Controls.lean').write_text(''.join('import Kuramoto.Middle.HeavyControls.'+key+'C'+str(i)+'\n' for i in range(start,stop)))
 return stat
if __name__=='__main__':
 for k in sys.argv[1:]:
  key,*ab=k.split(':');emit(key,*map(int,ab))
