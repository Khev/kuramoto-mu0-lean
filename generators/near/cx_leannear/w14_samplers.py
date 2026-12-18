"""Exact rational price proposals from the full, unshifted signed fields."""
import sys,json
sys.dont_write_bytecode=True
from w14_exact_helpers import *
from functools import cache
from math import lcm
raw_index={r['name']:r['index'] for r in json.load(open('w14-exact-index.json'))}
hom_aliases=json.load(open('../cx_leanmid/field-aliases.json'))['W14']
@cache
def proposed(name,k,e,j):
 if name in raw_index:return patch(signed('W14',name),k,e,j)
 d=hom('W14',name);x=e*P([d.K[k],d.K[k+1]-d.K[k]])
 b,t,A,p,q=interp(d,j,e,k)
 def low(p):return P([Q(int((p[i]*D).floor()),D) for i in range(5)])
 def high(p):return P([Q(int((p[i]*D).ceil()),D) for i in range(5)])
 a=[low(x*x*(m*b-y+q*d.H*d.H)) for y in A];dd=high(x*x*q)
 row=(P([]),P([]),a,P([]),dd,[],[])
 return NS(row=row,lo=int(x[0]*1000),hi=int(x(1)*1000),endpointDen=1000,j=j)
def base_ref(name):
 return ('W14RawBases.B'+str(raw_index[name]),'xs0') if name in raw_index else ('W14Dense.'+hom_aliases[name],'xs')
@cache
def source(name):return (signed if name in raw_index else hom)('W14',name)
def reserve_scale(W):return lcm(*(int(source(decode('W14',key)[0]).res.denominator) for row in W for key in row if not auxiliary(key) and decode('W14',key)[0] in raw_index))
def parts(W):
 keys=set(key for row in W for key in row if not auxiliary(key))
 return sorted({Q(0),cap}|{x for key in keys for x in source(decode('W14',key)[0]).K if x<cap})
def specs(W,a,b):
 den=1;rs=[]
 for row in W:
  terms=[]
  for key,wt in sorted(row.items()):
   if auxiliary(key):continue
   name,d,sg,t,th=decode('W14',key);assert th is None
   k=next(k for k in range(len(d.K)-1) if d.K[k]<=a<b<=d.K[k+1])
   l=(a-d.K[k])/(d.K[k+1]-d.K[k]);h=(b-d.K[k])/(d.K[k+1]-d.K[k])
   den=lcm(den,int(l.denominator),int(h.denominator));terms.append((name,k,sg,t,wt,l,h))
  rs.append(terms)
 return den,rs

def identities(row,scale,e):
 z=[row.get(k,0)*scale for k in ids]
 z[3]+=sum(wt*scale*source(decode('W14',key)[0]).res for key,wt in row.items() if not auxiliary(key) and decode('W14',key)[0] in raw_index)
 if e:
  for key,to in shift.items():z[ids.index(to)]+=row.get(key,0)*scale
 assert all(x.denominator==1 if hasattr(x,'denominator') else True for x in z)
 return list(map(int,z))

def tables(W,a,b,scale):
 """Numerators O*eval from the actual proposed price polynomials, all signs."""
 z=P([a,b-a]);chart0=chart(0,z);O=chart0.O;out=[]
 _,rs=specs(W,a,b)
 for ch in range(8):
  e=(-1)**(ch%2);label=e*(ch//2)%4
  ends=[]
  for end in [0,1]:
   rows=[]
   for row,tt in zip(W,rs):
    F=[P([]) for _ in range(6)]
    for name,k,sg,t,wt,l,h in tt:
     perm=[(sg*j+t)%4 for j in range(4)];pp=proposed(name,k,sg*e,perm[label]);u=P([l,h-l])
     for j in range(4):F[j]+=wt*scale*pp.row[2][perm[j]](u)*O
     F[4]-=wt*scale*pp.row[4](u)*O
    ii=identities(row,scale,end)
    for j in range(1,4):F[j]-=ii[j-1]*O
    F[4]-=ii[3]*O
    F[5]+=(ii[label-1]*O if label else P([]))+ii[3]*chart0.q+ii[4]*e*chart0.p
    assert max(f.degree() for f in F)<=12
    rows.append(F)
   ends.append(rows)
  out.append(ends)
 return out

def splitparts(W,M,scale,a,b,depth=0):
 TT=tables(W,a,b,scale);allgood=True
 for ch,ends in enumerate(TT):
  for e,rows in enumerate(ends):
   B=[bern(12)*matrix(row,12) for row in rows]
   for i in range(len(rows)):
    for j in range(i,len(rows)):
     f=B[i]*QM(6,1,[M[d,2*j+e] for d in range(6)])+B[j]*QM(6,1,[M[d,2*i+e] for d in range(6)])
     if min(f)<=Q(1,D):allgood=False;break
    if not allgood:break
   if not allgood:break
  if not allgood:break
 if allgood:yield a,b;return
 assert depth<22,('unresolved price sign',depth,a,b,ch,e,i,j,min(f))
 c=(a+b)/2
 yield from splitparts(W,M,scale,a,c,depth+1)
 yield from splitparts(W,M,scale,c,b,depth+1)
