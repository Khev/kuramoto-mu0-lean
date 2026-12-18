import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
from math import lcm

def target_prisms(key,names):
 orders=((0,3,1,2),(0,3,2,1),(0,2,3,1))
 for name in names:
  d=data(key,name+'.tree');L,H=map(rat,d['width']);l,h=map(rat,d['mass'])
  def rec(C,t,order,path):
   if isinstance(t,dict):
    i,j=t['edge'];mid=tuple((a+b)/2 for a,b in zip(C[i],C[j]))
    for r,ch in zip([i,j],t['children']):
     E=C.copy();E[r]=mid
     yield from rec(E,ch,order,path+str(r))
   else:
    assert len(t)==3
    V=[[[FOURTH+u*x for x in v]+[z*z,1] for u,z in product((l,h),(L,H))] for v in C]
    yield name,order,path,V,L,H,t
  for i,o in enumerate(orders):
   yield from rec([tuple(1-Q(4*int(j in o[:k]),k) for j in range(4)) for k in (1,2,3)],d['roots'][str(i)],i,'')

def angular_tables(key,W):
 size,n,deg,end=shape(key,0)
 keys=weights(W,3,ids);events={Q(0):[],end:[]}
 for k in keys:
  K=(Q(0),end) if auxiliary(k) else decode(key,k)[1].K
  for i,x in enumerate(K):
   if x<end:events.setdefault(x,[]).append((k,i))
 current={};T=[QM(size*8,n) for _ in W];knots0=sorted(events)
 for x,y in zip(knots0,knots0[1:]):
  for k,i in events[x]:
   B=column(key,k,i,0,0,0);delta=B-current[k] if i else B;current[k]=B
   for r,w in enumerate(W):
    if k in w:T[r]+=w[k]*delta
  yield x,y,T
if __name__=='__main__':
 for name,order,path,V,L,H,W in target_prisms('W11',['k6']):
  tables=list(angular_tables('W11',W));print(name,order,path,len(tables),flush=True)
