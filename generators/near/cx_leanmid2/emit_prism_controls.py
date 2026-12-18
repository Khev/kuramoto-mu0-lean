"""Exact proposals for scalar controls reconstructed from the actual emitted signed rows."""
import sys,time,json
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
from scalar_inventory import *
from signed_helpers import patch
from math import lcm
from functools import cache

@cache
def exact_column(key,k,i):
 size,n,deg,end=shape(key,0)
 if auxiliary(k):return column(key,k,i,0,0,0)
 _,D,s,t,th=decode(key,k)
 assert not hasattr(D,'Z') and th is None
 perm=[(s*r+t)%4 for r in range(4)]
 u=P([-D.K[i],1])/(D.K[i+1]-D.K[i]);B=QM(size*8,n)
 for a in range(8):
  e=(-1)**(a%2);r=e*(a//2)%4
  ps=patch(D,i,s*e,perm[r]);f=ps.row
  fs=[f[2][p] for p in perm]+[-f[4]-D.res,P([])]
  for c,fun in enumerate(fs):
   g=fun(u);assert g.degree()<=deg
   for d in range(max(0,g.degree())+1):B[a*size+d,c]=g[d]
  B[a*size+deg+2,5]=D.res
 return B

def exact_tables(key,W):
 keys=weights(W,3,ids);size,n,deg,end=shape(key,0)
 events={Q(0):[],end:[]}
 for k in keys:
  K=(Q(0),end) if auxiliary(k) else decode(key,k)[1].K
  for i,x in enumerate(K):
   if x<end:events.setdefault(x,[]).append((k,i))
 current={};TT=[QM(8*size,n) for _ in W];K=sorted(events)
 for x,y in zip(K,K[1:]):
  for k,i in events[x]:
   B=exact_column(key,k,i);delta=B-current[k] if i else B;current[k]=B
   for r,w in enumerate(W):
    if k in w:TT[r]+=w[k]*delta
  yield x,y,[QM(t) for t in TT]

def ilist(xs):return '['+','.join(map(str,xs))+']'
def hx(x):return ('(-0x'+hex(-x)[2:]+')') if x<0 else hex(x)
def encode(v,w):return sum(x<<((w+1)*i) for i,x in enumerate(v)),sum(abs(x) for x in v)

def convert(TT,x,y):
 B=basis(x,y,3,0)
 return [QM([v for a in range(8) for v in (B*QM([t.tolist()[r] for r in range(a*6,(a+1)*6)])).tolist()]) for t in TT]

def valid(AA,MM):
 for M in MM:
  Z=[t*M for t in AA]
  if any(Z[i][c,2*k+e]+Z[k][c,2*i+e]<=0 for i in range(3) for k in range(i,3) for e in range(2) for c in range(96)):return False
 return True

def subparts(TT,MM,x,y,depth=0):
 AA=convert(TT,x,y)
 if valid(AA,MM):
  yield x,y,AA
 else:
  assert depth<20,(depth,x,y)
  m=(x+y)/2
  yield from subparts(TT,MM,x,m,depth+1)
  yield from subparts(TT,MM,m,y,depth+1)
