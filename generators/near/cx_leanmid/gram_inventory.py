"""Read-only pinned inventory, exact LDL proposals for all homogeneous middle bases."""
import sys,json,hashlib
sys.dont_write_bytecode=True
sys.path.insert(0,'../ax_g1b/unified')
from fields import *
from kernels import names
KEYS='L31 L38 L50 L75 H25 H31 H38 H106 CAPS U106 W14'.split()
def ldl(A):
 n=len(A);L=[[Q(int(i==j)) for j in range(n)] for i in range(n)];d=[]
 for j in range(n):
  d.append(A[j][j]-sum(L[j][k]**2*d[k] for k in range(j)))
  assert d[-1]>0
  for i in range(j+1,n):L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*d[k] for k in range(j)))/d[j]
 assert all(A[i][j]==sum(L[i][k]*d[k]*L[j][k] for k in range(n)) for i in range(n) for j in range(n))
 return L,d
if __name__=='__main__':
 inv={};unique={}
 for key in KEYS:
  rows=[]
  for f in names(key):
   if not f.startswith(('test/','r3/f/')):continue
   D=hom(key,f)
   for A in (D.G,D.S):ldl(A)
   digest=hashlib.sha256(json.dumps([[str(x) for x in row] for A in (D.G,D.S) for row in A]).encode()).hexdigest()
   unique.setdefault(digest,(key,f))
   rows.append((f,len(D.G),len(D.S),digest))
  inv[key]=rows
 print('CERTIFIED exact rational LDL proposals',len(unique),'distinct Gram pairs',sum(map(len,inv.values())),'names')
 Path('gram-inventory.json').write_text(json.dumps(inv,indent=1)+'\n')
