from m1_scalar import *

def ldl(A):
 n=len(A);L=[[Q(int(i==j)) for j in range(n)] for i in range(n)];ds=[]
 for j in range(n):
  ds.append(A[j][j]-sum(L[j][k]**2*ds[k] for k in range(j)))
  assert ds[-1]>0
  for i in range(j+1,n):L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*ds[k] for k in range(j)))/ds[j]
 assert all(A[i][j]==sum(L[i][k]*ds[k]*L[j][k] for k in range(n)) for i in range(n) for j in range(n))
 return L,ds

def vec(xs):return '!['+','.join(qr(x) for x in xs)+']'
def mat(A):return '!['+','.join(map(vec,A))+']'
for k,name in enumerate(D['names']):
 d=c.data('M1',name+'.json',c.dyadic)
 R=d['b']['Q'];C=[[Q(2)-x for x in row] for row in R]
 A=[[2*x-4*int(i==j) for j,x in enumerate(row)] for i,row in enumerate(C)]
 L,w=ldl(A)
 s='import Kuramoto.Near.M1Gram\n'+head
 s+=f'def gram{k} : Gram.Data 4 := ⟨{mat(A)},{mat(L)},{vec(w)}⟩\n'
 s+=f'theorem gram{k}_checked : Gram.check gram{k} = true := by decide +kernel\n'
 (out/f'M1GramData{k}.lean').write_text(s+end)
s=''.join(f'import Kuramoto.Near.M1GramData{k}\n' for k in range(15))+head
s+='def freeGram (d : Fin 15) : Gram.Data 4 := !['+','.join(f'gram{k}' for k in range(15))+'] d\n'
s+='theorem freeGram_checked (d : Fin 15) : Gram.check (freeGram d) = true := by\n  fin_cases d\n'+''.join(f'  · exact gram{k}_checked\n' for k in range(15))
(out/'M1Grams.lean').write_text(s+end)
print('CERTIFIED generated 15 exact Gram proposals, 240 matrix entries')
