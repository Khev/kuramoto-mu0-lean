from e3price import *
from mpmath import mp
mp.dps=80
def mat(A):
    return mp.matrix([[mp.mpf(int(x.p))/int(x.q) for x in r] for r in A])
def fl(T):return int(mp.nint(T))
def make(k):
 d=data('E3','outer/'+k+'.json')
 G,S=grams(d,rat('1e-7'),True)
 A=mp.cholesky(mat(G));C=mp.cholesky(mat(S))
 n=10**15
 t=fl(n*A[1,1]/(1+A[0,0]))
 g=n*n+t*t
 Z=211*10**16*int(a.q)
 D=g*Z
 assert D**2%den==0
 def mk(M):
    return [[Q(fl(M[i,j]*D),D) for j in range(M.cols)] for i in range(M.rows)]
 A,C=mk(A),mk(C)
 A[0][0],A[1][1]=Q(n*n-t*t,g),Q(2*n*t,g)
 def p(x,m):
    assert all((z*m).q==1 for z in x)
    return '['+','.join(str(int(z*m)) for z in x)+']'
 def row(x):return '(fun i => (['+','.join(p(z,D) for z in x)+'] : List Poly).getD i [])'
 body='';xs=[]
 for j in range(4):
    x=P([0,1]);f=chart(j,x)
    b,t,_,_,_,z,q=[P([rat(v[j]) for v in r]) for r in d['P']]
    t-=x;q=-q
    E,H=features(j,x,G,S)[::2]
    v,u=([sum(Y[i][r]*X[i] for i in range(len(X))) for r in range(len(X))] for X,Y in [(E,A),(H,C)])
    L=B[k][0][j]
    ajs=[(L[4]+L[i])*x*x+q*rat('0.0101')**2 for i in range(4)]
    F=[(m*b-i)*f.O for i in ajs]+[z*f.O,q*f.O]
    J=[int(j==i)*f.O for i in range(4)]+[f.p,f.q]
    y=factors(f,18,'strict',b,t,v,v,F,J,[w*f.O for w in u],[w*f.O for w in u])
    xs.append(y)
    p2=lambda x:p(x,D**2)
    body+=f'def p{j} : Chart := ⟨{j},{D},⟨'+','.join([p2(b),p2(t),'!['+','.join(map(p2,ajs))+']',p2(z),p2(q),row(v),row(u)])+'⟩⟩\n'
 return body,xs
@cache
def inv(n):return bern(n).inv()
def tri(T,k):
 T=integer(inv(18)*T*inv(18).transpose())
 A=ZM(37,19)
 for i in range(19):
    for j in range(19):A[i+j,j]=T[i,j]*k**(i+j)*1000**(36-i-j)
 return transform(36)*A*transform(18,Q(1)).transpose()
def tt(a,b,k):return tree([tri(t,k) for t in (a.left*b.right,a.full*b.other)])
def emitcone(k,probe=False):
 body,xs=make(k)
 s='import Kuramoto.Near.Cone\nnamespace Kuramoto.Near.Cone.C'+k+'''
open Kuramoto.Near.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''+body
 n=0;counts=[]
 for i in range(4):
    for j in range(4):
        for z in (829,-829):
            t=tt(xs[i],xs[j],z)
            nm=f'{i}_{j}_'+('a' if z>0 else 'b')
            counts.append(t.count('tip'))
            if probe and n>=2:continue
            s+=f'def t{nm} : Tree := {t}\ntheorem h{nm} : tested 2150 ({z}) p{i} p{j} t{nm} = true := by decide +kernel\n'
            n+=1
 print(k,sum(counts),min(counts),max(counts),counts[:2],flush=True)
 (out/('C'+k+'.lean')).write_text(s+'end Kuramoto.Near.Cone.C'+k+'\n')
if __name__=='__main__':
 for k in sys.argv[1:]:emitcone(k,True)
