"""Untrusted exact bilinear factor proposal generator for the actual M1 fields."""
from m1_fields import *
from math import lcm
from functools import lru_cache

@lru_cache(None)
def make(d,p):
 t=raw[d][p];x=t.x;O=t.O;j=t.j
 cs=C[d][p];v0,a,b,dd,de=cs
 vx,vy=t.v
 beta=x*x*t.b
 delta=x*x*de
 corners=[(c.a-Q(int(k==1)+int(k==3),2),Q(int(k==2))-c.a,Q(int(k==1)-int(k==3),2)) for k in range(4)]
 pay=[O*(c.m*beta-x*x*(v0+a*r+b*v+dd*e)+c.eps*x*x) for r,v,e in corners]
 ind=[O*int(j==k) for k in range(4)]
 Y=[t.p*int(j==k)-O*t.shift[k] for k in range(4)]
 source=c.data('M1',D['names'][d]+'.json',c.dyadic)
 R=source['b']['Q'];A=[[2*(2-v)-4*int(i==j) for j,v in enumerate(row)] for i,row in enumerate(R)]
 BY=[-4*Y[k]-sum(A[i][k]*Y[i] for i in range(4)) for k in range(4)]
 g=vx*vx+vy*vy
 L=pay+ind+[delta*O,t.q,4*t.p]+BY
 RR=ind+pay+[t.q,delta*O,t.p]+Y
 assert len(L)==len(RR)==15
 L +=[beta*O,O,t.torque*t.c,t.torque*t.s,t.c,t.s,g*t.c,g*t.s,t.c,t.s,
   2*vx*t.c,2*vx*t.s,2*vy*t.c,2*vy*t.s]+[-Q(14,10000)*ind[(k+2)%4] for k in range(4)]
 RR +=[-O,-beta*O,-t.s,t.c,t.torque*t.s,-t.torque*t.c,-t.c,-t.s,-g*t.c,-g*t.s,
  vx*t.c,vx*t.s,vy*t.c,vy*t.s]+ind
 assert len(L)==len(RR)==33
 assert max(f.degree() for f in L+RR)<=16
 def clear(rows):
  den=lcm(*(int(q.q) for f in rows for q in f))
  return den,[[int(q*den) for q in f] for f in rows]
 return L,RR,*clear(L),*clear(RR)

def emit(d,p):
 L,R,dl,il,dr,ir=make(d,p)
 s='import Kuramoto.Near.M1PairSound\n'+head
 s+=f'namespace Factors{d}_{p}\n'
 def ints(rows):return '['+','.join('['+','.join(map(str,f))+']' for f in rows)+']'
 defs=f'def dl : ℤ := {dl}\ndef dr : ℤ := {dr}\n'
 defs+=f'def left : List (List ℤ) := {ints(il)}\ndef right : List (List ℤ) := {ints(ir)}\n'
 ihead=s.replace('import Kuramoto.Near.M1PairSound','import Kuramoto.Near.M1Bilinear')
 (out/f'M1FactorInts{d}_{p}.lean').write_text(ihead+defs+f'end Factors{d}_{p}\n'+end)
 s=s.replace('import Kuramoto.Near.M1PairSound',f'import Kuramoto.Near.M1PairSound\nimport Kuramoto.Near.M1FactorInts{d}_{p}')
 for side,denn in [('left','dl'),('right','dr')]:
  s+=f'theorem {side}_match (k : Fin 33) : Bilinear.coeffCheck ((Factor.{side} {d} {p}).getD k.val []) ({side}.getD k.val []) {denn} = true := by\n  fin_cases k <;> decide +kernel\n'
 s+=f'def certificate : FactorCertificate {d} {p} := ⟨dl,dr,(left.getD · []),(right.getD · []),left_match,right_match⟩\n'
 s+=f'end Factors{d}_{p}\n'+end
 (out/f'M1FactorData{d}_{p}.lean').write_text(s)
 print('CERTIFIED generated',d,p,'max denom bits',max(dl.bit_length(),dr.bit_length()),flush=True)
if __name__=='__main__':
 emit(int(sys.argv[1]),int(sys.argv[2]))
