from fractions import Fraction as F
from pathlib import Path
m=F('0.264');M=F('0.6929077');y=F(24717,25000);z=F(86151,100000)
def p(x,t,k):
 a=F(12,25)+x/25;r=(1+t)/2
 da=(1-a)*y*y+a*(z+1)**2;db=(1-a)*(y+1)**2+a*z*z;dj=(1-a)*(y-1)**2+a*z*z;dn=(1-a)*y*y+a*(z-1)**2
 U=m*(db+dj)-M*db+2*k*db;V=m*(dj-db)+k*(dn-da);W=(2*m-M)*da+F(2,125)+k*(da+dn)
 return -(U+V*r+W*r*r)
def coeff(k):
 out=[]
 for x in [F(0),F(1)]:
  A=p(x,F(0),k);B=(p(x,F(1),k)-p(x,F(-1),k))/2;C=(p(x,F(1),k)+p(x,F(-1),k)-2*A)/2
  out.append([A,B,C])
 return [out[0],[a-b for a,b in zip(out[1],out[0])]]
def fs(x):return f'({x.numerator}/{x.denominator})'
s='''import Kuramoto.Near.U1StarData
import Kuramoto.Kernel.RationalChecker
namespace Kuramoto.Near.Ultra.Star
open Finset Kuramoto.Kernel.Bernstein
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
'''
for i,k in enumerate([F(0),m]):
 c=coeff(k)
 s+=f'def coeff{i} (i j : ℕ) : ℚ := if i=0 then !['+','.join(fs(a) for a in c[0])+'] j else if i=1 then !['+','.join(fs(a) for a in c[1])+'] j else 0\n' # vector j expects Fin! use match j instead
 s=s[:s.rfind('def coeff')]+f'def coeff{i} (i j : ℕ) : ℚ :=\n  if i=0 then '+ ' else '.join(f'if j={j} then {fs(a)}' for j,a in enumerate(c[0]))+' else 0\n  else if i=1 then '+ ' else '.join(f'if j={j} then {fs(a)}' for j,a in enumerate(c[1]))+' else 0\n  else 0\n'
 s+=f'theorem checked{i} : check true 1 2 (ratTensorConvert 1 2 coeff{i}) .leaf = true := by decide +kernel\n'
 s+=f'''theorem bernstein{i} {{a r : ℝ}} (ha : 12/25 ≤ a ∧ a ≤ 13/25) (hr : 1/2 ≤ r ∧ r ≤ 1) :
    dPoly (da a) (db a) (dj a) (dn a) {fs(k)} (1/125) r < 0 := by
  have hx : 25*(a-12/25) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith only [ha.1,ha.2]
  have hy : 2*r-1 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith only [hr.1,hr.2]
  have h := check_polynomial_sound true 1 2 coeff{i} .leaf checked{i} hx hy
  change 0 < _ at h
  have he : (∑ k ∈ range (1+1), ∑ l ∈ range (2+1), (coeff{i} k l:ℝ)*(25*(a-12/25))^k*(2*r-1)^l) =
      -dPoly (da a) (db a) (dj a) (dn a) {fs(k)} (1/125) r := by
    norm_num [sum_range_succ,coeff{i},dPoly,dU,dV,dW,da,db,dj,dn,dDa,dDb,dDj,dDn,yD,zD,cap,floor]
    <;> ring
  rw [he] at h
  linarith only [h]
'''
s+='end\nend Kuramoto.Near.Ultra.Star\n'
Path('lean/Kuramoto/Near/U1StarBernstein.lean').write_text(s)
print('CERTIFIED emitted two exact tensor Bernstein checks')
