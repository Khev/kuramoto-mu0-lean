"""CERTIFIED U1 central calculation using outward rational intervals."""
from interval import R
def f(x):return R(x)
def box(lo,hi):return f(lo).union(f(hi))
def rad(x):return box(-x,x)
def sup(x):return abs(R(x)).abs_upper()
def up(x):return x.upper()
def low(x):return x.lower()
def octic(q):return sum(c*q**(8-i) for i,c in enumerate([9,72,288,448,470,88,-208,-128,-15]))
from fractions import Fraction as F
ql=F('0.650569166944798');qu=F('0.650569166944800')
assert octic(ql)<0<octic(qu)
q=box(ql,qu)
a2=1-(1-q)**2/2; a1=2*(1-q*q); a0=2-2*(1+q)**2
# Rational sign brackets: the quadratic has exactly one positive root.
wl=F('1.39827813402044'); wu=F('1.39827813402048')
def wp(v):return a2*v*v+a1*v+a0
assert a2>0 and a0<0 and wl>0 and wp(wl)<0<wp(wu)
w=box(wl,wu)
x=2/(7+q);z=1-3*x;mu=x+2*z
assert mu>f('.69290770636958') and mu<f('.69290770636959')
l=1+q-(1-q)*w/2;la=1+q-l;lb=-(1+q)+(1-q)/w
b=-(2+(2-2*q)*l/w)/(2*lb**2+4*(1+q)*lb-(2-2*q)*(l+la+lb)/w)
a=1-b
h=a*l; c=b*la; d=b*lb; p=f('.775'); H=R(5); J=f('.7')
G=h-c-d
L=[(R(0),p),(h,c),(R(0),d),(-h,c)]
E=[(-1,0),(0,1),(1,0),(0,-1)]
X=[z,x,x,x]
T0=f('.0025')
ca=f('.71776');cb=f('-3.142');cw=R(40)
def mass(A,B,C,s):
 W=-A-B-C;Y=[W,A,B,C];X1=[m+s*t for m,t in zip(X,Y)]
 V=ca*(A+C)+cb*B; D=cw*(A-C)
 U=a+s*V;V2=1-U; r=w-s*D;t=w+s*D
 # active constraints g/s
 gmin=min(up(x*W+z*y-(z-x/2)*j+s*(W*y+j*j/2)) for y in (A,C) for j in (A,B,C))
 # tau/s
 na=1+h*h/a+c*c/b; nb=1+d*d/b
 ga=V*(-h*h/(U*a)+c*c/(V2*b))
 gb=V*d*d/(V2*b)
 vals=[]
 for u,sign in ((A,-1),(C,1)):
  vals.append(na*u+(x+s*u)*ga+2*h*u+(W+u/2)*J+(B+u/2)*G*w+(x-z+s*(B+u/2))*G*sign*D)
 vals.append(nb*B+(x+s*B)*gb-2*d*B+(A+C+B)*G/w+
             G*D/w*((x-z+s*(A+B/2))/r-(x-z+s*(C+B/2))/t))
 tauw=X1[0]*(1+p*p/V2+2*p+H)-mu*(2*p+H)+(X1[1]+X1[3])*H
 return max(up(u+f(".152")*abs(v)) for u,v in zip(vals,(W+A/2,W+C/2,R(0))))+14*min(0,gmin),tauw
def region(margin='.045',P0='-.001'):
 count=0;goal=f(margin);wgoal=f(P0)
 def rec(axes,spans,dep):
  nonlocal count
  Rg=[box(j,k) for j,k in axes]
  if low(abs(sum(Rg)))*f(spans[0])>T0:return
  y,wv=mass(*Rg,box(*spans))
  if y < -goal and wv<wgoal:
   count+=1;return
  assert dep<30,(axes,spans,y,wv)
  i=max(range(4),key=lambda k:axes[k][1]-axes[k][0] if k!=3 else (spans[1]-spans[0])*80)
  v=axes+[spans];a1,b1=v[i];mid=(a1+b1)/2
  for sec in ((a1,mid),(mid,b1)):
   v[i]=sec;rec(v[:3],v[3],dep+1)
 for i in range(3):
  for sign in (-1,1):
   axes=[(-F(1),F(1))]*3; axes[i]=(F(sign),F(sign))
   rec(axes,(F(0),F(1,400)),0)
 print('mass region leaves',count)

# multiplier constants in raw half-angle variable. Subscripts + and - refer to the forward and backward neighbours.
P=f('.000122')
K=R(-620)
UB=R(-330)
U0=R(140)
def cfg(V,r,t):
 U=a+V;Z=b-V
 Fd=[H,G*r,G/t,J];Bd=[H,J,G/r,G*t]
 Bs=[(Fd[i]+Bd[i])/2+2*e for i,e in enumerate([p,h,-d,h])]
 ep=[p,h-c,-d,h+c]
 kap=[Bs[i]-Fd[i]-2*ep[i] for i in range(4)]
 LL=[[m*n/U+j*k/Z for n,k in L] for m,j in L]
 ra0=f('.25')+h*h/a+c*c/b
 kap0=2*h+(J-G*w)/2-2*(h-c)
 def cube(u,ra,rb,rc):return (1+u)*(ra+rb*u*u+rc*u)
 kb=(cube(w,ra0,f('.25')+d*d/b,f('.75')+2*c*d/b)-ra0-x*kap0/(x-z))/(w**3)
 ra=f('.25')+LL[1][1];rb=f('.25')+LL[2][2];rc=f('.75')+2*LL[1][2]
 def delta(u):return u**3*kb-cube(u,ra,rb,rc)
 ba=K+delta(r);bc=-K-delta(t)
 k3=[R(0),K,kb,K];b3=[R(0),ba,R(0),bc]
 u=[R(0),U0-UB*r**4,UB,U0-UB*t**4]
 return Bs,kap,LL,k3,b3,u,Fd,Bd
def kernel(i,j,C):
 Bs,kap,LL,k3,b3,u,Fd,Bd=C
 # multiply by (1+p^2/4)(1+q^2/4)
 out=[[R(0) for j1 in range(8)] for i1 in range(8)]
 for k,first in ((i,True),(j,False)):
  for e,B0 in enumerate([0,0,Bs[k],b3[k],u[k]]):
   for s,t0,v in [(0,0,1),(0,2,f('.25')),(2,0,f('.25')),(2,2,f('.0625'))]:
    out[s+(e if first else 0)][t0+(0 if first else e)]+=B0*v
 T=[(1,0,-1),(0,1,1),(2,0,-kap[i]),(0,2,kap[j]),(3,0,-k3[i]),(0,3,k3[j])]
 a0,b0=E[i][0]-E[j][0],E[i][1]-E[j][1]
 def cross(k):return 2*(a0*L[k][0]+b0*L[k][1])
 D=[(0,0,int(i!=j)),(1,0,cross(i)),(0,1,-cross(j)),(2,0,LL[i][i]),(0,2,LL[j][j]),(1,1,-2*LL[i][j])]
 si=[(0,1,1),(1,0,-1),(1,2,f('.25')),(2,1,f('-.25'))]
 co=[(0,0,1),(2,0,f('-.25')),(0,2,f('-.25')),(2,2,f('.0625')),(1,1,1)]
 for L1,L2,sgn in ((T,si,1),(D,co,1)) if i==j else ((T,co,1),(D,si,-1)):
  for a1,b1,t1 in L1:
   for a2,b2,t2 in L2:out[a1+a2][b1+b2]+=sgn*t1*t2
 return out
def kernels(C):
 return [kernel(i,i,C) for i in range(4)],[kernel(i,(i+1)%4,C) for i in range(4)]
