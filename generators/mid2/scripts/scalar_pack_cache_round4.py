"""Untrusted exact mirror of the existing integer Pack operations."""
from functools import lru_cache
from math import comb
D=10**24
class Pack:
 __slots__=('z','mag')
 def __init__(self,z,mag):self.z=int(z);self.mag=int(mag)
 def __add__(a,b):return Pack(a.z+b.z,a.mag+b.mag)
 def __neg__(a):return Pack(-a.z,a.mag)
 def __sub__(a,b):return a+-b
 def __mul__(a,b):return Pack(a.z*b.z,a.mag*b.mag)
 def sq(a):return a*a
 def fourth(a):return a.sq().sq()
 def lean(a):return f'⟨{a.z},{a.mag}⟩'
def K(a):return Pack(a,abs(a))
def poly(u,a,c):
 return ((a*K(c[0])+u*K(c[1]))*a+u.sq()*K(c[2]))*a.sq()+(a*K(c[3])+u*K(c[4]))*(u.sq()*u)
@lru_cache(None)
def common(w):return Pack(1,1)+Pack(1<<(w+1),1)
@lru_cache(None)
def chart(w,zden,zl,zr):
 x=Pack(1<<(w+1),1);a=common(w);z=a*K(zl)+x*K(zr-zl);b=a*K(zden)
 h=b.sq()*K(4)+z.sq();c=b.sq()*K(4)-z.sq();v=b*z*K(4)
 return h.fourth(),c*v*(c.sq()-v.sq()),c.sq()*v.sq()
def rowcache(w,den,zden,zl,zr,label,sg,terms,ids,fee):
 x=Pack(1<<(w+1),1);a=common(w);o,p,q=chart(w,zden,zl,zr)
 A=(a*K(den)).fourth()*K(D)
 termpolys=[]
 for coefficients,width,weight,left,right in terms:
  u=a*K(left)+x*K(right-left);b=a*K(den)
  ap=[poly(u,b,c) for c in coefficients];dp=poly(u,b,width)
  termpolys.append((ap,dp,weight))
 out=[]
 for k in range(7):
  v=K(0)
  for ap,dp,wt in reversed(termpolys):
   xx=[int(k==i) for i in range(4)];zz=int(k==4)
   t=((ap[0]*K(xx[0])+ap[1]*K(xx[1]))+ap[2]*K(xx[2]))+ap[3]*K(xx[3])-dp*K(zz)
   v=t*K(wt)+v
  ic=-(ids[0]*int(k==1)+ids[1]*int(k==2)+ids[2]*int(k==3)+ids[3]*int(k==4))+(0 if label==0 else ids[label-1])*int(k==5)
  res=v*o+A*(o*K(ic)+q*K(ids[3]*int(k==5))+p*K(ids[4]*sg*int(k==5)))
  res=res+common(w).__mul__(K(den)).fourth()*K(D)*o*K(fee*int(k==6))
  out.append(res)
 return out

def dot(p,m):
 r=p[0]*K(m[0])
 for i in range(1,7):r=r+p[i]*K(m[i])
 return r

def accept(w,p):
 if p.mag >= 1<<w:return False
 # Balanced base digits must all be nonnegative. This is only proposal validation.
 radix=1<<(w+1);z=p.z
 for _ in range(13):
  v=z%radix
  if v >= 1<<w:return False
  z=(z-v)//radix
 return z==0
