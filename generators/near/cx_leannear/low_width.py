"""Untrusted conservative packed-width proposal; Lean still accepts every sign."""
D=10**24
def basis_magnitudes(den,zden,zl,zr,label,sg,terms,ids,plain,qcoeff):
 a=2;zm=a*abs(zl)+abs(zr-zl);bm=a*zden;h=4*bm*bm+zm*zm;c=h;v=4*bm*zm
 o=h**4;p=c*v*(c*c+v*v);q=c*c*v*v;A=(a*den)**4*D
 total=[0]*7
 for coeff,width,weight,left,right in terms:
  u=a*abs(left)+abs(right-left);b=a*den
  val=lambda cs:sum(abs(int(x))*u**i*b**(4-i) for i,x in enumerate(cs))
  for k in range(4):total[k]+=val(coeff[k])*abs(weight)
  total[4]+=val(width)*abs(weight)
 for k in range(7):
  ic=-(ids[0]*int(k==1)+ids[1]*int(k==2)+ids[2]*int(k==3)+ids[3]*int(k==4))+(0 if label==0 else ids[label-1])*int(k==5)
  total[k]=total[k]*o+A*(o*abs(ic)+q*abs(ids[3]*int(k==5))+p*abs(ids[4]*sg*int(k==5)))+A*(o*abs(plain[k])+q*abs(qcoeff[k]))
 return total
