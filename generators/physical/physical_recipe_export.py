"""CERTIFIED untrusted typed Fourier recipe reconstruction.
No archival label is a proof: exact collected raw coefficients must agree.
"""
from fractions import Fraction as Q
from itertools import product
from ast import literal_eval
import re,math,itertools

def integer(n):return str(n) if n>=0 else '('+str(n)+')'
def rat(x):
 x=Q(x);return f'({integer(x.numerator)}:ℚ)' if x.denominator==1 else f'({x.numerator}/{x.denominator}:ℚ)'
def il(xs):return '['+','.join(map(integer,xs))+']'
def coord(k,ms):return (k,tuple(ms[:2]) if k=='n' else (),tuple(ms[2:] if k=='n' else ms))
def X(*ms):return ('x',(),tuple(ms))
def N(a,b,*ms):return ('n',(a,b),tuple(ms))
def rc(c):
 k,ab,ms=c;return '.vertex '+il(ms) if k=='x' else '.edge '+integer(ab[0])+' '+integer(ab[1])+' '+il(ms)
def canon(c):
 k,ab,ms=c;return k,min((tuple(sorted(s*x for x in ab)),tuple(sorted(s*x for x in ms if x))) for s in [-1,1])
def scale(z,f):return [(Q(z)*c,a) for c,a in f]
def local(k,f):return [(c,(a[0],a[1],(-k,k)+a[2])) for c,a in f]
def const(z):return [(Q(z),X())]
def invariant(k):return [(Q(1),X(-k,k))]
def sqrt_up(q,den=10**8):
 q=Q(q);a=math.isqrt(q.numerator*den*den//q.denominator);return Q(a+(Q(a*a,den*den)<q),den)
class G:
 def __init__(self,expr,fn):self.expr=expr;self.fn=fn
 def form(self,i,j):return self.fn(i,j)
 def restrict(self,ids):return G('.restrict ['+','.join(map(str,ids))+'] ('+self.expr+')',lambda i,j:self.form(ids[i] if i<len(ids) else 0,ids[j] if j<len(ids) else 0))
 def cut(self,n):return G(f'.cut {n} ({self.expr})',lambda i,j:self.form(i,j) if i<n and j<n else [])
 def scaled(self,z):return G(f'.scale {rat(z)} ({self.expr})',lambda i,j:scale(z,self.form(i,j)))
 def add(self,b):return G('.add ('+self.expr+') ('+b.expr+')',lambda i,j:self.form(i,j)+b.form(i,j))
 def collapsed(self):return G('.collapse ('+self.expr+')',lambda i,j:collapse_form(self.form(i,j)))
 def loc(self,k,upper,bd):
  return G(('.upper ' if upper else '.lower ')+integer(k)+' ('+self.expr+')',lambda i,j:scale(bd,self.form(i,j))+scale(-1,local(k,self.form(i,j))) if upper else local(k,self.form(i,j))+scale(-bd,self.form(i,j)))
class S:
 def __init__(self,expr,form):self.expr=expr;self.form=form
 def scaled(self,z):return S(f'.scale {rat(z)} ({self.expr})',scale(z,self.form))
 def add(self,b):return S(f'.add ({self.expr}) ({b.expr})',self.form+b.form)
 def loc(self,k,upper,bd):return S(('.localUpper ' if upper else '.localLower ')+integer(k)+' ('+self.expr+')',scale(bd,self.form)+scale(-1,local(k,self.form)) if upper else local(k,self.form)+scale(-bd,self.form))
 def collapsed(self):return S('.collapse ('+self.expr+')',collapse_form(self.form))
def constant(z):return S('.base (.constant '+rat(z)+')',const(z))
def diagonal(g,i):return S(f'.diagonal ({g.expr}) {i}',g.form(i,i))
def phase(fs):
 return G('.base (.atom (.phase ['+','.join(il(f) for f in fs)+']))',lambda i,j:[(Q(1),X(*[-x for x in fs[i] if i<len(fs)],*fs[j]))])
def atom(kind,fs,comp=False,par=1):
 if kind=='phase':return phase(fs)
 if kind=='polynomial':
  expr='.polynomial ['+','.join('['+','.join('('+rat(c)+','+il(ms)+')' for c,ms in f)+']' for f in fs)+']'
  return G(expr,lambda i,j:[(c*d,X(*[-x for x in a],*b)) for c,a in fs[i] for d,b in fs[j]])
 if kind=='capacity':features='['+','.join('⟨'+integer(a)+','+integer(b)+','+il(ms)+'⟩' for a,b,ms in fs)+']';expr='.base (.atom (.capacity '+str(comp).lower()+' '+str(par==-1).lower()+' '+features+'))'
 else:
  features='['+','.join('⟨'+integer(k)+','+il(ms)+'⟩' for k,ms in fs)+']';expr=('.diagonal ' if kind=='diagonal' else '.base (.atom (.'+kind+' ')+features+('' if kind=='diagonal' else '))')
 def entry(i,j):
  if kind=='capacity':
   a,b,m=fs[i];c,d,n=fs[j];ms=tuple(-x for x in m)+n
   def e(c,d):return [(Q(1),X(c-a,d-b,*ms)),(-Q(1),N(c-a,d-b,*ms))] if comp else [(Q(1),N(c-a,d-b,*ms))]
   return scale(Q(1,2),e(c,d))+scale(Q(par,2),e(d,c))
  a,m=fs[i];b,n=fs[j];ms=tuple(-x for x in m)+n
  if kind=='node':return [(Q(1),X(b-a,*ms))]
  if kind=='degree':return [(Q(1),N(b-a,0,*ms)),(-Q(6929,10000),X(b-a,*ms))]
  f=[(Q(1,2),N(b-a+1,-1,*ms)),(Q(1,2),N(b-a-1,1,*ms))]
  return f+ [(-Q(1,2),N(1-a,b-1,*ms)),(-Q(1,2),N(-1-a,b+1,*ms))] if kind=='hessian' else f
 return G(expr,entry)

def collapse_form(f):
 out=[]
 for z,c in reversed(f):
  at=next((i for i,(w,d) in enumerate(out) if canon(c)==canon(d)),None)
  if at is None:
   if z:out.insert(0,(z,c))
  else:
   w,d=out[at]
   if z+w:out[at]=(z+w,d)
   else:out.pop(at)
 return out

def independent_gram(n,fs,factor=Q(1)):
 ex='['+','.join('['+','.join('('+rat(z)+','+il(p)+','+il(ms)+')' for z,p,ms in f)+']' for f in fs)+']'
 def form(i,j):
  return scale(factor,collapse_form([(z*w,X(*[b-a for a,b in zip(p,q)],*[-a for a in ms],*ns)) for z,p,ms in fs[i] for w,q,ns in fs[j]]))
 return G('.independent ⟨'+str(n)+','+ex+','+rat(factor)+'⟩',form)

def exterior_gram(k,features):
 perms=list(itertools.permutations(range(k)))
 fs=[[(Q((-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))),tuple(I[p[i]] for i in range(k)),()) for p in perms] for I in features]
 return independent_gram(k,fs,Q(1,math.factorial(k)))

def weighted_gram(kind,n,fs,factor=Q(1)):
 ex='['+','.join('['+','.join('⟨'+rat(z)+','+integer(a)+','+integer(b)+','+il(p)+','+il(ms)+'⟩' for z,a,b,p,ms in f)+']' for f in fs)+']'
 def form(i,j):
  f=[]
  for z,a,b,p,ms in fs[i]:
   for w,c,d,q,ns in fs[j]:
    x,y=c-a,d-b;rest=tuple(v-u for u,v in zip(p,q))+tuple(-a for a in ms)+tuple(ns)
    if kind=='unit':f.append((z*w,X(x,y,*rest)))
    elif kind=='edge':f.append((z*w,N(x,y,*rest)))
    else:f.extend([(z*w,X(x,y,*rest)),(-z*w,N(x,y,*rest))])
  return scale(factor,collapse_form(f))
 return G('.weighted ⟨.'+kind+','+str(n)+','+ex+','+rat(factor)+'⟩',form)

def conditional_gram(kind,total,ids):
 ff=[('b',('p',k,r),ell) for k in (0,1,-1,2,-2) for r in range(-4,5) for ell in range(-2,3)]+[('b',('h',0,k),ell) for k in (0,2,-2) for ell in range(-2,3)]+[('common',a,b,k) for a,b in product(range(-1,2),repeat=2) for k in (0,2,-2)]
 gg=[f for f in ff if (sum(f[1][1:])+f[2] if f[0]=='b' else sum(f[1:]))==total]
 gg=[f for f in gg if not(kind=='hessian' and f[0]=='b' and f[1][0]=='p' and f[1][1]==0)]
 fs=[]
 for ix in ids:
  f=gg[ix];assert f[0]=='b' and f[1][0]=='p';fs.append((f[1][1],f[1][2],f[2]))
 def form(i,j):
  k,r,t=fs[i];l,z,u=fs[j];ms=(-r,z,u-t)
  return [(Q(1),N(l-k,0,*ms)),(-Q(6929,10000),X(l-k,*ms))] if kind=='degree' else [(Q(1,2),N(l-k+1,-1,*ms)),(Q(1,2),N(l-k-1,1,*ms)),(-Q(1,2),N(-k+1,l-1,*ms)),(-Q(1,2),N(-k-1,l+1,*ms))]
 ex='['+','.join('⟨'+integer(k)+',['+integer(r)+'],'+integer(ell)+'⟩' for k,r,ell in fs)+']'
 return G('.sampledMarked ⟨.'+kind+','+ex+',1⟩',form)

class Export:
 def __init__(self,raw,box,branch):
  self.raw=raw;self.box={1:tuple(map(Q,box[0])),2:tuple(map(Q,box[1])),4:tuple(map(Q,box[2]))};self.box.update({int(k):(Q(a),Q(z)) for k,a,z in branch});self.lookup={canon(coord(k,m)):i+3 for i,(k,m) in enumerate(raw['names'])};self.lookup[canon(X())]=2;self.grams={};self.scalars={};self.failures={}
 def bd(self,k):return self.box.get(k,(Q(0),Q(1)))
 def archived_interval(self,k):
  if k==4:return 1-Q(self.raw['spec']['dhi']),1-Q(self.raw['spec']['delta'])
  row=next((e for label,e in self.raw['ineq'] if label=='interval product/'+str(k)),None)
  if row is None:return self.bd(k)
  d=self.archive(row);r=self.read(X(-k,k));r2=self.read(X(-k,k,-k,k));z=-d[r2];total=d.get(r,Q(0))/z;prod=-d.get(2,Q(0))/z;disc=total*total-4*prod
  assert disc>=0;root=Q(math.isqrt(disc.numerator),math.isqrt(disc.denominator));assert root*root==disc
  return (total-root)/2,(total+root)/2
 def broader_local(self,s,k,upper,end):
  delta=end-self.bd(k)[1] if upper else self.bd(k)[0]-end
  assert delta>=0,('interval not included',k,self.bd(k),end)
  a=s.loc(k,upper,self.bd(k)[upper])
  return a if not delta else a.add(s.scaled(delta))
 def broader_secant(self,k,lo,hi):
  a,b=self.bd(k);assert lo<=a and b<=hi
  s=S('.base (.secant '+integer(k)+')',scale(a+b,invariant(k))+scale(-1,local(k,invariant(k)))+const(-a*b))
  if a!=lo:s=s.add(S('.base (.upper '+integer(k)+')',const(b)+scale(-1,invariant(k))).scaled(a-lo))
  if b!=hi:s=s.add(S('.base (.lower '+integer(k)+')',invariant(k)+const(-a)).scaled(hi-b))
  if (a-lo)*(hi-b):s=s.add(constant((a-lo)*(hi-b)))
  return s
 def times_invariant(self,s,k):
  a=self.bd(k)[0];assert a>=0
  return s.loc(k,False,a) if not a else s.loc(k,False,a).add(s.scaled(a))
 def invariant_product_bound(self,ks,upper):
  if not ks:return constant(0),Q(1)
  k,*tail=ks;a,b=self.bd(k);bound=b if upper else a;assert bound>=0
  rest,B=self.invariant_product_bound(tail,upper)
  factor=S('.base (.'+('upper ' if upper else 'lower ')+integer(k)+')',const(b)+scale(-1,invariant(k)) if upper else invariant(k)+const(-a))
  for j in tail:factor=self.times_invariant(factor,j)
  return rest.scaled(bound).add(factor),bound*B
 def coordinate_bound(self,c,C,sign):
  ms=c[2];paired=all(ms.count(k)==ms.count(-k) for k in ms);ks=[k for k in ms if k>0]
  if paired and c[0]=='x':
   if sign==1 and C>=0:return self.nonnegative_coord(c).add(constant(C))
   s,B=self.invariant_product_bound(ks,sign==-1);delta=C-B if sign==-1 else B+C
   if delta>=0:return s if not delta else s.add(constant(delta))
  if paired and c[0]=='n' and c[1]==(0,0):
   if sign==1:
    if C>=0:return self.nonnegative_coord(c).add(constant(C))
    lower,A=self.invariant_product_bound(ks,False);mu=Q(6929,10000)
    if mu*A+C>=0:
     s=diagonal(atom('degree',[(0,())]),0)
     for k in ks:s=self.times_invariant(s,k)
     return s.add(lower.scaled(mu)).add(constant(mu*A+C))
   else:
    try:
     s=self.coordinate_bound(X(*ms),C,-1);half=tuple(k for k in ms if k>0);gap=diagonal(atom('capacity',[(0,0,half)],True),0)
     return s.add(gap)
    except (ValueError,AssertionError):pass
  assert C>=0,('unproved positive lower',c,C)
  return self.amplitude(c,C,sign==-1)
 def read(self,c):
  key=canon(c)
  if key in self.lookup:return self.lookup[key]
  kind,ab,ms=c
  if kind=='n':
   for a,b in [ab,ab[::-1]]:
    if b in [-1,1] and canon(N(a+2*b,-b,*ms)) in self.lookup:return self.lookup[canon(N(a+2*b,-b,*ms))]
  raise KeyError(c)
 def collected(self,f):
  out={}
  for c,a in f:
   if c:
    i=self.read(a);out[i]=out.get(i,Q(0))+c
  return {i:c for i,c in out.items() if c}
 def archive(self,e):return {2 if i==-1 else i+3:Q(c) for i,c in e if Q(c)}
 def binding(self,f,e):
  want=self.archive(e);coords=list(dict.fromkeys(a for z,a in f));options=[]
  for c in coords:
   ids=[self.read(c)];kind,ab,ms=c
   if kind=='n':
    for a,b in [ab]:
     if b in [-1,1] and canon(N(a+2*b,-b,*ms)) in self.lookup:
      ids.append(self.lookup[canon(N(a+2*b,-b,*ms))])
   allowed=[]
   for key in dict.fromkeys(ids):
    d=X() if key==2 else coord(*self.raw['names'][key-3])
    direct=canon(c)==canon(d)
    twin=c[0]=='n' and c[1][1] in [-1,1] and canon(N(c[1][0]+2*c[1][1],-c[1][1],*c[2]))==canon(d)
    if direct or twin:allowed.append(key)
   if not allowed:raise ValueError('no implemented reader for '+str(c))
   options.append(allowed)
  for ids in itertools.product(*options):
   index=dict(zip(coords,ids));got={}
   for z,c in f:
    i=index[c];got[i]=got.get(i,Q(0))+z
   if {i:z for i,z in got.items() if z}==want:return index
  raise ValueError('no exact reader binding')
 def check(self,f,e):
  try:self.binding(f,e);return True
  except ValueError:return False
 def basegram(self,label):
  if label in self.grams:return self.grams[label]
  spec=self.raw['spec'];R=spec['R'];rr=spec.get('rho_modes',list(range(-R,R+1)));A=spec['A'];n=None;g=None
  m=re.fullmatch(r'mass/(\d+)',label)
  if m:fs=[(a,b) for a in rr for b in rr if a<=b and a+b==int(m[1])];g=atom('phase',fs)
  m=re.fullmatch(r'symmetric (edge|complement)/(.+)',label)
  if m:
   total,par=literal_eval(m[2]);fs=[(a,b,(r,)) for a,b,r in product(range(A+1),range(A+1),rr) if a+b+r==total and (a<b or (a==b and par==1))];g=atom('capacity',fs,m[1]=='complement',par)
  m=re.fullmatch(r'(degree|diagonal|phase|Hessian)/(\d+)',label)
  if m:
   kind=m[1];cutoff=spec['H' if kind=='Hessian' else 'D'];fs=[(k,(r,)) for k,r in product(range(-cutoff,cutoff+1),rr) if (kind!='Hessian' or k) and k+r==int(m[2])];g=atom({'phase':'node','Hessian':'hessian'}.get(kind,kind),fs)
  m=re.fullmatch(r'(HM Hessian|DW degree)/(.+)',label)
  if m:fs=[(k,(r,)) for k,r in [tuple(map(int,f.split(','))) for f in m[2].split(';')]];g=atom('hessian' if m[1]=='HM Hessian' else 'degree',fs)
  m=re.fullmatch(r'H7 Hessian/(\d+)',label)
  if m:
   a=int(m[1]);g=atom('hessian',[(a,()),(a-7,(7,))])
  if label=='unconditional pair phase':
   fs=[(i,-i) for i in range(9)];g=G('.sampledPhase ['+','.join('('+integer(a)+','+integer(b)+')' for a,b in fs)+']',lambda i,j:[(Q(1),X(j-i,i-j))])
  m=re.fullmatch(r'interval pair phase (\(.+\))',label)
  if m:
   k,sg=literal_eval(m[1]);lo,hi=self.archived_interval(k);g=self.broader_local(self.basegram('unconditional pair phase'),k,sg==-1,(lo,hi)[sg==-1]).scaled(1/(hi-lo))
  m=re.fullmatch(r'R4 (low|high) Gram (.*)',label)
  if m:
   lo,hi=self.archived_interval(4);g=self.broader_local(self.basegram(m[2]),4,m[1]=='high',(lo,hi)[m[1]=='high']).scaled(1/(hi-lo))
  m=re.fullmatch(r'new capacity (edge|complement)/(.*)',label)
  if m:
   total,par=literal_eval(m[2]);fs=[(a,b,(total-a-b,)) for a in range(9) for b in range(9) if abs(total-a-b)<=7 and (a<b or (a==b and par==1))];g=atom('capacity',fs,m[1]=='complement',par)
  m=re.fullmatch(r'state Gram (\(.*\))',label)
  if m:g=atom('phase',[()]+[(-k,k) for k in literal_eval(m[1])])
  m=re.fullmatch(r'(?:free harmonic phase Gram |point additional harmonic phase Gram |LATE phase Gram )(.+)',label)
  if m:g=atom('phase',literal_eval(m[1]))
  m=re.fullmatch(r'(?:PG|LATE) phase Gram/(-?\d+)/(.*)',label)
  if m:g=atom('phase',[tuple(map(int,f.split(','))) if f else () for f in m[2].split(';')])
  m=re.fullmatch(r'(?:LATE state Gram/)(.*)',label)
  if m:g=atom('phase',[()]+[(-int(k),int(k)) for k in m[1].split(',')])
  m=re.fullmatch(r'phase covariance residual/(.*)',label)
  if m:
   total,pairs=literal_eval(m[1]);g=atom('polynomial',[[(Q(1),(total,)),(-Q(1),(a,b))] for a,b in pairs])
  if label.startswith('phase exterior '):
   k,total,fs=literal_eval(label[len('phase exterior '):]);g=exterior_gram(k,fs)
  m=re.fullmatch(r'CAP (edge|complement) A(\d+) R(\d+) (.+)',label)
  if m:
   comp=m[1]=='complement';a,r=int(m[2]),int(m[3]);total,par=literal_eval(m[4]);fs=[(k,l,(u,)) for k,l,u in product(range(a+1),range(a+1),range(-r,r+1)) if k+l+u==total and (k<l or(k==l and par==1))];g=atom('capacity',fs,comp,par)
  m=re.fullmatch(r'X14 CAP (edge|complement) A(\d+) J(\d+)( M)?(?: P(\d+))?(?: N(\d+))? (.+)',label)
  if m:
   comp=m[1]=='complement';a,J,P,L=map(int,[m[2],m[3],m[5] or 7,m[6] or 0]);total,par=literal_eval(m[7]);fs=[(k,l,tuple([P if u>0 else -P]*(abs(u)//P)) if m[4] else (u,)) for k,l,u in product(range(-L,a+1),range(-L,a+1),range(-P*J,P*J+1,P)) if k+l+u==total and (k<l or(k==l and par==1))];g=atom('capacity',fs,comp,par)
  m=re.fullmatch(r'X14 Hessian/(\d+)/(\d+)( M)?(?: P(\d+))?',label)
  if m:
   a,J,P=map(int,[m[1],m[2],m[4] or 7]);assert not m[3];g=atom('hessian',[(a-P*j,(P*j,)) for j in range(-J,J+1) if a-P*j])
  m=re.fullmatch(r'X14 phase0/(\d+)',label)
  if m:g=atom('node',[(k,(-k,)) for k in range(int(m[1])+1)])
  if label=='supported response sixth/3 (0, 1, 2, 3, 4)':g=atom('hessian',[(k,(r,) if r else ()) for k,r in [(-1,4),(2,1),(3,0),(4,-1),(6,-3)]])
  m=re.fullmatch(r'supported conditional (degree|hessian)/(\d+) (\(.+\))',label)
  if m:g=conditional_gram(m[1],int(m[2]),literal_eval(m[3]))
  m=re.fullmatch(r'supported fourth defect Gram (\(.+\)) (\(.+\))',label)
  if m:
   kind,n,edges,i,j,a,b=literal_eval(m[1]);ks=literal_eval(m[2])
   assert n==4 and edges==((0,1),)
   fs=[]
   for k in ks:
    base=[0]*4;base[a]+=k;base[b]-=k;p=base[:];p[i]+=4;q=base[:];q[j]+=4;fs.append([(Q(1),p[0],p[1],tuple(p[2:]),()),(Q(-1),q[0],q[1],tuple(q[2:]),())])
   g=weighted_gram('edge' if kind=='motif' else 'complement',2,fs,1/(2*Q(self.raw['spec']['dhi'])))
  if label.startswith('local '):
   lab=label[6:];scalar=self.scalarbase(lab);n=spec['local']+1;fs=[(j,-j,()) for j in range(n)]
   expr='.sampledPhase ['+','.join('('+integer(j)+','+integer(-j)+')' for j in range(n))+']'
   v='['+','.join('('+rat(z)+','+il(c[2])+')' for z,c in scalar.form)+']'
   g=G('.vertexWeight ('+scalar.expr+') '+v+' ('+expr+')',lambda i,j:self.times([(Q(1),X(j-i,i-j))],scalar.form))
  m=re.fullmatch(r'interval gram (\(.+?\)) (.*)',label)
  if m:
   k,side=literal_eval(m[1]);base=self.basegram(m[2]);M=next(M for lab,M in self.raw['psd'] if lab==m[2]);allnames={canon(coord(kind,ms)) for kind,ms in self.raw['names'][:238]};allnames.add(canon(X()))
   def canlift(e):return all(canon((coord(*self.raw['names'][i]) if i!=-1 else X())[0:2]+((coord(*self.raw['names'][i]) if i!=-1 else X())[2]+(-k,k),)) in allnames for i,c in e)
   eligible=[i for i in range(len(M)) if canlift(M[i][i])];keep=[]
   for i in eligible:
    if all(canlift(M[i][j]) for j in keep):keep.append(i)
   lo,hi=self.archived_interval(k);g=self.broader_local(base.restrict(keep),k,side=='hi',(lo,hi)[side=='hi']).scaled(1/(hi-lo))
  if g is None:raise ValueError('unsupported gram '+label)
  self.grams[label]=g
  return g
 def times(self,a,b):
  out=[]
  for z,c in a:
   for w,d in b:
    assert d[0]=='x'
    out+=scale(z*w/2,[(Q(1),(c[0],c[1],c[2]+d[2])),(Q(1),(c[0],c[1],c[2]+tuple(-v for v in d[2])))])
  return out
 def scalarbase(self,label):
  if label=='exclusion':
   old=self.archived_interval(4)[1];cur=self.bd(4)[1];assert old>=cur
   return S('.add (.upper 4) (.constant '+rat(old-cur)+')',const(cur)+scale(-1,invariant(4))+const(old-cur))
  if label=='exclusion lower':
   old=self.archived_interval(4)[0];cur=self.bd(4)[0];assert old<=cur
   return S('.add (.lower 4) (.constant '+rat(cur-old)+')',invariant(4)+const(-cur)+const(cur-old))
  if label=='rho1':return S('.firstCap',const(Q(3071,10000)**2)+scale(-1,invariant(1)))
  if label=='order':return S('.orderCap',const(16*Q(3071,10000)**2-1)+scale(-2,invariant(1))+scale(-(2-12*Q(3071,10000)**2),invariant(2)))
  if label=='rho2 upper':
   B=min(Q(self.raw['spec'].get('yhi','1')),sqrt_up((16*Q(3071,10000)**2-1)/(2-12*Q(3071,10000)**2),1000));hi=B**2
   return S('.add (.upper 2) (.constant '+rat(hi-self.bd(2)[1])+')',const(self.bd(2)[1])+scale(-1,invariant(2))+const(hi-self.bd(2)[1]))
  raise ValueError(label)
 def invariant_scalar(self,k,upper=False):
  if not upper:return S('.base (.lower '+integer(k)+')',invariant(k)+const(-self.bd(k)[0])).add(constant(self.bd(k)[0]))
  return S('.base (.upper '+integer(k)+')',const(self.bd(k)[1])+scale(-1,invariant(k))).add(constant(1-self.bd(k)[1]))
 def amplitude(self,c,upper,side):
  caps=[];capexpr=[];p1=sqrt_up(self.bd(1)[1],10**12);p2=sqrt_up(self.bd(2)[1],10**12);err=sqrt_up(1-self.bd(4)[0],10**12);plan='⟨'+','.join(map(rat,[p1,p2,err]))+'⟩';amps=[Q(1),p1,p2]
  for m in c[2]:
   opts=[(Q(1),None,None)]+[(amps[abs(a)]+abs((m-a)//4)*err,a,(m-a)//4) for a in range(-2,3) if (m-a)%4==0];z,a,t=min(opts,key=lambda x:x[0]);caps.append(z);capexpr.append('.unit '+integer(m) if a is None else '.anchor '+integer(a)+' '+integer(t))
  assert math.prod(caps)<=upper,(c,upper,math.prod(caps))
  return S('.amplitude ('+rc(c)+') '+rat(upper)+' '+plan+' ['+','.join(capexpr)+'] '+str(side).lower(),const(upper)+[(Q(-1 if side else 1),c)])
 def nonnegative_coord(self,c):
  assert all(c[2].count(k)==c[2].count(-k) for k in c[2]);half=tuple(k for k in c[2] if k>0)
  if c[0]=='x':return diagonal(atom('phase',[half]),0)
  assert c[1]==(0,0)
  return diagonal(atom('capacity',[(0,0,half)]),0)
 def scalar(self,label,e):
  if label in self.scalars:return self.scalars[label]
  want=self.archive(e);s=None
  # One-coordinate bounds include the physical nonnegative paired-motif case.
  nonconst={i:z for i,z in want.items() if i!=2}
  if len(nonconst)==1:
   i,z=next(iter(nonconst.items()));c=coord(*self.raw['names'][i-3]);upper=want.get(2,Q(0))/abs(z)
   try:s=self.coordinate_bound(c,upper,1 if z>0 else -1).scaled(abs(z))
   except (AssertionError,KeyError,ValueError):pass
  m=re.fullmatch(r'(exclusion|exclusion lower|rho1|order|rho2 upper)/(\d+)',label)
  if m:
   a=self.scalarbase(m[1]);k=int(m[2]);s=S('.base ('+a.expr+')',a.form) if not k else S('.localLower '+integer(k)+' (.base ('+a.expr+'))',local(k,a.form)+scale(-self.bd(k)[0],a.form)).add(S('.base ('+a.expr+')',a.form).scaled(self.bd(k)[0]))
  m=re.fullmatch(r'branch R(\d+) (lower|upper)',label)
  if m:
   k=int(m[1]);up=m[2]=='upper';a,b=self.bd(k);s=S('.base (.'+('upper ' if up else 'lower ')+integer(k)+')',const(b)+scale(-1,invariant(k)) if up else invariant(k)+const(-a))
  if label=='exclusion band product':s=self.broader_secant(4,*self.archived_interval(4))
  m=re.fullmatch(r'interval product/(\d+)',label)
  if m:
   k=int(m[1]);a,b=self.archived_interval(k);s=self.broader_secant(k,a,b).scaled(1/(b-a)**2)
  m=re.fullmatch(r'R4 (low|high) scalar (.*)',label)
  if m:
   sublabel=m[2];sub=next(e for lab,e in self.raw['ineq'] if lab==sublabel);s=self.scalar(sublabel,sub).loc(4,m[1]=='high',self.bd(4)[m[1]=='high']).scaled(1/(self.bd(4)[1]-self.bd(4)[0]))
  m=re.fullmatch(r'localized (lower|upper) (\d+) (.*)',label)
  if m:
   k=int(m[2]);sublabel=m[3];sub=next(e for lab,e in self.raw['ineq'] if lab==sublabel);up=m[1]=='upper';lo,hi=self.archived_interval(k);s=self.broader_local(self.scalar(sublabel,sub),k,up,(lo,hi)[up]).scaled(1/(hi-lo))
  if label=='squared order':
   B=min(Q(self.raw['spec'].get('yhi','1')),sqrt_up((16*Q(3071,10000)**2-1)/(2-12*Q(3071,10000)**2),1000));p=invariant(1);q=invariant(2)
   s=S('.quartic '+rat(B),const(16*Q(3071,10000)**2-1)+scale(4-8*(1-B),p)+scale(-2,q)+scale(-4,local(1,p))+scale(4,local(1,q))+scale(-1,local(2,q)))
  m=re.fullmatch(r'LOC (R(\d+)|\(1-R(\d+)\)) x (.*)',label)
  if m:
   k=int(m[2] or m[3]);upper=bool(m[3]);b=m[4]
   if b=='deg':g=atom('degree',[(0,())]);a=diagonal(g,0)
   elif b.startswith('hess'):a=diagonal(atom('hessian',[(int(b[4:]),())]),0)
   else:
    n=int(b[1:-1]);comp=b[0]=='C';par=1 if b[-1]=='+' else -1;a=diagonal(atom('capacity',[(0,n,())],comp,par),0).scaled(2)
   s=a.loc(k,upper,self.bd(k)[upper]).add(a.scaled(1-self.bd(k)[1] if upper else self.bd(k)[0]))
  m=re.fullmatch(r'edge product R(\d+) (E|C)(\d+)(?: (-?1))? (lo|hi)',label)
  if m:
   k,n=int(m[1]),int(m[3]);comp=m[2]=='C';par=int(m[4] or 1);a=diagonal(atom('capacity',[(0,n,())],comp,par),0).scaled(2 if n else 1);s=a.loc(k,m[5]=='hi',self.bd(k)[m[5]=='hi'])
  m=re.fullmatch(r'(?:product R(\d+) R(\d+) |LATE product/(\d+)/(\d+)/)([abcd])',label)
  if m:
   k,j=int(m[1] or m[3]),int(m[2] or m[4]);typ=m[5]
   for uj,uk in [(False,False),(False,True),(True,False),(True,True)]:
    trial=self.invariant_scalar(j,uj).loc(k,uk,self.bd(k)[uk])
    if self.check(trial.form,e):s=trial;break
   if s is None and label.startswith('LATE'):
    for uj,uk in [(False,False),(False,True),(True,False),(True,True)]:
     a,b=self.bd(j);base=S('.base (.'+('upper ' if uj else 'lower ')+integer(j)+')',const(b)+scale(-1,invariant(j)) if uj else invariant(j)+const(-a));trial=base.loc(k,uk,self.bd(k)[uk])
     if self.check(trial.form,e):s=trial;break
  m=re.fullmatch(r'(?:LATE secant/|product R)(\d+)(?: secant)?',label)
  if m:
   k=int(m[1]);a,b=self.bd(k);s=S('.base (.secant '+integer(k)+')',scale(a+b,invariant(k))+scale(-1,local(k,invariant(k)))+const(-a*b))
  if label.startswith('independent fourth edge defect'):
   a=diagonal(atom('capacity',[(0,4,())],True,-1),0).scaled(2);up=label.endswith('upper');s=a.loc(4,up,self.bd(4)[up]).scaled(1/(self.bd(4)[1]-self.bd(4)[0]))
  m=re.fullmatch(r'\((\d+), (\d+), \'(lo|hi)\', \'(lb|ub)\'\)',label)
  if m:
   k,i=int(m[1]),int(m[2]);c=coord(*self.raw['names'][i]);ms=list(c[2]);ms.remove(-k);ms.remove(k);base=(c[0],c[1],tuple(ms));lo,hi=self.archived_interval(k);factor=1/(hi-lo);up=m[3]=='hi';sign=1 if m[4]=='lb' else -1
   pure=[(Q(sign),base)];locpure=scale(hi,pure)+scale(-1,local(k,pure)) if up else local(k,pure)+scale(-lo,pure);got=self.collected(locpure);rkey=self.read(X(-k,k));C=(want.get(rkey,Q(0))-factor*got.get(rkey,Q(0)))/(factor*(-1 if up else 1))
   a=self.coordinate_bound(base,C,sign);s=self.broader_local(a,k,up,(lo,hi)[up]).scaled(factor)
  m=re.fullmatch(r'covariance square \((-?\d+), (-?\d+)\)',label)
  if m:
   a,b=int(m[1]),int(m[2]);s=S(f'.base (.covariance {integer(a)} {integer(b)})',invariant(a+b)+[(Q(-2),X(a,b,-(a+b)))]+local(a,invariant(b)))
  m=re.fullmatch(r'triple determinant \((-?\d+), (-?\d+)\)',label)
  if m:
   a,b=int(m[1]),int(m[2]);s=S(f'.base (.triple {integer(a)} {integer(b)})',const(1)+scale(-1,invariant(a))+scale(-1,invariant(b))+scale(-1,invariant(a+b))+[(Q(2),X(a,b,-(a+b)))])
  m=re.fullmatch(r'(HM Hessian|H7 Hessian|DW degree) scalar/(.*)',label)
  if m:
   k,r=map(int,m[2].split('/' if m[1]=='H7 Hessian' else ','));s=diagonal(atom('degree' if m[1]=='DW degree' else 'hessian',[(k,(r,))]),0)
  m=re.fullmatch(r'TD Toeplitz det/(\(.+\))',label)
  if m:
   fs=literal_eval(m[1]);s=diagonal(exterior_gram(len(fs),[fs]),0)
  m=re.fullmatch(r'SQ S7 capacity square residue (\d+)',label)
  if m:
   mono={}
   for t in range(4):
    for k in range(5):
     a,b=3-t,t+k;r=-4 if a+b==7 else 0;mono[a,b,r]=mono.get((a,b,r),0)+1
   fs=[(Q(z),a,b,(),(r,)) for (a,b,r),z in mono.items() if a+b+r==int(m[1])]
   swap=[(z,b,a,p,ms) for z,a,b,p,ms in fs]
   s=diagonal(weighted_gram('complement',0,[fs],Q(1,2)).add(weighted_gram('complement',0,[swap],Q(1,2))),0)
  if s is None:
   try:
    trial=diagonal(self.basegram(label),0)
    if self.check(trial.form,e):s=trial
   except (ValueError,KeyError):pass
  if s is None:raise ValueError('unsupported scalar '+label)
  s=s.collapsed()
  if not self.check(s.form,e):raise ValueError('coefficient mismatch scalar '+label+' '+str(self.collected(s.form))+' '+str(want))
  self.scalars[label]=s
  return s
