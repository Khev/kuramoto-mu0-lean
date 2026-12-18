"""Untrusted two-cell M6 edge2C scalar/proxy proposals from actual fields."""
import sys,json,time
sys.dont_write_bytecode=True;sys.set_int_max_str_digits(0)
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
from math import lcm
from functools import cache
from m6_rational_helpers import patch,polystr
out=Path('lean/Kuramoto/Middle/M6Edge23');out.mkdir(exist_ok=True)
rawaliases={r['name']:r['index'] for r in json.load(open('m6-rational-index.json'))}
homaliases={r['name']:r['alias'] for r in json.load(open('m6-hom-reuse.json'))}
U=clip(sector(2,rat('.265'),rat('.285')),lin('-.235',C=1))
C=list(leaves(data('M6','trees/edge23.json'),U,2,750,1060))
assert len(C)==2
WALL=[w for *_,W in C for w in W]
keys=sorted(set().union(*WALL));hkeys=[k for k in keys if not auxiliary(k) and hasattr(decode('M6',k)[1],'Z')]
assert all(decode('M6',k)[4] is not None for k in hkeys)

def proxy(k,j,e,i):
 f,d,sg,t,th=decode('M6',k)
 b,ta,L,pa,q=interp(d,j,e,i);x=e*P([d.K[i],d.K[i+1]-d.K[i]])
 perm=[(sg*r+t)%4 for r in range(4)]
 A=[x*x*(m*b-L[r]+q*d.H*d.H)+d.fee*(th*(int(r==perm[3])-int(r==perm[0]))-th*th/2) for r in range(4)]
 return A,x*x*q
scale_values=[]
for k in hkeys:
 _,d,_,_,th=decode('M6',k);scale_values.append(d.fee)
 for j in range(4):
  for e in [1,-1]:
   for i in range(len(d.K)-1):
    aa,q=proxy(k,j,e,i);scale_values.extend(v for p in aa+[q] for v in p)
for k in keys:
 if not auxiliary(k) and not hasattr(decode('M6',k)[1],'Z'):scale_values.append(decode('M6',k)[1].res)
S=lcm(*(int(v.denominator) for v in scale_values));assert S>0
hindex={k:i for i,k in enumerate(hkeys)}
head='namespace Kuramoto.Middle.M6Edge23\nopen Kuramoto.Near Mu0 SignedScalar TiltedScalar\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
qstr=lambda q:'('+str(q.numerator)+'/'+str(q.denominator)+')'
vec=lambda xs:'!['+','.join(map(str,xs))+']'

def point(v):
 N=lcm(*(int(x.denominator) for x in v));a=[int(x*N) for x in v];return f'⟨{a[1]},{a[2]},{a[3]},{N}⟩'
def moment(M,i,e):return '⟨⟨'+vec([int(M[d,2*i+e]) for d in range(4)])+f',{M[4,2*i+e]},{M[5,2*i+e]}⟩,{M[6,2*i+e]}⟩'
# Proxy price rows are new objects. Every price coefficient is checked against
# the exact original dense packet; no raw-kernel certificate is claimed for them.
s='import Kuramoto.Middle.HomPriceProxy\nimport Kuramoto.Middle.TiltedScalar\n'+''.join(f'import Kuramoto.Middle.Fields.{homaliases[decode("M6",k)[0]]}\n' for k in hkeys)+head+f'def scale : ℤ := {S}\n'
for k,hi in hindex.items():
 f,d,sg,t,th=decode('M6',k);alias=homaliases[f]
 s+=f'namespace H{hi}\n'
 for j in range(4):
  for b in range(2):
   e=1-2*b
   for i in range(5):
    pi=j*10+b*5+i;A,q=proxy(k,j,e,i)
    lo=int(e*d.K[i]*1000);hr=int(e*d.K[i+1]*1000)
    assert Q(lo,1000)==e*d.K[i] and Q(hr,1000)==e*d.K[i+1]
    s+=f'def p{pi} : Patch := ⟨{j},{lo},{hr},⟨default,default,'+vec([polystr(S*x) for x in A])+',default,'+polystr(S*q)+',fun _ => default,fun _ => default⟩⟩\n'
 s+='def proxies : Fin 40 → Patch := '+vec([f'p{i}' for i in range(40)])+'\n'
 s+=f'theorem matched : ∀ i : Fin 40, HomPriceProxy.check Fields.{alias}.packet\n  (Fields.{alias}.packet.pieces.get ⟨i.val,by change i.val<40; exact i.isLt⟩) scale {qstr(th)} {t} '+('true' if sg<0 else 'false')+' (proxies i)=true := by decide +kernel\n'
 s+=f'end H{hi}\n'
s+='end Kuramoto.Middle.M6Edge23\n';(out/'Proxies.lean').write_text(s)
# Actual seven integer moments and original exact polyhedral vertices.
s='import Kuramoto.Middle.TiltedMoments\nimport Kuramoto.Near.Polar\n'+head
for ci,(V,j,L,H,W) in enumerate(C):
 M=moments(V,L,H,j)
 s+=f'namespace C{ci}\ndef box : Poly.Box := ⟨750,1060,['+','.join(point(v) for v in V)+']⟩\n'
 for e in range(2):s+=f'def mom{e} : Fin {len(V)} → TiltedScalar.Moment := '+vec([moment(M,i,e) for i in range(len(V))])+'\n'
 s+=f'def moments (e : Bool) : Fin {len(V)} → TiltedScalar.Moment := if e then mom1 else mom0\n'
 s+='theorem common : ∀ e i j,(moments e i).affine.one=(moments e j).affine.one := by decide +kernel\n'
 s+=f'theorem matched : TiltedMoments.check box 2 moments=true := by decide +kernel\n'
 s+=f'end C{ci}\n'
s+='end Kuramoto.Middle.M6Edge23\n';(out/'Moments.lean').write_text(s)

@cache
def rawpatch(f,i,e,j):return patch(signed('M6',f),i,e,j)

def polynomial_columns(W,a):
 out=[]
 for ch in range(8):
  e=1-2*(ch%2);label=e*(ch//2)%4;rows=[];z=P([0,1]);tc=chart(0,z)
  for row in W:
   cols=[P([]) for _ in range(7)];rr=[row.get(k,0)*S for k in ids]
   for k,wt in sorted(row.items(),key=lambda z:(not auxiliary(z[0]) and hasattr(decode('M6',z[0])[1],'Z'),z[0])):
    if auxiliary(k):continue
    f,d,sg,t,th=decode('M6',k);perm=[(sg*r+t)%4 for r in range(4)]
    i=next(i for i in range(len(d.K)-1) if d.K[i]<=a<d.K[i+1]);u=(z-d.K[i])/(d.K[i+1]-d.K[i])
    if hasattr(d,'Z'):
     aa,qd=proxy(k,perm[label],sg*e,i);scale=S
     cols[6]+=wt*S*d.fee
    else:
     pp=rawpatch(f,i,sg*e,perm[label]);aa=pp.row[2];qd=pp.row[4];scale=S
     rr[3]+=int(wt*S*d.res)
    for r in range(4):cols[r]+=wt*scale*aa[perm[r]](u)
    cols[4]-=wt*scale*qd(u)
   for r in range(1,4):cols[r]-=rr[r-1]
   cols[4]-=rr[3]
   cols=[v*tc.O for v in cols]
   cols[5]+=(0 if label==0 else rr[label-1])*tc.O+rr[3]*tc.q+rr[4]*e*tc.p
   rows.append(cols)
  out.append(rows)
 return out

def is_valid(T,M,a,b):
 n=len(T[0]);u=P([a,b-a]);polys=[]
 for rows in T:
  for i in range(n):
   for j in range(i,n):
    for e in range(2):polys.append(sum(rows[i][d]*M[d,2*j+e]+rows[j][d]*M[d,2*i+e] for d in range(7))(u))
 B=bern(12)*matrix(polys,12)
 return min(B)>0

def subdivisions(T,M,a,b,depth=0):
 if is_valid(T,M,a,b):yield a,b
 else:
  assert depth<20,('scalar proposal fails',a,b,depth)
  mid=(a+b)/2
  yield from subdivisions(T,M,a,mid,depth+1);yield from subdivisions(T,M,mid,b,depth+1)

stats=[];roots=[]
for ci,(V,j,L,H,W) in enumerate(C):
 used=sorted({rawaliases[decode('M6',k)[0]] for row in W for k in row if not auxiliary(k) and not hasattr(decode('M6',k)[1],'Z')})
 KK=sorted({Q(0),cap}|{z for row in W for k in row if not auxiliary(k) for z in decode('M6',k)[1].K if z<cap})
 M=moments(V,L,H,j);parts=[]
 for ai,(a,b) in enumerate(zip(KK,KK[1:])):
  T=polynomial_columns(W,a)
  for a,b in subdivisions(T,M,a,b):parts.append((a,b))
 for ki,(a,b) in enumerate(parts):
  ns=f'C{ci}K{ki}';roots.append(ns)
  st='import Kuramoto.Middle.M6Edge23.Proxies\nimport Kuramoto.Middle.M6Edge23.Moments\n'+''.join(f'import Kuramoto.Middle.M6RationalBases.B{i}Data\n' for i in used)+head+f'namespace {ns}\nopen C{ci}\n'
  ds=[]
  for row in W:
   for k in row:
    if auxiliary(k):continue
    f,d,sg,t,th=decode('M6',k);ii=next(i for i in range(len(d.K)-1) if d.K[i]<=a<b<=d.K[i+1])
    ds.extend([(a-d.K[ii])/(d.K[ii+1]-d.K[ii]),(b-d.K[ii])/(d.K[ii+1]-d.K[ii])])
  den=lcm(*(int(x.denominator) for x in ds));zd=lcm(int(a.denominator),int(b.denominator))
  for ch in range(8):
   e=1-2*(ch%2);label=e*(ch//2)%4
   st+=f'def source{ch} : Source := ⟨{den},{zd},{int(a*zd)},{int(b*zd)},{label},{e}⟩\n'
   for ri,row in enumerate(W):
    terms=[];rr=[row.get(k,0)*S for k in ids];fee=Q(0)
    for k,wt in sorted(row.items(),key=lambda z:(not auxiliary(z[0]) and hasattr(decode('M6',z[0])[1],'Z'),z[0])):
     if auxiliary(k):continue
     f,d,sg,t,th=decode('M6',k);perm=[(sg*r+t)%4 for r in range(4)]
     ii=next(i for i in range(len(d.K)-1) if d.K[i]<=a<b<=d.K[i+1]);l=(a-d.K[ii])/(d.K[ii+1]-d.K[ii]);h=(b-d.K[ii])/(d.K[ii+1]-d.K[ii])
     if hasattr(d,'Z'):
      pi=perm[label]*10+int(sg*e<0)*5+ii;name=f'H{hindex[k]}.p{pi}';weight=wt;fee+=wt*S*d.fee
     else:
      pi=ii*8+int(sg*e<0)*4+perm[label];name=f'M6RationalBases.B{rawaliases[f]}.p{pi}';weight=wt*S;rr[3]+=int(wt*S*d.res)
     terms.append('⟨'+f'{name},{weight},{int(l*den)},{int(h*den)},'+vec(perm)+'⟩')
    assert fee.denominator==1
    st+=f'def row{ch}_{ri} : TiltedScalar.Row := ⟨⟨['+','.join(terms)+'],'+vec(rr)+f'⟩,{fee.numerator}⟩\n'
   st+=f'def rows{ch} : Fin {len(V)} → TiltedScalar.Row := '+vec([f'row{ch}_{ri}' for ri in range(len(V))])+'\n'
   st+=f'theorem checked{ch} : TiltedScalar.checkAll 1600 source{ch} rows{ch} moments=true := by decide +kernel\n'
   st+=f'theorem positive{ch} : ∀ i j e, ∀ u ∈ UnitI, 0<(rows{ch} i).value source{ch} (moments e j) u+(rows{ch} j).value source{ch} (moments e i) u :=\n  TiltedScalar.checkAll_sound source{ch} rows{ch} moments (by decide) (by decide) checked{ch}\n'
   st+=f'theorem fee{ch} : ∀ i,0≤(rows{ch} i).fee := by decide +kernel\n'
  st+=f'end {ns}\nend Kuramoto.Middle.M6Edge23\n';(out/(ns+'.lean')).write_text(st)
 stats.append(dict(cell=ci,vertices=len(V),intervals=len(parts),case_sources=8*len(parts),paired_tests=8*len(parts)*len(V)*(len(V)+1),angular_intervals=[[str(a),str(b)] for a,b in parts]))
 print('CERTIFIED edge23 actual-field scalar proposals',stats[-1],flush=True)
Path('lean/Kuramoto/Middle/M6Edge23Scalar.lean').write_text(''.join(f'import Kuramoto.Middle.M6Edge23.{ns}\n' for ns in roots))
Path('m6-edge23-proposals.json').write_text(json.dumps(dict(scale=str(S),homogeneous_keys=hkeys,cells=stats,roots=roots),indent=2)+'\n')
