import round5_write
"""Untrusted L31 common sampler, exact prices and seven-moment proposals."""
import sys,json,time,subprocess,os
sys.dont_write_bytecode=True;sys.set_int_max_str_digits(0)
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
from math import lcm
from functools import cache
import low_raw_helpers as raw
import w14_exact_helpers as oldraw
from pathlib import Path
KEY='L31';out=Path('lean/Kuramoto/Middle/LowL31');out.mkdir(exist_ok=True)
PRESERVED_FAMILY='L'+'31'
width_overrides=json.loads(Path('low-width-overrides.json').read_text()).get(KEY,{}) if Path('low-width-overrides.json').exists() else {}
raws=json.load(open('round5-raw-reuse.json'))[KEY];rindex={r['name']:i for i,r in enumerate(raws)}
aliases=json.load(open('../cx_leanmid/field-aliases.json'))[KEY]
boxes=json.load(open('l31-boxes.json'))
D=raw.D;Q0=Q(0);C=list(rectangular(KEY))
vec=lambda xs:'!['+','.join(map(str,xs))+']'
qs=lambda q:str(q) if q.denominator==1 else '('+str(q.numerator)+'/'+str(q.denominator)+')'
qlist=lambda v:vec([qs(x) for x in v])
end='end Kuramoto.Middle.LowL31\n'
head='namespace Kuramoto.Middle.LowL31\nopen Kuramoto.Near Mu0 SignedScalar LowScalar LowLayout\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option maxSynthPendingDepth 16\n'

def prepare(i):
 V,j,L,H,W=C[i];lo,hi,ps=boxes[i];assert L==Q(lo,10000) and H==Q(hi,10000)
 vs=[tuple([Q(d-x-y-z,d),Q(x,d),Q(y,d),Q(z,d)]) for x,y,z,d in ps]
 assert set(map(tuple,V))==set(vs),(i,len(V),len(vs))
 wd={tuple(v):w for v,w in zip(V,W)}
 return vs,j,L,H,[wd[v] for v in vs]

@cache
def rawp(name,i,e,j):
 cand=raws[rindex[name]]['candidates']
 return (oldraw if cand and cand[0]['namespace']=='W14RawBases' else raw).patch(signed(KEY,name),i,e,j)

@cache
def hom_price(name,k,e,j):
 d=hom(KEY,name);x=e*P([d.K[k],d.K[k+1]-d.K[k]]);b,t,A,p,q=interp(d,j,e,k)
 return [x*x*(m*b-a+q*d.H*d.H) for a in A],x*x*q

def get_scale():
 vals=[]
 for f in sorted(set(aliases)):
  d=hom(KEY,f);vals.extend([d.om,d.fee])
  for k in range(5):
   for e in [1,-1]:
    for j in range(4):
     aa,q=hom_price(f,k,e,j);vals.extend(x for p in aa+[q] for x in p)
 for f in rindex:vals.append(signed(KEY,f).res)
 for _,j,L,H,W in C:
  for row in W:
   for k in row:
    if k[0] in '@%':
     th=Q(int(k[1:]),1000);vals.extend([th,th*th/2,Q(1),Q(1)/H**2,th/H**2,th*th/(2*H**2)])
    elif not auxiliary(k):
     _,d,_,_,th=decode(KEY,k)
     if th is not None:
      assert hasattr(d,'Z')
      div=H**2 if KEY in ['L38','L50'] else Q(1)
      vals.extend([d.fee/div,d.fee*th/div,d.fee*th*th/(2*div)])
 return lcm(*(int(q.denominator) for q in vals))
S=get_scale()

def homp(f,k,e,j):
 aa,q=hom_price(f,k,e,j);x=e*P([hom(KEY,f).K[k],hom(KEY,f).K[k+1]-hom(KEY,f).K[k]])
 return NS(j=j,lo=int(x[0]*1000),hi=int(x(1)*1000),N=1000,row=(P([]),P([]),[S*a for a in aa],P([]),S*q,[],[]))
def auxp(j,k,e,l):
 x=e*P([0,cap]);aa=[(-S*x*x/2 if l!=(j+2)%4 and r!=(j+2)%4 else P([])) for r in range(4)]
 return NS(j=l,lo=0,hi=int(e*cap*1000),N=1000,row=(P([]),P([]),aa,P([]),P([]),[],[]))

def descriptor(key,j,H):
 if key[0] in '@%':
  th=Q(int(key[1:]),1000);mode=key[0]=='@';c=[-th,0,0,th,0,-th*th/2,1]
  return dict(kind='aux',ref=f'Aux{j}',patches='xs0',N=1000,weight=1,turn=0,sg=1,plain=[S*x if not mode else Q0 for x in c],qcoeff=[S*x/H**2 if mode else Q0 for x in c],omega=-2*S,theta=th,mode=mode)
 f,d,sg,t,th=decode(KEY,key)
 if hasattr(d,'Z'):
  pl=[Q0]*7;qc=[Q0]*7
  if th is not None:
   cc=[-th,0,0,th,0,-th*th/2,1]
   if KEY in ['L38','L50']:qc=[S*d.fee*x/H**2 for x in cc]
   else:pl=[S*d.fee*x for x in cc]
  return dict(kind='hom',f=f,ref=f'Hom.{aliases[f]}',patches='xs0',N=1000,weight=1,turn=t,sg=sg,plain=pl,qcoeff=qc,omega=S*d.om,theta=th)
 p=rawp(f,0,1,0);N=p.endpointDen if hasattr(p,'endpointDen') else p.N
 cand=raws[rindex[f]]['candidates']
 if cand and cand[0].get('denominator'):N=cand[0]['denominator']
 return dict(kind='raw',f=f,ref=f'LowL31Raw.B{rindex[f]}',patches='xs0',N=N,weight=S,turn=t,sg=sg,plain=[Q0]*7,qcoeff=[Q0]*7,omega=Q0)

def piece(d,k,e,l,j):
 if d['kind']=='raw':return rawp(d['f'],k,e,l),k*8+int(e<0)*4+l
 if d['kind']=='hom':return homp(d['f'],k,e,l),l*10+int(e<0)*5+k
 return auxp(j,0,e,l),int(e<0)*4+l

def interval(d,a,b):
 K=(Q0,cap) if d['kind']=='aux' else (hom if d['kind']=='hom' else signed)(KEY,d['f']).K
 k=next(k for k in range(len(K)-1) if K[k]<=a<b<=K[k+1]);return k,(a-K[k])/(K[k+1]-K[k]),(b-K[k])/(K[k+1]-K[k])

def terms(row,j,H):return [(key,wt,descriptor(key,j,H)) for key,wt in sorted(row.items()) if not (key in ids)]
def ids_for(row):
 rr=[row.get(k,0)*S for k in ids]
 for k,w in row.items():
  if not auxiliary(k) and not hasattr(decode(KEY,k)[1],'Z'):rr[3]+=w*S*signed(KEY,decode(KEY,k)[0]).res
 assert all(Q(v).denominator==1 for v in rr)
 return list(map(int,rr))
def extras(row,j,H):
 ps=[sum(w*d['plain'][k] for _,w,d in terms(row,j,H)) for k in range(7)]
 qs0=[sum(w*d['qcoeff'][k] for _,w,d in terms(row,j,H)) for k in range(7)]
 assert all(Q(v).denominator==1 for v in ps+qs0)
 return list(map(int,ps)),list(map(int,qs0))

def primitives():
 # Price-only homogeneous proxies retain full original PacketSigns separately.
 for f,tag in aliases.items():
  s='import Kuramoto.Middle.LowSources\nimport Kuramoto.Middle.Fields.'+tag+'\n'+head+f'namespace Hom.{tag}\ndef scale : ℤ := {S}\n'
  n=40
  for l in range(4):
   for e in [1,-1]:
    for k in range(5):
     pi=l*10+int(e<0)*5+k;p=homp(f,k,e,l)
     s+=f'def p{pi} : Patch := ⟨{l},{p.lo},{p.hi},\n{raw.rowstr(p.row)}⟩\n'
     s+=f'theorem check{pi} : LowSources.proxyCheck Fields.{tag}.packet scale 1000 (Fields.{tag}.pieces.get ⟨{pi},by decide⟩) p{pi}=true := by decide +kernel\n'
  s+=f'def xs{n} : List Patch := []\n'
  for pi in reversed(range(n)):s+=f'def xs{pi} : List Patch := p{pi}::xs{pi+1}\n'
  s+=f'theorem proxies : LowSources.Proxies Fields.{tag}.packet scale 1000 xs0 := by\n  intro a ha\n  simp only ['+','.join(f'xs{i}' for i in range(n+1))+',List.mem_cons,List.not_mem_nil,or_false] at ha\n  rcases ha with '+' | '.join(['rfl']*n)+'\n'
  for pi in range(n):s+=f'  · exact ⟨_,List.get_mem _ _,check{pi}⟩\n'
  s+=f'end Hom.{tag}\n'+end
  (out/f'{tag}Data.lean').write_text(s)
  if tag in ['F5','F6','F9','F10','F19','F20','F21']:
   source=f'Kuramoto.Envelope.LowL31.{tag}.Complete'
  else:
   matches=list(Path('lean/Kuramoto/Envelope').glob(f'*/{tag}/Complete.lean'))
   if not matches:
    opts=list(Path('../cx_leanmid/lean/Kuramoto/Envelope').glob(f'*/{tag}/Complete.lean'))
    assert opts,tag;p=opts[0];source='.'.join(p.relative_to('../cx_leanmid/lean').with_suffix('').parts)
    subprocess.run(['python3','-B','round5_import.py','../cx_leanmid/lean',source],check=True)
   else:source='.'.join(matches[0].relative_to('lean').with_suffix('').parts)
  s=f'import Kuramoto.Middle.LowL31.{tag}Data\nimport {source}\n'+head+f'namespace Hom.{tag}\n'
  s+=f'theorem paid (t j : Fin 4) (b : Bool) (H : ℚ) : PaidVerified xs0 1000 t b LowSources.zero LowSources.zero (scale*Fields.{tag}.packet.omega) j H :=\n  LowSources.homogeneous Fields.{tag}.packet Fields.{tag}.packetSigns scale (by decide +kernel) 1000 xs0 proxies t j b H\n'
  s+=f'end Hom.{tag}\n'+end;(out/f'{tag}.lean').write_text(s)
 for j in [1,2]:
  s='import Kuramoto.Middle.LowAux\n'+head+f'namespace Aux{j}\ndef scale : ℤ := {S}\n'
  for e in [1,-1]:
   for l in range(4):
    pi=int(e<0)*4+l;p=auxp(j,0,e,l)
    s+=f'def p{pi} : Patch := ⟨{l},{p.lo},{p.hi},\n{raw.rowstr(p.row)}⟩\n'
    s+=f'theorem check{pi} : LowAux.check scale {j} 1000 p{pi}=true := by decide +kernel\n'
  s+='def xs8 : List Patch := []\n'
  for i in reversed(range(8)):s+=f'def xs{i} : List Patch := p{i}::xs{i+1}\n'
  s+='theorem checked : ∀ a∈xs0,LowAux.check scale '+str(j)+' 1000 a=true := by\n  intro a ha\n  simp only ['+','.join(f'xs{i}' for i in range(9))+',List.mem_cons,List.not_mem_nil,or_false] at ha\n  rcases ha with '+' | '.join(['rfl']*8)+'\n'+''.join(f'  · exact check{i}\n' for i in range(8))
  s+=f'end Aux{j}\n'+end;(out/f'Aux{j}.lean').write_text(s)
 Path('l31-scale.json').write_text(json.dumps(dict(scale=str(S)))+'\n')
 print('CERTIFIED primitive proposals',len(aliases),S,flush=True)

if __name__=='__main__':
 primitives()

def columns(W,j,H,a):
 z=P([0,1]);tc=chart(0,z);outcols=[]
 for ch in range(8):
  e=1-2*(ch%2);label=e*(ch//2)%4;rr=[]
  for row in W:
   F=[P([]) for _ in range(7)];ii=ids_for(row);pl,qc=extras(row,j,H)
   for key,wt,d in terms(row,j,H):
    k,l,h=interval(d,a,(a+min(cap,a+Q(1,10**12)))/2) # only pick interval index
    K=(Q0,cap) if d['kind']=='aux' else (hom if d['kind']=='hom' else signed)(KEY,d['f']).K
    uu=(z-K[k])/(K[k+1]-K[k]);perm=[(d['sg']*r+d['turn'])%4 for r in range(4)]
    pp,pi=piece(d,k,d['sg']*e,perm[label],j);weight=wt*d['weight']
    for r in range(4):F[r]+=weight*pp.row[2][perm[r]](uu)*tc.O
    F[4]-=weight*pp.row[4](uu)*tc.O
   for d in range(7):F[d]+=pl[d]*tc.O+qc[d]*tc.q
   for r in range(1,4):F[r]-=ii[r-1]*tc.O
   F[4]-=ii[3]*tc.O
   F[5]+=(ii[label-1] if label else 0)*tc.O+ii[3]*tc.q+ii[4]*e*tc.p
   rr.append(F)
  outcols.append(rr)
 return outcols

def valid(T,M,a,b):
 n=len(T[0]);u=P([a,b-a]);ps=[]
 for rows in T:
  for i in range(n):
   for k in range(i,n):
    for e in range(2):ps.append(sum(rows[i][d]*M[d,2*k+e]+rows[k][d]*M[d,2*i+e] for d in range(7))(u))
 return min(bern(12)*matrix(ps,12))>0

def subdivisions(T,M,a,b,depth=0):
 if valid(T,M,a,b):yield a,b
 else:
  assert depth<22,('unresolved scalar',a,b,depth)
  mid=(a+b)/2
  yield from subdivisions(T,M,a,mid,depth+1);yield from subdivisions(T,M,mid,b,depth+1)

def proposed_width(W,j,H,a,b,den,zd,M):
 from low_width import basis_magnitudes
 bound=0
 for ch in range(8):
  e=1-2*(ch%2);label=e*(ch//2)%4;bm=[]
  for row in W:
   ts=[]
   for key,wt,d in terms(row,j,H):
    k,l,h=interval(d,a,b);perm=[(d['sg']*r+d['turn'])%4 for r in range(4)];pp,pi=piece(d,k,d['sg']*e,perm[label],j)
    cs=[[raw.intval(pp.row[2][perm[r]][i]) for i in range(5)] for r in range(4)]
    dd=[raw.intval(pp.row[4][i]) for i in range(5)]
    ts.append((cs,dd,wt*d['weight'],int(l*den),int(h*den)))
   pl,qc=extras(row,j,H);bm.append(basis_magnitudes(den,zd,int(a*zd),int(b*zd),label,e,ts,ids_for(row),pl,qc))
  for i in range(len(W)):
   for k in range(i,len(W)):
    for ee in range(2):
     value=sum(bm[i][d]*abs(int(M[d,2*k+ee]))+bm[k][d]*abs(int(M[d,2*i+ee])) for d in range(7))+4096
     bound=max(bound,value)
 return max(1600,bound.bit_length()+1)

def finmatch(xs):
 return '(fun i => Fin.elim0 i)' if not xs else '(fun i => Fin.cases '+xs[0]+' '+finmatch(xs[1:])+' i)'

def emit(idx):
 st=time.monotonic();V,j,L,H,W=prepare(idx);n=len(V);rawused=sorted({rindex[d['f']] for row in W for _,_,d in terms(row,j,H) if d['kind']=='raw'});homused=sorted({aliases[d['f']] for row in W for _,_,d in terms(row,j,H) if d['kind']=='hom'});needaux=any(d['kind']=='aux' for row in W for _,_,d in terms(row,j,H))
 shared_vectors=KEY!=PRESERVED_FAMILY and not (KEY=='L38' and idx==15)
 prefix=f'namespace C{idx}\n';suffix=f'end C{idx}\n'+end
 imports='import Kuramoto.Middle.LowMoments\nimport Kuramoto.Middle.L31Geometry\n'+''.join(f'import Kuramoto.Middle.LowL31Raw.B{i}Data\n' for i in rawused)+''.join(f'import Kuramoto.Middle.LowL31.{f}Data\n' for f in homused)+(f'import Kuramoto.Middle.LowL31.Aux{j}\n' if needaux else '')
 if not homused:imports+='import Kuramoto.Middle.LowSources\n'  # ms_lean 2026-12-13: raw-only cells (L38 C119/C123) lacked LowLayout/Poly via F*Data
 s=imports+head+prefix
 lo,hi,ps=boxes[idx];s+='def box : Poly.Box := ⟨'+str(lo)+','+str(hi)+',['+','.join('⟨'+','.join(map(str,p))+'⟩' for p in ps)+']⟩\n'
 s+=f'theorem geometry : box=L31Geometry.boxes.getD {idx} ⟨0,0,[]⟩ := rfl\n'
 M=moments(V,L,H,j)
 for e in range(2):s+=f'def mom{e} : Fin box.vs.length → LowScalar.Moment := '+vec(['⟨⟨'+vec([M[d,2*i+e] for d in range(4)])+f',{M[4,2*i+e]},{M[5,2*i+e]}⟩,{M[6,2*i+e]}⟩' for i in range(n)])+'\n'
 s+='def moments (e : Bool) := if e then mom1 else mom0\n'
 s+=f'theorem matched : LowMoments.check box {j} moments=true := by decide +kernel\n'
 s+='theorem common : ∀ e i k,(moments e i).affine.one=(moments e k).affine.one := by decide +kernel\n'
 for ri,row in enumerate(W):
  tt=terms(row,j,H);pl,qc=extras(row,j,H)
  if shared_vectors:
   s+=f'def rowIds{ri} : Fin 5 → ℤ := '+vec(ids_for(row))+'\n'
   s+=f'def rowPlain{ri} : Fin 7 → ℤ := '+vec(pl)+'\n'
   s+=f'def rowQcoeff{ri} : Fin 7 → ℤ := '+vec(qc)+'\n'
  for field,values in [('plain',pl),('qcoeff',qc)]:
   lhs='(row'+('Plain' if field=='plain' else 'Qcoeff')+str(ri)+' d:ℚ)' if shared_vectors else '(('+vec(values)+' : Fin 7 → ℤ) d:ℚ)'
   s+=f'theorem {field}Matched{ri} : ∀ d : Fin 7,'+lhs+'=∑ i : Fin '+str(len(tt))+',('+ '('+vec([wt*d['weight'] for _,wt,d in tt])+' : Fin '+str(len(tt))+' → ℤ) i:ℚ)*('+vec([qlist(d[field]) for _,_,d in tt])+' i d) := by decide +kernel\n'
 (out/f'C{idx}Moments.lean').write_text(s+suffix)
 # One fixed recipe for every geometry vertex; shared across all angular blocks.
 # Raw-only recipes cannot rely on a Hom/Aux import to expose LowSources.raw.
 # Preserve the already generated L31 bank; its actual closures were checked.
 imports='import Kuramoto.Middle.LowPacket\n'+('import Kuramoto.Middle.LowSources\n' if KEY!=PRESERVED_FAMILY and not homused and not needaux else '')+f'import Kuramoto.Middle.LowL31.C{idx}Moments\n'+''.join(f'import Kuramoto.Middle.LowL31Raw.B{i}\n' for i in rawused)+''.join(f'import Kuramoto.Middle.LowL31.{f}\n' for f in homused)
 s=imports+head+prefix
 for ri,row in enumerate(W):
  tt=terms(row,j,H);s+=f'noncomputable def recipe{ri} : LowLayout.Recipe {j} {qs(H)} where\n  n := {len(tt)}\n'
  s+='  patches := '+vec([d['ref']+'.'+d['patches'] for _,_,d in tt])+'\n  denom := '+vec([d['N'] for _,_,d in tt])+'\n'
  s+='  weight := '+vec([wt*d['weight'] for _,wt,d in tt])+'\n  nonneg := by decide +kernel\n'
  s+='  turn := '+vec([d['turn'] for _,_,d in tt])+'\n  reflect := '+vec(['true' if d['sg']<0 else 'false' for _,_,d in tt])+'\n'
  for field in ['plain','qcoeff']:s+='  '+field+' := '+vec([qlist(d[field]) for _,_,d in tt])+'\n'
  s+='  omega := '+qlist([d['omega'] for _,_,d in tt])+'\n  checked := by\n    intro i; fin_cases i\n'
  for key,wt,d in tt:
   if d['kind']=='raw':s+=f'    · apply LowLayout.paid_congr (LowSources.raw {d["ref"]}.prices {d["turn"]} {j} '+('true' if d['sg']<0 else 'false')+f' {qs(H)}) <;> decide +kernel\n'
   elif d['kind']=='hom':
    if d.get('theta') is None:s+=f'    · apply LowLayout.paid_congr ({d["ref"]}.paid {d["turn"]} {j} '+('true' if d['sg']<0 else 'false')+f' {qs(H)}) <;> decide +kernel\n'
    else:
     alias=aliases[d['f']]
     s+=f'    · apply LowLayout.paid_congr (LowSources.credited Fields.{alias}.packet Fields.{alias}.packetSigns Hom.{alias}.scale (by decide +kernel) 1000 Hom.{alias}.xs0 Hom.{alias}.proxies {d["turn"]} {j} (by decide +kernel) '+('true' if d['sg']<0 else 'false')+f' (by decide +kernel) {qs(d["theta"])} {qs(H)} (by decide +kernel) '+('true' if KEY in ['L38','L50'] else 'false')+') <;> decide +kernel\n'
   else:s+=f'    · apply LowLayout.paid_congr (LowAux.paid {S} (by decide +kernel) {j} (by decide +kernel) 1000 Aux{j}.xs0 Aux{j}.checked {qs(d["theta"])} {qs(H)} (by decide +kernel) '+('true' if d['mode'] else 'false')+') <;> decide +kernel\n'
  s+='  budget := by decide +kernel\n  ids := '+(f'rowIds{ri}' if shared_vectors else vec(ids_for(row)))+'\n'
 s+=f'noncomputable def recipes : Fin box.vs.length → LowLayout.Recipe {j} {qs(H)} := '+vec([f'recipe{i}' for i in range(n)])+'\n'
 (out/f'C{idx}Recipes.lean').write_text(s+suffix)
 KK=sorted({Q0,cap}|{x for row in W for _,_,d in terms(row,j,H) if d['kind']!='aux' for x in (hom if d['kind']=='hom' else signed)(KEY,d['f']).K if x<cap})
 parts=[]
 for a,b in zip(KK,KK[1:]):
  T=columns(W,j,H,a)
  parts+=list(subdivisions(T,M,a,b))
 for ki,(a,b) in enumerate(parts):
  den=lcm(*(int(v.denominator) for row in W for _,_,d in terms(row,j,H) for v in interval(d,a,b)[1:]));zd=lcm(int(a.denominator),int(b.denominator))
  width=proposed_width(W,j,H,a,b,den,zd,M)
  width=width_overrides.get(f'{idx}:{ki}',width)
  s=f'import Kuramoto.Middle.LowL31.C{idx}Moments\n'+head+prefix+f'namespace K{ki}\n'
  for ch in range(8):
   e=1-2*(ch%2);label=e*(ch//2)%4;s+=f'def source{ch} : Source := ⟨{den},{zd},{int(a*zd)},{int(b*zd)},{label},{e}⟩\n'
   for ri,row in enumerate(W):
    ts=[]
    for key,wt,d in terms(row,j,H):
     k,l,h=interval(d,a,b);perm=[(d['sg']*r+d['turn'])%4 for r in range(4)];pp,pi=piece(d,k,d['sg']*e,perm[label],j)
     ts.append('⟨'+f'{d["ref"]}.p{pi},{wt*d["weight"]},{int(l*den)},{int(h*den)},'+vec(perm)+'⟩')
    pl,qc=extras(row,j,H)
    ids_expr=f'rowIds{ri}' if shared_vectors else vec(ids_for(row))
    plain_expr=f'rowPlain{ri}' if shared_vectors else vec(pl)
    qcoeff_expr=f'rowQcoeff{ri}' if shared_vectors else vec(qc)
    s+=f'def row{ch}_{ri} : LowScalar.Row := ⟨⟨['+','.join(ts)+'],'+ids_expr+'⟩,'+plain_expr+','+qcoeff_expr+'⟩\n'
   s+=f'def rows{ch} : Fin box.vs.length → LowScalar.Row := '+vec([f'row{ch}_{ri}' for ri in range(n)])+'\n'
   s+=f'theorem checked{ch} : LowScalar.checkAll {width} source{ch} rows{ch} moments=true := by decide +kernel\n'
   s+=f'theorem positive{ch} : ∀ i k e,∀ u∈UnitI,0<(rows{ch} i).value source{ch} (moments e k) u+(rows{ch} k).value source{ch} (moments e i) u := LowScalar.checkAll_sound source{ch} rows{ch} moments (by decide +kernel) (by decide +kernel) checked{ch}\n'
   s+=f'theorem fee{ch} : ∀ i,0≤(rows{ch} i).plain 6 ∧ 0≤(rows{ch} i).qcoeff 6 := by decide +kernel\n'
  if KEY==PRESERVED_FAMILY and idx==106 and ki==0:
   s=s.replace('namespace Kuramoto.Middle.'+KEY+'\n','set_option profiler true\nset_option profiler.threshold 100\nnamespace Kuramoto.Middle.'+KEY+'\n',1)
  (out/f'C{idx}K{ki}Scalar.lean').write_text(s+f'end K{ki}\n'+suffix)
  s=f'import Kuramoto.Middle.LowL31.C{idx}K{ki}Scalar\nimport Kuramoto.Middle.LowL31.C{idx}Recipes\n'+head+prefix+f'namespace K{ki}\n'
  for ch in range(8):
   e=1-2*(ch%2);label=e*(ch//2)%4
   for ri,row in enumerate(W):
    tt=terms(row,j,H);rn=f'row{ch}_{ri}';tv=vec([f'{rn}.affine.terms[{i}]' for i in range(len(tt))]);s+=f'def termsFn{ch}_{ri} : Fin {len(tt)} → SignedScalar.Term := '+tv+'\n'
    s+=f'noncomputable def layout{ch}_{ri} : LowLayout.Layout recipe{ri} source{ch} {rn} where\n  terms := termsFn{ch}_{ri}\n  eq := rfl\n  ids := rfl\n  fits := by\n    have hh : ∀ i,LowLayout.NumericFits recipe{ri} i source{ch} (termsFn{ch}_{ri} i) := by\n      unfold recipe{ri}\n      decide +kernel\n    intro i\n    apply LowLayout.TermFits.of_numeric ?_ (hh i)\n    fin_cases i\n'
    for key,wt,d in tt:
     k,l,h=interval(d,a,b);perm=[(d['sg']*r+d['turn'])%4 for r in range(4)];pp,pi=piece(d,k,d['sg']*e,perm[label],j)
     mem='List.Mem.head _'
     for _ in range(pi):mem='List.mem_cons_of_mem _ ('+mem+')'
     compact='List.get_mem _ ⟨'+str(pi)+', by decide⟩'
     if KEY==PRESERVED_FAMILY and idx==3 and ki==0:
      s+='    · first | exact '+compact+' | exact '+mem+'\n'
     elif KEY==PRESERVED_FAMILY or (KEY=='L38' and idx==15):
      s+='    · exact '+mem+'\n'
     else:s+='    · exact '+compact+'\n'
    for field in ['plain','qcoeff']:s+='  '+field+' := '+field+'Matched'+str(ri)+'\n'
  s+=f'noncomputable def block : LowPacket.Block recipes moments where\n  lo := {qs(a)}\n  hi := {qs(b)}\n  lt := by decide +kernel\n  src := '+vec([f'source{ch}' for ch in range(8)])+'\n  rows := '+vec([f'rows{ch}' for ch in range(8)])+'\n'
  for field in ['den','label','sign','left','right']:s+='  '+field+' := by decide +kernel\n'
  s+='  layout := '+finmatch([finmatch([f'layout{ch}_{ri}' for ri in range(n)]) for ch in range(8)])+'\n'
  for field in ['fee','positive']:s+='  '+field+' := by\n    intro c\n    fin_cases c\n'+''.join(f'    · exact {field}{ch}\n' for ch in range(8))
  if KEY==PRESERVED_FAMILY and idx==106 and ki==0:
   s=s.replace('namespace Kuramoto.Middle.'+KEY+'\n','set_option profiler true\nset_option profiler.threshold 100\nnamespace Kuramoto.Middle.'+KEY+'\n',1)
  (out/f'C{idx}K{ki}Layout.lean').write_text(s+f'end K{ki}\n'+suffix)
 s=''.join(f'import Kuramoto.Middle.LowL31.C{idx}K{ki}Layout\n' for ki in range(len(parts)))+head+prefix
 s+='noncomputable def blocks : List (LowPacket.Block recipes moments) := ['+','.join(f'K{ki}.block' for ki in range(len(parts)))+']\n'
 s+='theorem cover : LowPacket.spans (R:=recipes) (ms:=moments) 0 (829/1000) blocks := by\n  simp only [blocks,LowPacket.spans]\n  decide +kernel\n'
 s+='theorem exclude {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} (O : OrderedSheets s.θ) (hd : DegreeGE s m)\n  (hp : 0<O.sheets.width) (hb : box.Contains (Exterior.abc O) O.sheets.width) : False := by\n'
 s+=f'  have hz : O.sheets.z≤({qs(H)}:ℝ)^2 := by\n    rw [← O.sheets.width_sq]\n    have hh := hb.2.1\n    have hw := O.sheets.width_nonneg\n    change O.sheets.width*10000≤{hi} at hh\n    have hbound : O.sheets.width≤({qs(H)}:ℝ) := by linarith only [hh]\n    have hprod := mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg (by norm_num : (0:ℝ)≤{qs(H)}) hw)\n    nlinarith only [hprod]\n'
 s+=f'  exact LowPacket.exclude (j:={j}) (b:=box) (R:=recipes) (ms:=moments) (by decide +kernel) O hd hp hb (by norm_num at hz ⊢; exact hz) matched common blocks cover\n'
 (out/f'C{idx}.lean').write_text(s+suffix)
 stat=dict(cell=idx,vertices=n,intervals=len(parts),layouts=8*n*len(parts),paired_tests=8*n*(n+1)*len(parts),seconds=time.monotonic()-st)
 Path(f'l31-cell-{idx}.json').write_text(json.dumps(stat)+'\n');print('CERTIFIED cell proposal',stat,flush=True)
 return stat
