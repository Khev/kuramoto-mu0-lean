"""Untrusted W-prism scalar proposals. Lean computes from actual signed Patch definitions."""
import sys,time,json
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
import w6_projection
from emit_prism_controls import *
from math import lcm

def v4(xs):return '!['+','.join(map(str,xs))+']'
def moment(M,i,e):
 return '⟨'+v4([int(M[d,2*i+e]) for d in range(4)])+','+str(M[4,2*i+e])+','+str(M[5,2*i+e])+'⟩'

def emit(key,names,start=0,stop=None):
 st=time.monotonic();names=['t5','t4'];bases=sorted(basekeys(key,[w for *_,ws in target_prisms(key,names) for w in ws]));aliases={f:i for i,f in enumerate(bases)}
 out=Path('lean/Kuramoto/Middle/PrismSigned');out.mkdir(parents=True,exist_ok=True)
 cs=list(target_prisms(key,names));stats=[]
 for idx,(family,order,path,V,L,H,W) in enumerate(cs):
  if idx<start or stop is not None and idx>=stop:continue
  MM=[integer(QM([v[2*r+e] for v in V for e in range(2)]).transpose()) for r in range(2)]
  reserve_scale=lcm(*(int(decode(key,k)[1].res.denominator) for row in W for k in row if not auxiliary(k)))
  used=sorted({aliases[decode(key,k)[0]] for w in W for k in w if not auxiliary(k)})
  head='import Kuramoto.Middle.SignedScalar\n'+''.join(f'import Kuramoto.Middle.W6Bases.B{i}Data\n' for i in used)
  s=head+f'namespace Kuramoto.Middle.PrismSigned.{key}C{idx}\nopen SignedScalar Kuramoto.Near\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
  for r,M in enumerate(MM):
   for e in range(2):
    s+=f'def mom{r}{e} : Fin 3 → Moment := '+v4([moment(M,i,e) for i in range(3)])+'\n'
  s+='def moments (r e : Bool) : Fin 3 → Moment := if r then (if e then mom11 else mom10) else (if e then mom01 else mom00)\n'
  parts=0
  for ki,(x,y,TT) in enumerate(exact_tables(key,W)):
   for si,(a,b,AA) in enumerate(subparts(TT,MM,x,y)):
    parts+=1
    terms=[];den=1
    for row in W:
     termsrow=[]
     for k,wt in sorted(row.items()):
      if auxiliary(k):continue
      f,D,sg,t,th=decode(key,k);assert th is None
      interval=next(i for i in range(len(D.K)-1) if D.K[i]<=a<b<=D.K[i+1])
      l=(a-D.K[interval])/(D.K[interval+1]-D.K[interval]);h=(b-D.K[interval])/(D.K[interval+1]-D.K[interval])
      den=lcm(den,int(l.denominator),int(h.denominator))
      termsrow.append((aliases[f],interval,sg,t,wt,l,h))
     terms.append(termsrow)
    zd=lcm(int(a.denominator),int(b.denominator));zl=int(a*zd);zr=int(b*zd)
    for ch in range(8):
     e=(-1)**(ch%2);label=e*(ch//2)%4;tag=f'K{ki}S{si}A{ch}'
     s+=f'def source{tag} : Source := ⟨{den},{zd},{zl},{zr},{label},{e}⟩\n'
     for row,termsrow in enumerate(terms):
      tt=[]
      for bi,interval,sg,t,wt,l,h in termsrow:
       perm=[(sg*j+t)%4 for j in range(4)];j=perm[label];pi=interval*8+int(sg*e<0)*4+j
       tt.append('⟨'+f'W6Bases.B{bi}.p{pi},{wt*reserve_scale},{int(l*den)},{int(h*den)},'+v4(perm)+'⟩')
      ids0=[W[row].get(k,0)*reserve_scale for k in ids]
      ids0[3]+=sum(int(wt*reserve_scale*signed(key,bases[bi]).res) for bi,interval,sg,t,wt,l,h in termsrow)
      s+=f'def row{tag}_{row} : Row := ⟨['+','.join(tt)+'],'+v4(ids0)+'⟩\n'
     s+=f'def rows{tag} : Fin 3 → Row := '+v4([f'row{tag}_{i}' for i in range(3)])+'\n'
     s+=f'theorem checked{tag} : checkAll 960 source{tag} rows{tag} moments = true := by decide +kernel\n'
     s+=f'theorem positive{tag} : ∀ i j r e, ∀ u ∈ UnitI,\n  0<(rows{tag} i).value source{tag} (moments r e j) u+(rows{tag} j).value source{tag} (moments r e i) u :=\n'
     s+=f'  checkAll_sound source{tag} rows{tag} moments (by decide) (by decide) checked{tag}\n'
  s+=f'end Kuramoto.Middle.PrismSigned.{key}C{idx}\n'
  (out/f'{key}C{idx}.lean').write_text(s)
  stats.append(dict(cell=idx,family=family,order=order,path=path,parts=parts,charts=8*parts,paired_tests=8*parts*24,bytes=len(s.encode())))
  Path(f'signed-scalar-{key}.json').write_text(json.dumps(stats,indent=2)+'\n')
  print('CERTIFIED proposed signed scalars',key,idx,stats[-1],'NUMERICAL',time.monotonic()-st,flush=True)
 Path(f'lean/Kuramoto/Middle/{key}SignedScalar.lean').write_text(''.join(f'import Kuramoto.Middle.PrismSigned.{key}C{x["cell"]}\n' for x in stats))
if __name__=='__main__':emit(sys.argv[1],[sys.argv[2]],*map(int,sys.argv[3:]))
