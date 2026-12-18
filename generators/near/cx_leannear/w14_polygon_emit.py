"""Untrusted full-field scalar/layout proposals for closed W14 polygon cells."""
import sys,time,json,ast
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
from w14_samplers import *
from cells import rectangular
out=Path('lean/Kuramoto/Middle/W14Polygons');out.mkdir(exist_ok=True)
boxes=json.load(open('w14-boxes.json'))

def write(p,s):
 if not p.exists() or p.read_text()!=s:p.write_text(s)

def vec(xs):return '!['+','.join(map(str,xs))+']'
def finfn(xs):
 v='(fun i => Fin.elim0 i)'
 for x in reversed(xs):v=f'(Fin.cases {x} {v})'
 return v

def prepare(idx):
 V,j,L,H,W=list(rectangular('W14'))[idx]
 lo,hi,ps=boxes[idx];assert L==Q(lo,10000) and H==Q(hi,10000)
 Vs=[tuple([Q(d-x-y-z,d),Q(x,d),Q(y,d),Q(z,d)]) for x,y,z,d in ps]
 assert set(map(tuple,V))==set(Vs)
 W=[W[V.index(tuple(v))] if tuple(v) in V else W[[tuple(w) for w in V].index(tuple(v))] for v in Vs]
 return Vs,j,L,H,W

def emit(idx):
 st=time.monotonic();V,j,L,H,W=prepare(idx);n=len(V);scale=reserve_scale(W)
 M0=moments(V,L,H,j);M=ZM(6,M0.ncols(),[M0[d,k] for d in range(6) for k in range(M0.ncols())])
 keys=basekeys('W14',W);drefs=sorted(base_ref(k)[0] for k in keys)
 prefix=f'namespace Kuramoto.Middle.W14Polygons.C{idx}\nopen Kuramoto.Near Mu0 SignedScalar PolygonAssembly\nopen PrismAssembly (eval)\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option maxSynthPendingDepth 16\n'
 end=f'end Kuramoto.Middle.W14Polygons.C{idx}\n'
 head='import Kuramoto.Middle.PolygonScalar\nimport Kuramoto.Middle.W14Geometry\n'+''.join('import Kuramoto.Middle.'+r+'Data\n' for r in drefs)
 s=head+prefix
 lo,hi,ps=boxes[idx]
 s+='def box : Poly.Box := ⟨'+str(lo)+','+str(hi)+',['+','.join('⟨'+','.join(map(str,p))+'⟩' for p in ps)+']⟩\n'
 s+=f'theorem exact_geometry : box=W14Geometry.boxes.getD {idx} ⟨0,0,[]⟩ := rfl\n'
 for e in range(2):
  ms=['⟨'+vec([M[d,2*i+e] for d in range(4)])+','+str(M[4,2*i+e])+','+str(M[5,2*i+e])+'⟩' for i in range(n)]
  s+=f'def mom{e} : Fin box.vs.length → Moment := '+vec(ms)+'\n'
 s+='def moments (e : Bool) := if e then mom1 else mom0\n'
 s+='theorem matched : checkMoments box moments=true := by decide +kernel\n'
 s+='theorem common : ∀ e i j, (moments e i).one=(moments e j).one := by decide +kernel\n'
 sources=[];intervals=[];knots=parts(W)
 for a0,b0 in zip(knots,knots[1:]):
  for a,b in splitparts(W,M,scale,a0,b0):
   ki=len(intervals);intervals.append((a,b));den,rs=specs(W,a,b)
   zd=lcm(int(a.denominator),int(b.denominator));zl=int(a*zd);zr=int(b*zd)
   for ch in range(8):
    e=(-1)**(ch%2);label=e*(ch//2)%4;tag=f'K{ki}A{ch}'
    s+=f'def source{tag} : Source := ⟨{den},{zd},{zl},{zr},{label},{e}⟩\n'
    for ri,(row,tt) in enumerate(zip(W,rs)):
     terms=[]
     for name,k,sg,t,wt,l,h in tt:
      perm=[(sg*q+t)%4 for q in range(4)];pi=k*8+int(sg*e<0)*4+perm[label]
      ref,_=base_ref(name)
      terms.append('⟨'+f'{ref}.p{pi},{wt*scale},{int(l*den)},{int(h*den)},'+vec(perm)+'⟩')
     s+=f'def terms{tag}_{ri} : List Term := ['+','.join(terms)+']\n'
     for end0 in [0,1]:
      ii=identities(row,scale,end0)
      s+=f'def row{tag}E{end0}_{ri} : SignedScalar.Row := ⟨terms{tag}_{ri},'+vec(ii)+'⟩\n'
    for end0 in [0,1]:s+=f'def rows{tag}E{end0} : Fin box.vs.length → SignedScalar.Row := '+vec([f'row{tag}E{end0}_{ri}' for ri in range(n)])+'\n'
    s+=f'def sharedTerms{tag} : Fin box.vs.length → List Term := '+vec([f'terms{tag}_{ri}' for ri in range(n)])+'\n'
    for end0 in [0,1]:s+=f'def ids{tag}E{end0} : Fin box.vs.length → Fin 5 → ℤ := '+vec([vec(identities(row,scale,end0)) for row in W])+'\n'
    s+=f'def rows{tag} (e : Bool) (i : Fin box.vs.length) : SignedScalar.Row := ⟨sharedTerms{tag} i, (if e then ids{tag}E1 else ids{tag}E0) i⟩\n'
    sources.append(dict(ki=ki,ch=ch,tag=tag,den=den,zd=zd,zl=zl,zr=zr,label=label,e=e,rs=rs))
 write(out/f'C{idx}Data.lean',s+end)
 for ki in range(len(intervals)):
  s=f'import Kuramoto.Middle.W14Polygons.C{idx}Data\n'+prefix
  for src in [x for x in sources if x['ki']==ki]:
   tag=src['tag'];s+=f'theorem checked{tag} : checkRows 1600 source{tag} rows{tag} moments=true := by decide +kernel\n'
   s+=f'theorem positive{tag} : ∀ i j e, ∀ u ∈ UnitI,\n  0<(rows{tag} e i).value source{tag} (moments e j) u+(rows{tag} e j).value source{tag} (moments e i) u :=\n  checkRows_sound source{tag} rows{tag} moments (by decide) (by decide) checked{tag}\n'
  write(out/f'C{idx}Scalar{ki}.lean',s+end)
 # Layouts and fixed recipes. Each endpoint differs only in exact zero-mean IDs.
 s='import Kuramoto.Middle.PolygonPacket\n'+''.join('import Kuramoto.Middle.W14Members.'+ref.replace('.','_')+'\n' for ref in drefs)+''.join('import Kuramoto.Middle.'+r+'\n' for r in drefs)+''.join(f'import Kuramoto.Middle.W14Polygons.C{idx}Scalar{k}\n' for k in range(len(intervals)))+prefix
 for end0 in [0,1]:
  for ri,row in enumerate(W):
   tt=specs(W,*intervals[0])[1][ri];s+=f'def recipe{end0}_{ri} : Recipe where\n  n := {len(tt)}\n'
   refs=[base_ref(name) for name,k,sg,t,wt,l,h in tt]
   s+='  patches := '+vec([ref+'.'+xs for ref,xs in refs])+'\n'
   s+='  denom := '+vec([str(lcm(1000,*(int(x.denominator) for x in source(name).K))) for name,k,sg,t,wt,l,h in tt])+'\n'
   s+='  checked := by\n    intro i; fin_cases i\n'
   for name,k,sg,t,wt,l,h in tt:
    ref,_=base_ref(name);s+='    · exact '+ref+('.priced' if name in raw_index else '.verified')+'\n'
   s+='  weight := '+vec([wt*scale for name,k,sg,t,wt,l,h in tt])+'\n  nonneg := by intro i; fin_cases i <;> decide +kernel\n'
   s+='  turn := '+vec([t for name,k,sg,t,wt,l,h in tt])+'\n'
   s+='  reflect := '+vec(['true' if sg<0 else 'false' for name,k,sg,t,wt,l,h in tt])+'\n'
   s+='  ids := '+vec(identities(row,scale,end0))+'\n'
  s+=f'def recipes{end0} : Fin box.vs.length → Recipe := '+vec([f'recipe{end0}_{ri}' for ri in range(n)])+'\n'
 s+='def recipes (e : Bool) := if e then recipes1 else recipes0\n'
 for src in sources:
  ki,ch,tag,den=src['ki'],src['ch'],src['tag'],src['den']
  for ri,tt in enumerate(src['rs']):
   fallback=base_ref(tt[0][0])[0]+'.p0'
   s+=f'def terms{tag}Fn_{ri} : Fin {len(tt)} → Term := '+vec([f'(terms{tag}_{ri}.getD {i} ⟨{fallback},0,0,0,id⟩)' for i in range(len(tt))])+'\n'
   for end0 in [0,1]:
    s+=f'def layout{tag}E{end0}_{ri} : Layout recipe{end0}_{ri} source{tag} row{tag}E{end0}_{ri} where\n'
    s+=f'  terms := terms{tag}Fn_{ri}\n  eq := rfl\n  ids := rfl\n  fits := by\n    have hh : ∀ i, NumericFits recipe{end0}_{ri} i source{tag} (terms{tag}Fn_{ri} i) := by unfold recipe{end0}_{ri}; decide +kernel\n    intro i\n    apply TermFits.of_numeric ?_ (hh i)\n    fin_cases i\n'
    for name,k,sg,t,wt,l,h in tt:
     perm=[(sg*q+t)%4 for q in range(4)];pi=k*8+int(sg*src['e']<0)*4+perm[src['label']]
     ref,_=base_ref(name);mref=ref.replace('.','_')
     s+=f'    · exact W14Members.{mref}p{pi}\n'
 for ki,(a,b) in enumerate(intervals):
  ss=[x for x in sources if x['ki']==ki];s+=f'noncomputable def block{ki} : Block recipes moments where\n  lo := ({a})\n  hi := ({b})\n  lt := by decide +kernel\n'
  s+='  src := '+vec(['source'+x['tag'] for x in ss])+'\n'
  s+='  rows := '+vec(['rows'+x['tag'] for x in ss])+'\n'
  for field in ['den','zden','label','sign','left','right']:s+=f'  {field} := by intro c; fin_cases c <;> decide +kernel\n'
  s+='  layout := by\n    intro c e i\n    fin_cases c <;> cases e <;> fin_cases i\n'
  for x in ss:
   for end0 in [0,1]:
    for ri in range(n):s+=f'    · exact ⟨layout{x["tag"]}E{end0}_{ri}⟩\n'
  s+='  sameTerms := by\n    intro c i\n    fin_cases c\n'
  for x in ss:s+=f'    · change sharedTerms{x["tag"]} i = sharedTerms{x["tag"]} i\n      rfl\n'
  s+='  sameWidth := by intro c i; fin_cases c <;> fin_cases i <;> decide +kernel\n'
  s+='  positive := by\n    intro c i j e u hu\n    fin_cases c\n'
  for x in ss:s+=f'    · exact positive{x["tag"]} i j e u hu\n'
 s+='noncomputable def blocks : List (Block recipes moments) := ['+','.join(f'block{k}' for k in range(len(intervals)))+']\n'
 proof='(by unfold spansBlocks; decide +kernel)'
 for _ in intervals:proof='⟨(by decide +kernel),'+proof+'⟩'
 s+='theorem cover : spansBlocks 0 (829/1000) blocks := '+proof+'\n'
 s+='theorem exclude (V : Type) [Fintype V] [Nonempty V] (s : Far.St V)\n    (hd : DegreeGE s m) (O : OrderedSheets s.θ)\n'
 s+=f'    (hc : (W14Geometry.boxes.getD {idx} ⟨0,0,[]⟩).Contains (Exterior.abc O) O.sheets.width) : False := by\n'
 s+='  rw [← exact_geometry] at hc\n  exact polygon_exclude box recipes moments matched common blocks cover O hd hc\n'
 pre,tail=s.split('noncomputable def block0',1)
 layout_lines=[line for line in pre.splitlines() if not line.startswith(f'import Kuramoto.Middle.W14Polygons.C{idx}Scalar')]
 layout='import Kuramoto.Middle.W14Polygons.C'+str(idx)+'Data\n'+'\n'.join(layout_lines)+'\n'
 layout=layout.replace('set_option maxSynthPendingDepth 16\n','set_option maxSynthPendingDepth 16\nnoncomputable section\n')
 write(out/f'C{idx}Layout.lean',layout+'end\n'+end)
 root=f'import Kuramoto.Middle.W14Polygons.C{idx}Layout\n'+''.join(f'import Kuramoto.Middle.W14Polygons.C{idx}Scalar{k}\n' for k in range(len(intervals)))+prefix+'noncomputable def block0'+tail+end
 write(out/f'C{idx}.lean',root)
 result=dict(cell=idx,vertices=n,parts=len(intervals),sources=len(sources),layouts=len(sources)*2*n,paired_tests=len(sources)*n*(n+1),seconds=time.monotonic()-st)
 Path(f'w14-cell-{idx}.json').write_text(json.dumps(result,indent=1)+'\n');print('CERTIFIED proposals',json.dumps(result),flush=True)
 return result
if __name__=='__main__':
 for idx in map(int,sys.argv[1:] or range(16,38)):emit(idx)
