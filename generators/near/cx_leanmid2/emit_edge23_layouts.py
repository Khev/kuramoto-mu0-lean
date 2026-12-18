"""Untrusted concrete recipes/layouts for both actual M6 edge23 cells."""
from pathlib import Path
exec(Path('emit_m6_edge23.py').read_text().split('# Proxy price rows')[0])
meta=json.loads(Path('m6-edge23-proposals.json').read_text())
rawstats={r['index']:r for r in json.load(open('m6-rational-stats.json'))}
head='namespace Kuramoto.Middle.M6Edge23\nopen Kuramoto.Near Mu0 SignedScalar TiltedScalar\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
keysfor=lambda row,hom: [(k,w) for k,w in sorted(row.items()) if not auxiliary(k) and hasattr(decode('M6',k)[1],'Z')==hom]

def rawids(row):
 rr=[row.get(k,0)*S for k in ids]
 for k,wt in keysfor(row,False):rr[3]+=int(wt*S*decode('M6',k)[1].res)
 return rr
used=sorted({rawaliases[decode('M6',k)[0]] for row in WALL for k,w in keysfor(row,False)})
aliases=sorted({homaliases[decode('M6',k)[0]] for k in hkeys})
s='import Kuramoto.Middle.PaidLayout\n'+''.join(f'import Kuramoto.Middle.M6RationalBases.B{i}\n' for i in used)+''.join(f'import Kuramoto.Middle.M6Sources.{f}\n' for f in aliases)+'import Kuramoto.Middle.M6Edge23.Proxies\nimport Kuramoto.Middle.M6Edge23.Moments\n'+head
for ci,(V,j,L,H,W) in enumerate(C):
 s+=f'namespace C{ci}\n'
 for ri,row in enumerate(W):
  raw=keysfor(row,False);hom=keysfor(row,True)
  s+=f'abbrev R{ri} : PaidLayout.Recipe 2 := {{ raw := {{\n  n := {len(raw)}\n  patches := '+vec([f'M6RationalBases.B{rawaliases[decode("M6",k)[0]]}.xs0' for k,w in raw])+'\n  denom := '+vec([rawstats[rawaliases[decode('M6',k)[0]]]['denominator'] for k,w in raw])+'\n  checked := by\n    intro i; fin_cases i\n'
  for k,w in raw:s+=f'    · exact M6RationalBases.B{rawaliases[decode("M6",k)[0]]}.prices\n'
  s+='  weight := '+vec([w*S for k,w in raw])+'\n  nonneg := by decide +kernel\n  turn := '+vec([decode('M6',k)[3] for k,w in raw])+'\n  reflect := '+vec(['true' if decode('M6',k)[2]<0 else 'false' for k,w in raw])+'\n  ids := '+vec(rawids(row))+' }\n'
  s+=f'  n := {len(hom)}\n  dense := '+vec([f'⟨_,_,Fields.{homaliases[decode("M6",k)[0]]}.packet,Fields.{homaliases[decode("M6",k)[0]]}.packetSigns,scale,by decide,{w},by decide,{qstr(decode("M6",k)[4])},{decode("M6",k)[3]},'+('true' if decode('M6',k)[2]<0 else 'false')+',by decide⟩' for k,w in hom])+' }\n'
 s+=f'abbrev recipes : Fin {len(V)} → PaidLayout.Recipe 2 := '+vec([f'R{i}' for i in range(len(V))])+f'\nend C{ci}\n'
s+='end Kuramoto.Middle.M6Edge23\n'
import re
s=re.sub(r' := \{ raw := \{\n(.*?) \}\n  n :=',lambda m:' := {\n  raw := {\n'+'\n'.join('  '+x for x in m[1].split('\n'))+'\n  }\n  n :=',s,flags=re.S)
for ci,(_,_,_,_,W) in enumerate(C):
 rawused=sorted({rawaliases[decode('M6',k)[0]] for row in W for k,w in keysfor(row,False)})
 homused=sorted({homaliases[decode('M6',k)[0]] for row in W for k,w in keysfor(row,True)})
 prefix='import Kuramoto.Middle.PaidLayout\n'+''.join(f'import Kuramoto.Middle.M6RationalBases.B{i}\n' for i in rawused)+''.join(f'import Kuramoto.Middle.M6Sources.{f}\n' for f in homused)+'import Kuramoto.Middle.M6Edge23.Proxies\nimport Kuramoto.Middle.M6Edge23.Moments\n'+head
 body=s.split(f'namespace C{ci}\n')[1].split(f'end C{ci}\n')[0]
 (out/f'Recipes{ci}.lean').write_text(prefix+f'namespace C{ci}\n'+body+f'end C{ci}\nend Kuramoto.Middle.M6Edge23\n')
(out/'Recipes.lean').write_text(''.join(f'import Kuramoto.Middle.M6Edge23.Recipes{ci}\n' for ci in range(len(C))))
def finmatch(xs):
 return '(fun i => Fin.elim0 i)' if not xs else '(fun i => Fin.cases '+xs[0]+' '+finmatch(xs[1:])+' i)'
roots=[]
for ci,(V,j,L,H,W) in enumerate(C):
 for ki,(aa,bb) in enumerate(meta['cells'][ci]['angular_intervals']):
  a,b=Q(aa),Q(bb);ns=f'C{ci}K{ki}';roots.append(ns+'Layout')
  s=f'import Kuramoto.Middle.M6Edge23.{ns}\nimport Kuramoto.Middle.M6Edge23.Recipes{ci}\nimport Kuramoto.Middle.PaidPacket\n'+head+f'namespace {ns}\nopen C{ci}\n'
  for ch in range(8):
   e=1-2*(ch%2);label=e*(ch//2)%4
   for ri,row in enumerate(W):
    raw=keysfor(row,False);hom=keysfor(row,True);nr,nh=len(raw),len(hom);rn=f'row{ch}_{ri}';name=f'lay{ch}_{ri}'
    rawterms=vec([f'{rn}.affine.terms[{i}]' for i in range(nr)])
    homterms=vec([f'{rn}.affine.terms[{nr+i}]' for i in range(nh)])
    s+=f'def {name} : PaidLayout.Layout R{ri} source{ch} {rn} := {{\n  raw := ⟨List.take {nr} {rn}.affine.terms,{rn}.affine.ids⟩\n  rawLayout := {{\n    terms := {rawterms}\n    eq := rfl\n    ids := rfl\n    fits := by\n      intro i; fin_cases i\n'
    for ii,(k,w) in enumerate(raw):
     f,d,sg,t,th=decode('M6',k);pidx=next(i for i in range(len(d.K)-1) if d.K[i]<=a<b<=d.K[i+1])*8+int(sg*e<0)*4+(sg*label+t)%4
     mem='List.Mem.head _'
     for _ in range(pidx):mem='List.mem_cons_of_mem _ ('+mem+')'
     s+=f'      · exact PolygonAssembly.TermFits.of_numeric (by exact {mem}) (by decide +kernel)\n'
    s+='  }\n  terms := '+homterms+'\n  fits := '+finmatch([
      '(by exact PaidLayout.Fits.of_position '+
      f'(Fields.{homaliases[decode("M6",k)[0]]}.packet.pieces.get ⟨{(decode("M6",k)[2]*label+decode("M6",k)[3])%4*10+int(decode("M6",k)[2]*e<0)*5+next(i for i in range(len(decode("M6",k)[1].K)-1) if decode("M6",k)[1].K[i]<=a<b<=decode("M6",k)[1].K[i+1])},by decide⟩)'+
      ' (List.get_mem _ _) (by decide +kernel) (H'+str(hindex[k])+'.matched '+
      str((decode("M6",k)[2]*label+decode("M6",k)[3])%4*10+int(decode("M6",k)[2]*e<0)*5+next(i for i in range(len(decode("M6",k)[1].K)-1) if decode("M6",k)[1].K[i]<=a<b<=decode("M6",k)[1].K[i+1]))+'))'
      for k,w in hom])+'\n'
    s+='  terms_eq := rfl\n  ids_eq := rfl\n  fee_eq := by decide +kernel }\n'
  s+=f'def block : PaidPacket.Block (b:=C{ci}.box) C{ci}.recipes C{ci}.moments := {{\n  lo := {qstr(a)}\n  hi := {qstr(b)}\n  lt := by norm_num\n  src := '+vec([f'source{i}' for i in range(8)])+'\n  rows := '+vec([f'rows{i}' for i in range(8)])+'\n'
  for field in ['den','label','sign','left','right']:s+=f'  {field} := by decide +kernel\n'
  s+='  layout := '+finmatch([finmatch([f'lay{ch}_{ri}' for ri in range(len(V))]) for ch in range(8)])+'\n'
  s+='  fee := by\n    intro c; fin_cases c\n'+''.join(f'    · exact fee{i}\n' for i in range(8))
  s+='  positive := by\n    intro c; fin_cases c\n'+''.join(f'    · exact positive{i}\n' for i in range(8))+'}\n'
  s+=f'end {ns}\nend Kuramoto.Middle.M6Edge23\n';(out/(ns+'Layout.lean')).write_text(s)
for ci,(V,j,L,H,W) in enumerate(C):
 s=''.join(f'import Kuramoto.Middle.M6Edge23.C{ci}K{ki}Layout\n' for ki in range(meta['cells'][ci]['intervals']))+head+'noncomputable section\n'
 s+=f'namespace C{ci}\ndef blocks : List (PaidPacket.Block (b:=box) recipes moments) := ['+','.join(f'C{ci}K{ki}.block' for ki in range(meta['cells'][ci]['intervals']))+']\n'
 s+='theorem cover : PaidPacket.spans (j:=2) (b:=box) (R:=recipes) (ms:=moments) 0 (829/1000) blocks := by simp only [blocks,PaidPacket.spans] <;> decide +kernel\n'
 s+='theorem exclude {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}\n    (O : OrderedSheets s.θ) (hd : DegreeGE s m) (hp : 0 < O.sheets.width)\n    (hb : box.Contains (Exterior.abc O) O.sheets.width) : False :=\n  PaidPacket.exclude (j:=2) (b:=box) (R:=recipes) (ms:=moments) (Or.inr rfl) O hd hp hb matched common blocks cover\n'
 s+=f'end C{ci}\nend\nend Kuramoto.Middle.M6Edge23\n'
 (out/f'C{ci}Complete.lean').write_text(s)
Path('lean/Kuramoto/Middle/M6Edge23Cells.lean').write_text(''.join(f'import Kuramoto.Middle.M6Edge23.C{ci}Complete\n' for ci in range(len(C))))
print('CERTIFIED proposed recipes/layouts',len(roots))
