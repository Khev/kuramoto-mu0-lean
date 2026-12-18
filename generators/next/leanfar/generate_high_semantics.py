"""CERTIFIED untrusted concrete HIGH cover adapter generator.
Generated theorems retain typed PhysicalLift and ProjectionChain data parameters.
They do NOT assert those frozen instances have been constructed.
"""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib,re
import farpaths;H=farpaths.WORK;S=json.loads((H/'results/selection.json').read_text())['bands'];O=H/'lean/LeanFar/High';O.mkdir(exist_ok=True);modules=[]
def rat(x,ty='ℚ'):
 q=Q(x);return f'({q.numerator}:{ty})' if q.denominator==1 else f'({q.numerator}/{q.denominator}:{ty})'
def emit(name,imports,body):
 t=''.join('import '+x+'\n' for x in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option autoImplicit false\nnamespace Kuramoto.Mu0.LeanFar.High\nopen _root_.LeanFar\n'+body+'\nend Kuramoto.Mu0.LeanFar.High\n';p=O/(name+'.lean');p.write_text(t);modules.append(dict(module='LeanFar.High.'+name,imports=imports,kind='physical-cover-adapter',bytes=len(t.encode()),sha256=hashlib.sha256(t.encode()).hexdigest()))
def box(name,bounds):
 s=f'def {name} : MomentBox := fun k =>\n'
 for k,l,u in bounds:s+=f'  if k = {k} then ({rat(l)},{rat(u)}) else\n'
 return s+'  (0,1)\n'
for bi,b in enumerate(S):
 bid=f'B{bi:02d}';p=farpaths.archive(b['source']);r=json.loads((p/'record.json').read_text());lo,hi=r['band'];ks=r['window_harmonics'];root=r['initial_box'];rootbounds=[(1,*root[0]),(2,*root[1]),(4,str(1-Q(hi)),str(1-Q(lo)))]+[(k,*iv) for k,iv in zip(ks,root[3:])]
 B=box(bid+'Parent',rootbounds)
 leafargs=[]
 for li,l in enumerate(b['leaves']):
  lid=l['id'];leaf=r['leaves'][l['record_index']];bounds=[(1,*leaf['box'][0]),(2,*leaf['box'][1]),(4,*leaf['box'][2])]+[(k,a,z) for k,a,z in leaf['branch']]
  B+=box(lid+'Box',bounds)
  args=' '.join('s' if False else f'(invariant s {k})' for k in [1,2])+' (D4 s.θ) '+ ' '.join(f'(invariant s {k})' for k in ks)
  B+=f'theorem {lid}_box {{V : Type}} [Fintype V] [Nonempty V] (s : Far.St V)\n    (h : HighFar.Cover.{bid}Leaf{li:02d} {args}) : BoxHolds s {lid}Box := by\n'
  hn=[f'h{i}{side}' for i in range(len(root)) for side in ['l','u']];B+='  rcases h with ⟨'+','.join(hn)+'⟩\n  intro k\n'
  for k,a,z in bounds:
   pos=0 if k==1 else 1 if k==2 else 2 if k==4 else 3+ks.index(k)
   B+=f'  by_cases hk{k} : k = {k}\n  · subst k\n    norm_num [{lid}Box]\n'
   if k==4:B+='    have he : D4 s.θ = 1-invariant s 4 := rfl\n'
   B+=f'    constructor <;> linarith only [h{pos}l,h{pos}u'+(',he' if k==4 else '')+']\n'
  B+=f'  simp only [{lid}Box,'+','.join('if_neg hk'+str(k) for k,a,z in bounds)+']\n  exact ⟨invariant_nonneg s k,invariant_le_one s k⟩\n'
  B+=f'theorem {lid}_exclude (lift : PhysicalLift {lid}Box HighFar.{lid}.Semantic.packet.finiteModel.toModel)\n    {{V : Type}} [Fintype V] [Nonempty V] (s : Far.St V) (hb : BoxHolds s {lid}Box)\n    (hd : DegreeGE s (6929/10000:ℝ)) (hD : 0 < D4 s.θ) : False :=\n  lift.exclude s {lid}Box _ HighFar.{lid}.Semantic.model_infeasible hb hd hD\n'
  leafargs.append(f'(lift{li:02d} : PhysicalLift {lid}Box HighFar.{lid}.Semantic.packet.finiteModel.toModel)')
 B+=f'theorem {bid}_exclude (caps : CapProgram (initialBox {rat(lo)} {rat(hi)}) {bid}Parent)\n    '+'\n    '.join(leafargs)+'\n    {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)\n'+f'    (hd : DegreeGE s (6929/10000:ℝ)) (hlo : {rat(lo,"ℝ")} ≤ D4 s.θ)\n    (hhi : D4 s.θ ≤ {rat(hi,"ℝ")}) : False := by\n'
 B+='  have hD : 0 < D4 s.θ := by linarith only [hlo]\n'
 B+=f'  have hb := caps.from_initial s {rat(lo)} {rat(hi)} hd (by norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]; exact hlo) (by norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]; exact hhi) hD\n'
 for k,a,z in rootbounds:
  if k==4:continue
  B+=f'  have h{k} := hb {k}\n  norm_num [{bid}Parent] at h{k}\n'
 args='(invariant s 1) (invariant s 2) (D4 s.θ) '+' '.join(f'(invariant s {k})' for k in ks)
 B+=f'  have root : HighFar.Cover.{bid}Root {args} :=\n    ⟨h1.1,h1.2,h2.1,h2.2,hlo,hhi,'+','.join(f'h{k}.1,h{k}.2' for k in ks)+'⟩\n'
 B+=f'  have hc := HighFar.Cover.{bid}cover {args} root\n'
 if len(b['leaves'])>1:B+='  rcases hc with '+ ' | '.join(f'hc{i:02d}' for i in range(len(b['leaves'])))+'\n'
 for li,l in enumerate(b['leaves']):
  lid=l['id'];prefix='  · ' if len(b['leaves'])>1 else '  ';hn=f'hc{li:02d}' if len(b['leaves'])>1 else 'hc'
  B+=prefix+f'exact {lid}_exclude lift{li:02d} s ({lid}_box s {hn}) hd hD\n'
 B+=f'#print axioms {bid}_exclude\n'
 emit(bid,['LeanFar.PhysicalPrograms','HighFar.Cover.'+bid]+['HighFar.'+l['id']+'.Semantic' for l in b['leaves']],B)
B='structure Certificates where\n'
for bi,b in enumerate(S):
 bid=f'B{bi:02d}';r=json.loads((farpaths.archive(b['source'])/'record.json').read_text());lo,hi=r['band'];B+=f'  caps{bid} : CapProgram (initialBox {rat(lo)} {rat(hi)}) {bid}Parent\n'
 for l in b['leaves']:
  lid=l['id'];B+=f'  lift{lid} : PhysicalLift {lid}Box HighFar.{lid}.Semantic.packet.finiteModel.toModel\n'
B+='\ndef HighExclusion : Prop :=\n  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s (6929/10000:ℝ) →\n    (3/10:ℝ) ≤ D4 s.θ → D4 s.θ ≤ 1 → False\n'
B+='theorem high_of_certificates (c : Certificates) : HighExclusion := by\n  intro V _ _ s hd hlo hhi\n  have hc := HighFar.Cover.highBandCover (D4 s.θ) hlo hhi\n  rcases hc with '+' | '.join('h'+str(i) for i in range(len(S)))+'\n'
for bi,b in enumerate(S):
 bid=f'B{bi:02d}';B+=f'  · exact {bid}_exclude c.caps{bid} '+' '.join('c.lift'+l['id'] for l in b['leaves'])+f' s hd h{bi}.1 h{bi}.2\n'
B+='\ndef BottomExclusion : Prop :=\n  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s (6929/10000:ℝ) →\n    (17/100:ℝ) ≤ D4 s.θ → D4 s.θ ≤ (3/10:ℝ) → False\n'
B+='theorem far_of_bottom_high (bottom : BottomExclusion) (high : HighExclusion) : FarExclusion := by\n  intro V _ _ s hd hlo hhi\n  rcases le_total (D4 s.θ) (3/10:ℝ) with h | h\n  · exact bottom V s hd hlo h\n  · exact high V s hd h hhi\n'
B+='#print axioms high_of_certificates\n#print axioms far_of_bottom_high\n'
emit('All',['LeanFar.High.'+f'B{i:02d}' for i in range(len(S))]+['HighFar.Cover.Bands'],B)
(H/'results/round3-high-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='Conditional cover assembly, no frozen semantics/cap instance asserted',modules=modules),indent=2)+'\n');print('CERTIFIED generated',len(modules),'concrete HIGH cover adapters; build pending')
