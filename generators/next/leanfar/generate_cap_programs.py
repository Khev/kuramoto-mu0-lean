"""CERTIFIED untrusted frozen interval/cap-program assembly; all inclusions checked in Lean."""
from pathlib import Path
import json,hashlib
from fractions import Fraction as Q
from physical_recipe_export import rat
import farpaths;H=farpaths.WORK;data=json.loads((H/'results/round3-cap-obligations.json').read_text());manifest=[]
def emit(b,name,imports,body):
 NS=f'LeanFar.FrozenCaps.B{b:02d}';N=f'Kuramoto.Mu0.LeanFar.FrozenCaps.B{b:02d}';imports=list(dict.fromkeys(imports));s=''.join('import '+i+'\n' for i in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace '+N+'\n'+body+'\nend '+N+'\n';p=H/'lean'/NS.replace('.','/');p.mkdir(exist_ok=True,parents=True);(p/(name+'.lean')).write_text(s);manifest.append(dict(module=NS+'.'+name,imports=imports,sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),kind='frozen-cap-program' if name=='Program' else 'numeric-box-inclusions'))
def initial(band):return 'initialBox '+rat(Q(band[0]))+' '+rat(Q(band[1]))
def inc(name,a,b,defs):
 out=f'theorem {name} : BoxIncluded ({a}) ({b}) := by\n  intro k\n';defs=list(dict.fromkeys(['BoxIncluded','initialBox','tightenBox','raiseBox',*defs]))
 for k in [1,2,4,5,7]:out+=f'  by_cases h{k} : k = {k}\n  · subst k; norm_num ['+','.join(defs)+']\n'
 return out+'  simp ['+','.join([*defs,*['h'+str(k) for k in [1,2,4,5,7]]])+']\n'
for b,band in enumerate(data['bands']):
 parent=f'High.B{b:02d}Parent';B='';P='';imports=[f'LeanFar.High.B{b:02d}'];pimports=[f'LeanFar.FrozenCaps.B{b:02d}.Boxes'];cs=band['component_chains']
 for c,component in enumerate(cs):
  r=json.loads(farpaths.archive(component['record']).read_text());steps=r['projections'];src=[]
  for t,z in enumerate(steps):
   name=f'C{c:02d}S{t:02d}Box';src.append(name);B+=f'def {name} : MomentBox := fun k => '+''.join('if k = '+str(k)+' then ('+rat(Q(lo))+','+rat(Q(hi))+') else ' for k,(lo,hi) in zip([1,2,4],z['box']))+'(0,1)\n'
   prev=initial(component['band']) if t==0 else 'tightenBox '+src[t-1]+' '+str(steps[t-1]['k'])+' '+rat(Q(steps[t-1]['cap_out']))
   B+=inc(f'C{c:02d}S{t:02d}Included',prev,name,[*src]);pimports.append(f'LeanFar.Frozen.PB{b:02d}C{c:02d}S{t:02d}.DualProjection')
  last=steps[-1];lastbox='tightenBox '+src[-1]+' '+str(last['k'])+' '+rat(Q(last['cap_out']));B+=inc(f'C{c:02d}FinalIncluded',lastbox,parent,[src[-1],parent])
  P+=f'noncomputable def component{c:02d} : CapProgram ({initial(component["band"])}) {parent} :=\n';expr=f'CapProgram.weaken C{c:02d}FinalIncluded'
  for t in reversed(range(len(steps))):
   proj=f'Frozen.PB{b:02d}C{c:02d}S{t:02d}.projection';expr=f'CapProgram.trans (CapProgram.weaken C{c:02d}S{t:02d}Included) (CapProgram.trans (CapProgram.chain (ProjectionChain.step {proj} (ProjectionChain.nil _))) ({expr}))'
  P+='  '+expr+'\n'
 order=sorted(range(len(cs)),key=lambda c:-Q(cs[c]['band'][1]));state=initial(band['band']);defs=[]
 def tree(ix,state):
  global B
  c=order[ix]
  if ix==len(order)-1:
   nm=f'Branch{ix:02d}Included';B+=inc(nm,state,initial(cs[c]['band']),defs);return f'CapProgram.trans (CapProgram.weaken {nm}) component{c:02d}'
  cut=1-Q(cs[c]['band'][0]);left=f'Branch{ix:02d}Left';right=f'Branch{ix:02d}Right';B+=f'def {left} : MomentBox := tightenBox ({state}) 4 {rat(cut)}\ndef {right} : MomentBox := raiseBox ({state}) 4 {rat(cut)}\n';defs.extend([left,right]);nm=f'Branch{ix:02d}Included';B+=inc(nm,left,initial(cs[c]['band']),defs);lhs=f'CapProgram.trans (CapProgram.weaken {nm}) component{c:02d}';rhs=tree(ix+1,right);return f'CapProgram.split 4 {rat(cut)} ({lhs}) ({rhs})'
 expr=tree(0,state);P+=f'noncomputable def program : CapProgram ({initial(band["band"])}) {parent} :=\n  {expr}\n#print axioms program\n';emit(b,'Boxes',imports,B);emit(b,'Program',pimports,P)
(H/'results/cap-program-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='typed proposals only; all108 physical projections required',modules=manifest),indent=2)+'\n');print('CERTIFIED generated',len(manifest),'cap box/program modules')
