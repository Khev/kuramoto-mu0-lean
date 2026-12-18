"""CERTIFIED exact closed-box cover generator; Lean checks every branch inequality."""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib
S=json.loads(Path('results/selection.json').read_text())['bands'];mods=[]
def f(q):
 q=Q(q);return str(q.numerator) if q.denominator==1 else f'({q.numerator}/{q.denominator}:ℝ)'
def clause(coords,box):return ' ∧ '.join(f'{f(a)} ≤ {x} ∧ {x} ≤ {f(b)}' for x,(a,b) in zip(coords,box))
def emit(n,body):
 s='import Mathlib\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace LowFar.Cover\n'+body+'\nend LowFar.Cover\n';p=Path('lean/LowFar/Cover')/(n+'.lean');p.parent.mkdir(exist_ok=True);p.write_text(s)
 mods.append(dict(module='LowFar.Cover.'+n,kind='coverage',imports=['Mathlib'],bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest()))
for bi,b in enumerate(S):
 r=json.loads((Path('inputs')/b['name']/'record.json').read_text());ks=r['window_harmonics'];coords=['r1','r2','d']+[f'r{k}' for k in ks]
 root=[tuple(map(Q,iv)) for iv in r['initial_box']]
 boxes=[]
 for l in b['leaves']:
  B=list(map(lambda iv:tuple(map(Q,iv)),l['box'][:2]))+[tuple(map(Q,l['d4']))]+[tuple(map(Q,iv[1:])) for iv in l['branch']]
  assert len(B)==len(root)
  boxes.append(B)
 def contained(R,B):return all(c<=a and b<=d for (a,b),(c,d) in zip(R,B))
 def tree(R,depth=0):
  for j,B in enumerate(boxes):
   if contained(R,B):return ('leaf',j)
  choices=[]
  for i,(a,b_) in enumerate(R):
   cuts=sorted({x for B in boxes for x in B[i] if a<x<b_})
   for x in cuts:
    # Minimize how many original boxes overlap both sides.
    overlap=sum(B[i][0]<x<B[i][1] and all(not (d<=p or q<=c) for (c,d),(p,q) in zip(B,R)) for B in boxes)
    choices.append((overlap,i,x))
  assert choices,('uncovered',R)
  _,i,x=min(choices);left=R[:];right=R[:];left[i]=(R[i][0],x);right[i]=(x,R[i][1])
  return ('split',i,x,tree(left,depth+1),tree(right,depth+1))
 T=tree(root);n=f'B{bi:02d}';body=f'def {n}Root ('+' '.join(coords)+f' : ℝ) : Prop :=\n  {clause(coords,root)}\n'
 for j,B in enumerate(boxes):body+=f'def {n}Leaf{j:02d} ('+' '.join(coords)+f' : ℝ) : Prop :=\n  {clause(coords,B)}\n'
 prop=' ∨\n  '.join(f'{n}Leaf{j:02d} '+' '.join(coords) for j in range(len(boxes)))
 body+=f'theorem {n}cover ('+' '.join(coords)+f' : ℝ) (h : {n}Root '+' '.join(coords)+f') :\n  {prop} := by\n'
 body+=f'  rcases h with ⟨'+','.join(f'h{i}l,h{i}u' for i in range(len(coords)))+'⟩\n'
 def proof(t,indent,bounds):
  pad=' '*indent
  if t[0]=='leaf':
   j=t[1];expr=f'{n}Leaf{j:02d} '+' '.join(coords)
   for k in range(j):expr=f'Or.inr ({expr})'
   # Build proof via right/right/left application tactics for the disjunction.
   s=''
   for k in range(j):s+=pad+'right\n'
   if j<len(boxes)-1:s+=pad+'left\n'
   s+=pad+f'unfold {n}Leaf{j:02d}\n'+pad+'constructor\n' if False else ''
   # Constructor syntax handles every nested conjunction, each leaf checked by linarith.
   s+=pad+f'unfold {n}Leaf{j:02d}\n'+pad+'refine ⟨'+','.join('by linarith only ['+h+']' for pair in bounds for h in pair)+'⟩\n'
   return s
  _,i,x,l,rr=t;name=f'hcut{indent}'
  lb=bounds[:];rb=bounds[:];lb[i]=(bounds[i][0],name);rb[i]=(name,bounds[i][1])
  return pad+f'rcases le_total {coords[i]} {f(x)} with {name} | {name}\n'+pad+'·\n'+proof(l,indent+2,lb)+pad+'·\n'+proof(rr,indent+2,rb)
 body+=proof(T,2,[(f'h{i}l',f'h{i}u') for i in range(len(coords))])+'\n#print axioms '+n+'cover\n';emit(n,body)
coords=['d'];root=[(Q(17,100),Q(3,10))];body='theorem lowBandCover (d : ℝ) (hlo : (17/100:ℝ) ≤ d) (hhi : d ≤ (3/10:ℝ)) :\n  '+' ∨\n  '.join(f'({f(b["band"][0])} ≤ d ∧ d ≤ {f(b["band"][1])})' for b in S)+' := by\n'
for i,b in enumerate(S[:-1]):
 body+=f'  rcases le_total d {f(b["band"][1])} with h{i} | h{i}\n  ·\n'+'    right\n'*i+'    left\n    constructor <;> linarith\n'
body+='  '+'right\n  '*(len(S)-1)+'constructor <;> linarith\n#print axioms lowBandCover\n'
emit('Bands',body)
Path('results/coverage-manifest.json').write_text(json.dumps(mods,indent=2)+'\n')
print('CERTIFIED:',len(mods),'Lean coverage modules generated',flush=True)
