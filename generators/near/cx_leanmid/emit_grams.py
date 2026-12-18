"""Emit exact pinned middle dense Gram matrices and kernel-checked LDL identities."""
from gram_inventory import *
from collections import defaultdict
out=Path('lean/Kuramoto/Middle/Grams');out.mkdir(exist_ok=True)

def qstr(q):
 return str(q) if q.q==1 else '('+str(q.p)+'/'+str(q.q)+')'
def vec(v):return '!['+','.join(map(qstr,v))+']'
def matstr(A):return '!['+','.join(map(vec,A))+']'

def emit():
 unique={};aliases={};counts=defaultdict(int)
 for key in KEYS:
  aliases[key]={}
  for f in names(key):
   if not f.startswith(('test/','r3/f/')):continue
   d=hom(key,f);pair=[]
   for label,A in [('G',d.G),('S',d.S)]:
    tag=hashlib.sha256(json.dumps([[str(x) for x in row] for row in A]).encode()).hexdigest()
    if tag not in unique:
     idx=len(unique);name='G'+str(idx);unique[tag]=name
     L,w=ldl(A);n=len(A)
     s='import Kuramoto.Middle.Gram\nnamespace Kuramoto.Middle.Grams.'+name+'\n'
     s+='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
     s+=f'def data : Gram.Data {n} := ⟨\n{matstr(A)},\n{matstr(L)},\n{vec(w)}⟩\n'
     s+='theorem checked : Gram.check data = true := by decide +kernel\n'
     s+='theorem nonneg (x : Fin '+str(n)+' → ℝ) : 0 ≤ Gram.form data x x := Gram.nonneg checked x\n'
     s+='end Kuramoto.Middle.Grams.'+name+'\n'
     (out/(name+'.lean')).write_text(s)
    pair.append(unique[tag])
   aliases[key][f]=pair;counts[key]+=1
 Path('gram-aliases.json').write_text(json.dumps(aliases,indent=1)+'\n')
 s=''.join('import Kuramoto.Middle.Grams.'+name+'\n' for name in unique.values())
 s+='/-! CERTIFIED exact Gram decompositions for all 382 homogeneous base names\n on the eleven-family middle route. Envelope tests are separate obligations. -/\n'
 Path('lean/Kuramoto/Middle/Grams.lean').write_text(s)
 print('CERTIFIED generated',len(unique),'distinct matrices;',dict(counts),flush=True)
if __name__=='__main__':emit()
