import sys
sys.dont_write_bytecode=True
from scalar_inventory import *

def qstr(q):
 q=rat(q);s=str(q);return '('+s+')' if q<0 or '/' in s else s

def vec(xs):return '!['+','.join(xs)+']'
def emit(name,offset):
 suffix=name[1:];d=data('W6',name+'.tree');counter=offset
 def rec(t):
  nonlocal counter
  if isinstance(t,dict):
   i,j=t['edge'];a,b=t['children']
   return f'(Mesh.node {i} {j} (by decide) '+rec(a)+' '+rec(b)+')'
  n=counter;counter+=1;return f'(Mesh.leaf {n})'
 s=f'import Kuramoto.Middle.PrismGeometry\nnamespace Kuramoto.Middle.W6Mesh{suffix}\nopen PrismGeometry\nset_option maxRecDepth 100000\n'
 for i in range(3):s+=f'def mesh{i} : Mesh := {rec(d["roots"][str(i)])}\n'
 targets=[]
 for idx,(family,o,path,V,L,H,W) in enumerate(target_prisms('W6',[name]),start=offset):
  mass=rat(d['mass'][0]);C=[[(q-FOURTH)/mass for q in v[0][:4]] for v in V]
  s+=f'def triangle{idx} : Triangle := '+vec([vec([qstr(q) for q in row]) for row in C])+'\n';targets.append((idx,o))
 for o in range(3):
  leaves=[f'({i},triangle{i})' for i,oo in targets if oo==o]
  s+=f'theorem leaves{o} : mesh{o}.leaves (root {o}) = ['+','.join(leaves)+'] := by decide +kernel\n'
 s+='def mesh : Fin 3 → Mesh := ![mesh0,mesh1,mesh2]\n'
 s+='theorem cover (o : Fin 3) {x : Fin 4 → ℝ} (h : Mem (root o) x) :\n    ∃ n T, (n,T) ∈ (mesh o).leaves (root o) ∧ Mem T x := (mesh o).cover (root o) h\n'
 s+=f'end Kuramoto.Middle.W6Mesh{suffix}\n';Path(f'lean/Kuramoto/Middle/W6Mesh{suffix}.lean').write_text(s)
 return counter
if __name__=='__main__':
 n=emit('t5',0);n=emit('t4',n);print('CERTIFIED proposed W6 meshes',n,'leaves',flush=True)
