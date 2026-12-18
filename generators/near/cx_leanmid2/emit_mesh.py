import sys
sys.dont_write_bytecode=True
from scalar_inventory import *

def qstr(q):
 q=rat(q);s=str(q)
 return '('+s+')' if q<0 or '/' in s else s

def vector(xs):return '!['+','.join(xs)+']'

def emit():
 d=data('W11','k6.tree');counter=0
 def rec(t):
  nonlocal counter
  if isinstance(t,dict):
   i,j=t['edge'];l,r=t['children']
   return f'(Mesh.node {i} {j} (by decide) '+rec(l)+' '+rec(r)+')'
  n=counter;counter+=1;return f'(Mesh.leaf {n})'
 s='import Kuramoto.Middle.PrismGeometry\nnamespace Kuramoto.Middle.W11Mesh\nopen PrismGeometry\nset_option maxRecDepth 100000\n'
 roots=[]
 for i in range(3):
  roots.append(rec(d['roots'][str(i)]));s+=f'def mesh{i} : Mesh := {roots[-1]}\n'
 targets=[]
 for idx,(name,o,path,V,L,H,W) in enumerate(target_prisms('W11',['k6'])):
  mass=rat(d['mass'][0]);C=[[(q-FOURTH)/mass for q in v[0][:4]] for v in V]
  tri=vector([vector([qstr(q) for q in row]) for row in C]);targets.append((idx,o))
  s+=f'def triangle{idx} : Triangle := {tri}\n'
 for o in range(3):
  leaves=[f'({idx},triangle{idx})' for idx,oo in targets if oo==o]
  s+=f'theorem leaves{o} : mesh{o}.leaves (root {o}) = ['+','.join(leaves)+'] := by decide +kernel\n'
 s+='def mesh : Fin 3 → Mesh := ![mesh0,mesh1,mesh2]\n'
 s+='theorem cover (o : Fin 3) {x : Fin 4 → ℝ} (h : Mem (root o) x) :\n'
 s+='    ∃ n T, (n,T) ∈ (mesh o).leaves (root o) ∧ Mem T x := (mesh o).cover (root o) h\n'
 s+='end Kuramoto.Middle.W11Mesh\n'
 Path('lean/Kuramoto/Middle/W11Mesh.lean').write_text(s)
 print('CERTIFIED proposed mesh',counter,'leaves',flush=True)
if __name__=='__main__':emit()
