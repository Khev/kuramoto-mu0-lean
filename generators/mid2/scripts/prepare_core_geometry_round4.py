from pathlib import Path
import sys,json
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
part=sys.argv[1];assert part in ['core1','core2','edge12'];j=2 if part=='core2' else 1
if part.startswith('core'):
 D=data('M6','region.json');l,h,a,b,s=D['bands'][j-1];lines=D['lines'][j-1]
 U=clip(sector(j,rat(a),rat(b)),lin(s,B=-1),lin(s,C=-1))
 def inner(U,i,k=0):
  if k==len(lines[1+i]):return data('M6',f'trees/{j}{i}{k}.json')
  p=plane(lines[1+i][k]);A,B=split(U,p)
  return dict(p=list(p),kids=[data('M6',f'trees/{j}{i}{k}.json'),inner(B,i,k+1)])
 def outer(U,i=0):
  if i==len(lines[0]):return inner(U,i)
  p=plane(lines[0][i]);A,B=split(U,p)
  return dict(p=list(p),kids=[inner(A,i),outer(B,i+1)])
 T=outer(U);CC=list(leaves(T,U,j,l,h));expected=1916 if j==1 else 745
else:
 U=clip(sector(1,rat('.265'),rat('.299')),lin('-.235',B=1));T=data('M6','trees/edge12.json');l,h=750,1060
 CC=list(leaves(T,U,1,l,h));expected=166
assert len(CC)==expected
from math import lcm
points=lambda V:[[int(v[1]*dd),int(v[2]*dd),int(v[3]*dd),dd] for v in V for dd in [lcm(*(int(x.denominator) for x in v))]]
boxes=[[int(L*10000),int(H*10000),points(V)] for V,j,L,H,W in CC]
Path(f'm6-{part}-boxes-round4.json').write_text(json.dumps(boxes)+'\n')
# Keep exact input tree locally to make subsequent geometry emission reproducible.
Path(f'm6-{part}-tree-round4.json').write_text(json.dumps(T)+'\n')
Path(f'm6-{part}-geometry-input-round4.json').write_text(json.dumps(dict(j=j,core=part.startswith('core'),root_points=points(vertices(U)),cells=expected,lo=l,hi=h))+'\n')
print('CERTIFIED exact original geometry preparation',part,expected)
