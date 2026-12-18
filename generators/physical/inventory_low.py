"""CERTIFIED exact compiler-origin inventory for one affine projection."""
from pathlib import Path
import json,sys,collections
from low_inputs import load,H
sys.path.insert(0,str(H/'inputs'))
from exact_audit import compile_model,add
from gmpy2 import mpq as Q
ID=sys.argv[1]
from raw_prefetch_gate import wait_for_raw_prefetch
wait_for_raw_prefetch(H,ID)
z,leaf,raw,d=load(ID);eq,ineq,grams,trans=compile_model(raw,tuple(tuple(map(Q,x)) for x in leaf['box']))
origins={};seen=set();eqor=[];gramor=[]
def convert(e):
 o={}
 for i,c in e:add(o,trans[i],Q(c))
 return o
def register(e,o,iseq=False):
 sig=(iseq,tuple(sorted(e.items())))
 if e and sig not in seen:
  seen.add(sig)
  if iseq:eqor.append(o)
  else:origins[len(origins)]=o
for i,(lab,e) in enumerate(raw['eq']):register(convert(e),('eq',i,lab),True)
for i,(lab,e) in enumerate(raw['ineq']):register(convert(e),('raw',i,lab))
for g,(lab,M) in enumerate(raw['psd']):
 mat=[[convert(e) for e in line] for line in M];active=[i for i,line in enumerate(mat) if any(line)]
 if len(active)==1:register(mat[active[0]][active[0]],('diag',g,lab,active[0]))
 elif active:gramor.append((g,lab,active))
for i in range(len(raw['names'])):
 for sg in [-1,1]:register({-1:Q(1),i:Q(sg)},('bound',i,'normalized '+str(sg)))
assert len(origins)==len(ineq) and len(eqor)==len(eq) and len(gramor)==len(grams)
sl=[origins[i] for i in d['scalar_indices']];gs=[gramor[g['g']] for g in d['groups']]
row=dict(id=ID,names=len(raw['names']),selected_scalars=len(sl),selected_equations=len(d['equation_indices']),selected_grams=len(gs),scalar_origins=sl,equation_origins=[eqor[i] for i in d['equation_indices']],gram_origins=gs)
(H/'results'/ID/'inventory.json').write_text(json.dumps(dict(label='CERTIFIED',leaves=[row]),indent=2)+'\n');print(ID,collections.Counter(x[0] for x in sl),flush=True)
