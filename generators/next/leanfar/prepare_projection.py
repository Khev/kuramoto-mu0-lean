"""CERTIFIED export of the frozen affine-objective projection; untrusted Lean-data generator."""
import os,sys,time,json,gzip,hashlib,pickle,math,collections
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
sys.dont_write_bytecode=True
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent/'inputs'))
from exact_audit import compile_model,add
from gmpy2 import mpq as Q
import numpy as np
from pathlib import Path
start=time.monotonic(); folder=Path(sys.argv[1]); index=int(sys.argv[2]); dest=Path(sys.argv[3]); dest.mkdir(parents=True,exist_ok=True); r=json.loads((folder/'record.json').read_text()); l=r['projections'][index]
blob=gzip.decompress((folder/l['raw']).read_bytes());cb=(folder/l['certificate']).read_bytes()
assert hashlib.sha256(blob).hexdigest()==l['raw_sha256'];assert hashlib.sha256(cb).hexdigest()==l['cert_sha256']
raw=json.loads(blob);cert=json.loads(cb);box=tuple(tuple(map(Q,b)) for b in l['box'])
eq,ineq,grams,trans=compile_model(raw,box)
print('compiled',len(eq),len(ineq),len(grams),time.monotonic()-start,flush=True)
groups=collections.defaultdict(list)
assert type(cert['den'])==int and cert['den']>0
assert len({i for i,w in cert['scalars']})==len(cert['scalars'])
for i,w in cert['scalars']:assert type(i)==type(w)==int and 0<=i<len(ineq) and w>=0
for g,ids,v in cert['factors']:
 assert type(g)==int and 0<=g<len(grams)
 assert len(ids)==len(v)==len(set(ids)) and len(ids)>0
 assert all(type(i)==int and 0<=i<len(grams[g]) for i in ids)
 assert all(type(x)==int for x in v)
 groups[g,tuple(ids)].append(v)
total={};lam=[Q(0)]*len(ineq)
for i,w in cert['scalars']:lam[i]+=w*cert['den'];add(total,ineq[i],w*cert['den'])
Ws=[]
for (g,ids),vs in groups.items():
 W=np.array(vs,dtype=object).T @ np.array(vs,dtype=object);Ws.append(W)
 for a,i in enumerate(ids):
  for b in range(a,len(ids)):
   add(total,grams[g][i][ids[b]],int(W[a,b])*(1 if a==b else 2))
objective_index=next(i for i,(kind,ms) in enumerate(raw['names']) if kind=='x' and sorted(ms)==[-l['k'],l['k']]); objective=trans[objective_index];add(total,objective,cert['den']**2)
print('contracted+objective',time.monotonic()-start,flush=True)
pivots=[]
def reduce(d):
 d=d.copy();co={}
 for p,row,comb in pivots:
  if p in d:
   a=-d[p];add(d,row,a);add(co,comb,a)
 return d,co
for j,e in enumerate(eq):
 d,co=reduce(e)
 if d:
  p=max(d);a=1/d[p];co[j]=co.get(j,Q(0))+1
  pivots.append((p,{i:c*a for i,c in d.items()},{i:c*a for i,c in co.items()}))
bounds={}
for j,e in enumerate(ineq):
 d,co=reduce(e);ids=[i for i in d if i>=0]
 if len(ids)!=1:continue
 i=ids[0];sg=d[i]<0;b=-d.get(-1,0)/d[i];key=(i,sg)
 if key not in bounds or (b<bounds[key][0] if sg else b>bounds[key][0]):bounds[key]=(b,j,d,co)
res,beta=reduce(total);upper=res.get(-1,Q(0))
for i,c in list(res.items()):
 if i<0:continue
 b,j,d,co=bounds[i,c>0];a=-c/d[i];assert a>=0
 lam[j]+=a;add(beta,co,a);upper+=c*b
assert upper/(cert['den']**2)==Q(l['exact_upper']) and upper>=0
# Verify the new Farkas form directly, with no use of the elimination during verification.
test=total.copy()
for i,c in beta.items():add(test,eq[i],c)
for i,c in enumerate(lam):
 old=next((w*cert['den'] for j,w in cert['scalars'] if j==i),0)
 # all scalar indices are unique in this archive
 if c!=old:add(test,ineq[i],c-old)
assert test=={-1:upper},test
E=math.lcm(*(int(x.denominator) for x in list(lam)+list(beta.values())))
D=1
for j,c in enumerate(lam):
 if c:
  for x in ineq[j].values():D=math.lcm(D,int(x.denominator))
for j,c in beta.items():
 if c:
  for x in eq[j].values():D=math.lcm(D,int(x.denominator))
for g,ids in groups:
 for a,i in enumerate(ids):
  for j in ids[a:]:
   for x in grams[g][i][j].values():D=math.lcm(D,int(x.denominator))
for x in objective.values():D=math.lcm(D,int(x.denominator))
def lin(d):return [(int(c*D),2 if i==-1 else i+3) for i,c in sorted(d.items()) if c]
export=[]
for ((g,ids),vs),W in zip(groups.items(),Ws):
 H=[[lin(grams[g][i][j]) for j in ids[a:]] for a,i in enumerate(ids)]
 export.append(dict(g=g,ids=ids,vs=vs,H=H,W=W.tolist()))
scalars=[(int(c*E),lin(ineq[j])) for j,c in enumerate(lam) if c]
equations=[(int(c*E),lin(eq[j])) for j,c in beta.items() if c]
expected=int(upper*D*E)
assert Q(expected,D*E*cert['den']**2)==Q(l['exact_upper'])
expected_form={2:expected}
for i,c in objective.items():
 key=2 if i==-1 else i+3;z=-c*D*E*cert['den']**2;assert z.denominator==1;expected_form[key]=expected_form.get(key,0)+int(z)
expected_form=[(c,k) for k,c in sorted(expected_form.items()) if c]
data=dict(objective_raw=objective_index,objective=[(str(c),2 if i==-1 else i+3) for i,c in sorted(objective.items())],objective_scale=D*E*cert['den']**2,expected_form=expected_form,projection=l,groups=export,scalars=scalars,equations=equations,
 scalar_indices=[j for j,c in enumerate(lam) if c],
 equation_indices=[j for j,c in beta.items() if c],
 model_counts=dict(equations=len(eq),inequalities=len(ineq),grams=len(grams)),
 E=E,D=D,expected=expected,den=cert['den'])
(dest/'prepared.pkl').write_bytes(pickle.dumps(data))
(dest/'row-map.json').write_text(json.dumps(dict(label='CERTIFIED',scalar_indices=data['scalar_indices'],equation_indices=data['equation_indices'],gram_groups=[dict(g=z['g'],indices=z['ids'],factor_count=len(z['vs'])) for z in export]),indent=2)+'\n')
receipt=dict(label='CERTIFIED',leaf=l,record_sha256=hashlib.sha256((folder/'record.json').read_bytes()).hexdigest(),raw_sha256=l['raw_sha256'],certificate_sha256=l['cert_sha256'],equations=len(eq),inequalities=len(ineq),gram_blocks=len(grams),groups=len(groups),rays=len(cert['factors']),pair_products=sum(sum(x!=0 for x in v)*(sum(x!=0 for x in v)+1)//2 for g,ids,v in cert['factors']),grouped_pairs=sum(len(ids)*(len(ids)+1)//2 for g,ids in groups),D=str(D),E=str(E),expected=str(expected),exact_upper=str(Q(l['exact_upper'])),seconds=time.monotonic()-start)
(dest/'preparation.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
