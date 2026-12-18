from pathlib import Path
import json,gzip,pickle,sys,collections,re
sys.path.insert(0,str(Path(__file__).resolve().parent/'inputs'));from exact_audit import compile_model,add
from gmpy2 import mpq as Q
import farpaths;H=farpaths.WORK;P=farpaths.WORK;rs=[]
for b in json.loads((P/'results/selection.json').read_text())['bands']:
 r=json.loads((farpaths.archive(b['source'])/'record.json').read_text())
 for l in b['leaves']:
  ID=l['id'];leaf=r['leaves'][l['record_index']];raw=json.loads(gzip.decompress((farpaths.archive(b['source'])/leaf['raw']).read_bytes()));d=pickle.loads((P/'results'/ID/'prepared.pkl').read_bytes());eq,ineq,grams,trans=compile_model(raw,tuple(tuple(map(Q,x)) for x in leaf['box']))
  origins={};seen=set();eqor=[];gramor=[]
  def convert(e):
   o={}
   for i,c in e:add(o,trans[i],Q(c))
   return o
  def register(e,o,iseq=False):
   sig=(iseq,tuple(sorted(e.items())))
   if e and sig not in seen:seen.add(sig);(eqor if iseq else origins).append(o) if iseq else origins.__setitem__(len(origins),o)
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
  row=dict(id=ID,names=len(raw['names']),selected_scalars=len(sl),selected_equations=len(d['equation_indices']),selected_grams=len(gs),entries=sum(len(g['ids'])**2 for g in d['groups']),scalar_origins=sl,equation_origins=[eqor[i] for i in d['equation_indices']],gram_origins=gs)
  rs.append(row)
  print(ID,row['names'],len(sl),len(gs),row['entries'],collections.Counter(o[0] for o in sl),flush=True)
(H/'results/round4-inventory.json').write_text(json.dumps(dict(label='CERTIFIED',scope='exact selected compiler origins; not Lean physical acceptance',leaves=rs),indent=2)+'\n')
