"""CERTIFIED untrusted generator: baseline interface of cx_leanbench, namespaced per leaf."""
from pathlib import Path
import farpaths
import pickle,collections,json,hashlib,sys
ID=sys.argv[1];R=Path('results')/ID;D=pickle.loads((R/'prepared.pkl').read_bytes());OUT=Path('lean/HighFar')/ID;OUT.mkdir(parents=True,exist_ok=True)
NS='HighFar.'+ID;manifest=[];atoms=[]
header='set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
def emit(name,imports,body,kind,**extra):
 imports=list(dict.fromkeys(imports));s=''.join('import '+m+'\n' for m in imports)+'\n'+header+'\nnamespace '+NS+'\nopen LeanBench LeanBench.Trie\n'+body.replace('def ','noncomputable def ')+'\nend '+NS+'\n'
 p=OUT/(name+'.lean');p.write_text(s);manifest.append(dict(module=NS+'.'+name,kind=kind,bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest(),imports=imports,**extra))
 for line in body.splitlines():
  if line.startswith('theorem '):
   head=line.split(' := ',1)[0];th,prop=head[8:].split(' : ',1);atoms.append((prop,th,NS+'.'+name))
def integer(x):return ('Int.negSucc '+str(-x-1)) if x<0 else ('Int.ofNat '+str(x))
def il(v):return '['+','.join(integer(x) for x in v)+']'
def lin(L):return '['+','.join(f'({integer(c)},{k})' for c,k in L)+']'
def agg(rows):
 d=collections.defaultdict(int)
 for w,L in rows:
  for c,k in L:d[k]+=w*c
 return [(c,k) for k,c in sorted(d.items()) if c]
Umods={};ubody='';unames=[];ui=0;Ucount=0
for g,z in enumerate(D['groups']):
 U=list(map(list,zip(*z['vs'])))
 for i,u in enumerate(U):
  nm=f'G{g:03d}U{i}';line=f'def {nm} : List Int := {il(u)}\n'
  if ubody and len(ubody)+len(line)>700000:
   name=f'U{ui:03d}';emit(name,['LeanBench.Checker'],ubody,'factor-data',factor_integers=Ucount)
   for x in unames:Umods[x]=NS+'.'+name
   ubody='';unames=[];Ucount=0;ui+=1
  ubody+=line;unames.append(nm);Ucount+=len(u)
if ubody:
 name=f'U{ui:03d}';emit(name,['LeanBench.Checker'],ubody,'factor-data',factor_integers=Ucount)
 for x in unames:Umods[x]=NS+'.'+name
chunks=[];cur=[];products=0;pairs=0
for g,z in enumerate(D['groups']):
 n=len(z['ids']);rank=len(z['vs'])
 for i in range(n):
  work=(n-i)*rank;entries=n-i
  if cur and (products+work>300000 or pairs+entries>5500):chunks.append(cur);cur=[];products=0;pairs=0
  cur.append((g,i));products+=work;pairs+=entries
if cur:chunks.append(cur)
base=[];common=[];targetmap={};targetmod={}
for t,rs in enumerate(chunks):
 nm=f'P{t:03d}';base.append(nm);body='';terms=[];imports=[];rowstrings=[];work=0;entries=0
 for g,i in rs:
  z=D['groups'][g];n=len(z['ids']);rank=len(z['vs']);hn=f'G{g:03d}H{i}';un=f'G{g:03d}U{i}';ws=[z['W'][i][j]*(1 if i==j else 2) for j in range(i,n)]
  vs='['+','.join(f'G{g:03d}U{j}' for j in range(i,n))+']'
  body+=f'def {hn} : List Lin := ['+','.join(lin(h) for h in z['H'][i])+']\n'
  imports.extend(Umods[f'G{g:03d}U{j}'] for j in range(i,n))
  rowstrings.append(f'({un},{vs},{hn})');terms.extend(zip(ws,z['H'][i]));work+=(n-i)*rank;entries+=n-i
 L=agg(terms);targetmap[nm+'L']=L;targetmod[nm+'L']=NS+'.'+nm+'Data'
 body+=f'def {nm}L : Lin := {lin(L)}\ndef {nm}Rows : List Row := ['+','.join(rowstrings)+']\n'
 emit(nm+'Data',imports,body,'part-data',pairs=entries,multiplies=work,rows=rs)
 emit(nm,[NS+'.'+nm+'Data'],f'theorem {nm}ok : checkRows {nm}L {nm}Rows = true := by decide +kernel\n','baseline',pairs=entries,multiplies=work)
for kind,rs in [('Scalar',D['scalars']),('Equation',D['equations'])]:
 for t,start in enumerate(range(0,len(rs),300)):
  rr=rs[start:start+300];nm=kind+f'{t:03d}';L=agg(rr);common.append(nm);targetmap[nm+'L']=L;targetmod[nm+'L']=NS+'.'+nm
  body=f'def {nm}L : Lin := {lin(L)}\ndef {nm}Forms : List (Int × Lin) := ['+','.join(f'({integer(w)},{lin(h)})' for w,h in rr)+']\n'
  body+=f'theorem {nm}ok : checkForms {nm}L {nm}Forms = true := by decide +kernel\n'
  if kind=='Scalar':body+=f'theorem {nm}nonnegative : nonnegative {il([w for w,h in rr])} = true := by decide +kernel\n'
  emit(nm,['LeanBench.Checker'],body,kind.lower(),terms=sum(len(h) for w,h in rr))
def merge_tree(level,prefix):
 height=0
 while len(level)>1:
  nxt=[]
  for t,start in enumerate(range(0,len(level),2)):
   rr=level[start:start+2];nm=f'{prefix}{height}_{t:03d}';L=agg([(w,targetmap[n]) for n,w in rr]);targetmap[nm+'L']=L;targetmod[nm+'L']=NS+'.'+nm;common.append(nm)
   if len(rr)==2:
    (a,p),(b,q)=rr;prop=f'checkAdd ({integer(p)}) ({integer(q)}) {a} {b} {nm}L = true'
   else:
    a,p=rr[0];prop=f'checkAdd ({integer(p)}) 0 {a} [] {nm}L = true'
   body=f'def {nm}L : Lin := {lin(L)}\ntheorem {nm}ok : {prop} := by decide +kernel\n'
   emit(nm,['LeanBench.Sorted',*[targetmod[n] for n,w in rr]],body,'merge');nxt.append((nm+'L',1))
  level=nxt;height+=1
 return level[0][0]
glast=merge_tree([(n+'L',1) for n in base],'GramMerge')
slast=merge_tree([(n+'L',1) for n in common if n.startswith('Scalar') or n.startswith('Equation')],'ScalarMerge')
L=agg([(D['E'],targetmap[glast]),(1,targetmap[slast])]);assert L==[(D['expected'],2)]
emit('Join',['LeanBench.Sorted',targetmod[glast],targetmod[slast]],f'def JoinL : Lin := {lin(L)}\ntheorem Joinok : checkAdd ({integer(D["E"])}) 1 {glast} {slast} JoinL = true := by decide +kernel\n','merge')
emit('FinalSum',[NS+'.Join'],f'theorem exactNegative : JoinL = [({integer(D["expected"])},2)] := by rfl\ntheorem strictNegative : ({D["expected"]} : Int) < 0 := by decide +kernel\n','final-sum')
from fractions import Fraction
Q=Fraction(json.loads((R/'preparation.json').read_text())['exact_upper']);num,den=Q.numerator,Q.denominator
body=f'theorem scalesPositive : (0 : Int) < {D["D"]} ∧ (0 : Int) < {D["E"]} ∧ (0 : Int) < {D["den"]} := by decide +kernel\n'
body+=f'theorem recordedFraction : ({D["expected"]} : Int) * {den} = ({num} : Int) * {D["D"]} * {D["E"]} * {D["den"]}^2 := by decide +kernel\n'
emit('Scales',['LeanBench.Checker'],body,'scales')
a=atoms[:];stage=0
while len(a)>1:
 aa=[]
 for t,start in enumerate(range(0,len(a),30)):
  rr=a[start:start+30];n=f'Accept{stage}_{t:03d}';prop=' ∧\n  '.join('('+x[0]+')' for x in rr)
  b=f'def {n}Prop : Prop :=\n  {prop}\ntheorem {n}ok : {n}Prop := by\n  unfold {n}Prop\n  exact ⟨'+','.join(x[1] for x in rr)+'⟩\n' if len(rr)>1 else f'def {n}Prop : Prop := {rr[0][0]}\ntheorem {n}ok : {n}Prop := {rr[0][1]}\n'
  emit(n,[x[2] for x in rr],b,'accept');aa.append((n+'Prop',n+'ok',NS+'.'+n))
 a=aa;stage+=1
emit('Accepted',[a[0][2]],f'def Accepted : Prop := {a[0][0]}\ntheorem accepted : Accepted := {a[0][1]}\n#print axioms accepted\n','root')
(R/'generation.json').write_text(json.dumps(dict(id=ID,namespace=NS,gram_root=glast,scalar_root=slast,modules=manifest),indent=2)+'\n')
print('CERTIFIED:',ID,len(chunks),'parts',len(manifest),'modules',sum(m['bytes'] for m in manifest),'source bytes',flush=True)
