"""Independent exact dual verifier. No project module is imported.
The archive certificate is only a proposed nonnegative scalar sum plus PSD
outer products; equations and residual interval bounds are rebuilt here.
"""
import gzip, hashlib, itertools, json, math, sys, time
from collections import defaultdict
from pathlib import Path
from gmpy2 import mpq as Q

def add(a,b,s=1):
    if not s:return
    for k,v in b.items():
        w=a.get(k,0)+s*v
        if w:a[k]=w
        elif k in a:del a[k]
def canon(kind,marks):
    a=marks[:2] if kind=='n' else []
    b=marks[2:] if kind=='n' else marks
    return kind,min(tuple(sorted(s*x for x in a))+tuple(sorted(s*x for x in b)) for s in [-1,1])
def sqrt_up(q):
    q=Q(q); d=10**10
    a=math.isqrt(int(q.numerator)*d*d//int(q.denominator))
    if Q(a*a,d*d)<q:a+=1
    assert Q(a*a,d*d)>=q and (a==0 or Q((a-1)**2,d*d)<q)
    return Q(a,d)
def compile_model(raw,box):
    names=raw['names']; lookup={canon(k,m):i for i,(k,m) in enumerate(names)}
    assert len(lookup)==len(names);lookup['x',()]=-1
    amps=[Q(1),sqrt_up(box[0][1]),sqrt_up(box[1][1])]
    err=sqrt_up(1-box[2][0]);trans={-1:{-1:Q(1)}}
    for i,(kind,marks) in enumerate(names):
        lead=marks[:2] if kind=='n' else []; free=list(marks[2:] if kind=='n' else marks)
        multiplicities=[]
        for h in [1,2,4]:
            count=min(free.count(h),free.count(-h));multiplicities.append(count)
            for _ in range(count):free.remove(h);free.remove(-h)
        scale=Q(1)
        for m in free:
            scale*=min([Q(1)]+[amps[abs(a)]+abs((m-a)//4)*err for a in range(-2,3) if (m-a)%4==0])
        terms={}
        for powers in itertools.product(*[range(c+1) for c in multiplicities]):
            c=scale;mm=free.copy()
            for h,n,p,(l,u) in zip([1,2,4],multiplicities,powers,box):
                c*=math.comb(n,p)*((l+u)/2)**(n-p)*((u-l)/2)**p
                mm.extend([h,-h]*p)
            if c:
                j=lookup[canon(kind,lead+mm)];terms[j]=terms.get(j,0)+c
        trans[i]=terms
    def convert(e):
        d={}
        for i,c in e:add(d,trans[i],Q(c))
        return d
    eq=[];ineq=[];grams=[];seen=set()
    def register(d,is_eq=False):
        key=is_eq,tuple(sorted(d.items()))
        if d and key not in seen:
            seen.add(key);(eq if is_eq else ineq).append(d)
    for _,e in raw['eq']:register(convert(e),True)
    for _,e in raw['ineq']:register(convert(e))
    for label,H in raw['psd']:
        mat=[[convert(e) for e in line] for line in H]
        assert all(mat[i][j]==mat[j][i] for i in range(len(mat)) for j in range(i))
        active=[i for i,line in enumerate(mat) if any(line)]
        if len(active)==1:register(mat[active[0]][active[0]])
        elif active:grams.append([[mat[i][j] for j in active] for i in active])
    for i in range(len(names)):
        register({-1:Q(1),i:Q(-1)});register({-1:Q(1),i:Q(1)})
    return eq,ineq,grams,trans

def verify(raw,box,cert,harmonic=None):
    eq,ineq,grams,trans=compile_model(raw,box)
    den=cert['den'];assert type(den)==int and den>0
    total={}
    for i,w in cert['scalars']:
        assert type(i)==type(w)==int and 0<=i<len(ineq) and w>=0
        add(total,ineq[i],w*den)
    # Build each integer PSD witness as a sum of embedded v v^T. Its
    # exact factorization proves PSD without numerical eigenvalues.
    import numpy as np
    groups=defaultdict(list)
    for g,indices,v in cert['factors']:
        assert type(g)==int and 0<=g<len(grams)
        assert len(indices)==len(v)==len(set(indices)) and len(v)>0
        assert all(type(i)==int and 0<=i<len(grams[g]) for i in indices)
        assert all(type(x)==int for x in v)
        groups[g,tuple(indices)].append(v)
    witness_ids=set()
    for (g,indices),vectors in groups.items():
        # dtype=object keeps Python arbitrary-size integers: no machine
        # integer overflow and no floating point arithmetic is involved.
        V=np.array(vectors,dtype=object)
        W=V.T @ V
        witness_ids.add(g)
        for a,i in enumerate(indices):
            for b in range(a+1):
                j=indices[b];c=W[a,b]
                assert type(c)==int
                add(total,grams[g][i][j],c*(1 if a==b else 2))
    if harmonic is not None:
        ids=[i for i,(kind,m) in enumerate(raw['names']) if kind=='x' and sorted(m)==[-harmonic,harmonic]]
        assert len(ids)==1;add(total,trans[ids[0]],den*den)
    pivots=[]
    def eliminate(e):
        d=e.copy()
        for p,row in pivots:
            if p in d:add(d,row,-d[p])
        return d
    for e in eq:
        d=eliminate(e)
        if d:
            p=max(d);assert p>=0
            pivots.append((p,{i:c/d[p] for i,c in d.items()}))
    bounds={}
    for e in ineq:
        d=eliminate(e);ids=[i for i in d if i>=0]
        if len(ids)!=1:continue
        i=ids[0];side=d[i]<0;bound=-d.get(-1,0)/d[i]
        key=i,side
        if key not in bounds or (bound<bounds[key] if side else bound>bounds[key]):bounds[key]=bound
    residual=eliminate(total);upper=residual.get(-1,Q(0))
    for i,c in residual.items():
        if i>=0:upper+=c*bounds[i,c>0]
    return upper/(den*den),{'equations':len(eq),'scalars':len(ineq),'grams':len(grams),'psd_factors':len(cert['factors']),'psd_witnesses':len(witness_ids),'residual_variables':sum(i>=0 for i in residual)}

def read_bound(d,item):
    blob=gzip.decompress((d/item['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==item['raw_sha256']
    cb=(d/item['certificate']).read_bytes();assert hashlib.sha256(cb).hexdigest()==item['cert_sha256']
    return json.loads(blob),json.loads(cb)
def run(runpath,cappath,out,selected=None):
    d=Path(runpath);capdir=Path(cappath);r=json.loads((d/'record.json').read_text());cr=json.loads((capdir/'record.json').read_text())
    assert r['state']=='EXCLUDED' and not r['partial'] and not r['open_boxes']
    assert selected is None or any(l['state']=='EXCLUDED' and l['certificate']==selected for l in r['leaves']), 'selected leaf absent'
    mu=Q(r['mu']);assert mu==Q(cr['mu'])==Q(6929,10000)
    blo,bhi=map(Q,r['band']);clo,chi=map(Q,cr['band']);assert clo<=blo<bhi<=chi
    caps=[(Q(0),(1-mu)**2),(Q(0),min(Q(1),(8*(Q(3,4)-mu)+16*(Q(3,4)-mu)**2)/(2-12*(1-mu)**2)))]
    assert caps==[tuple(map(Q,b)) for b in cr['caps0']]
    receipts=[]
    for step in cr['projections']:
        assert caps==[tuple(map(Q,b)) for b in step['caps_in']]
        box=tuple(tuple(map(Q,b)) for b in step['box']);assert box==tuple(caps)+((1-chi,1-clo),)
        raw,cert=read_bound(capdir,step)
        assert [Q(raw['spec'][x]) for x in ['mu','delta','dhi']]==[mu,clo,chi]
        assert [tuple(map(Q,b)) for b in raw['settings']['bounds']]==caps
        u,counts=verify(raw,box,cert,step['k'])
        assert u==Q(step['exact_upper']) and 0<=u<=Q(step['cap_out'])<=caps[step['k']-1][1]
        caps[step['k']-1]=(Q(0),Q(step['cap_out']))
        receipts.append({'type':'projection','file':step['certificate'],'upper':str(u),**counts});print(step['certificate'],float(u),flush=True)
    assert caps==[tuple(map(Q,b)) for b in cr['caps1']]
    assert [tuple(map(Q,b)) for b in r['initial_box'][:2]]==caps
    for leaf in r['leaves']:
        if leaf['state']!='EXCLUDED' or (selected and leaf['certificate']!=selected):continue
        box=tuple(tuple(map(Q,b)) for b in leaf['box']);raw,cert=read_bound(d,leaf)
        assert Q(raw['spec']['mu'])==mu and list(map(Q,leaf['d4']))==[Q(raw['spec'][x]) for x in ['delta','dhi']]
        assert box[2]==(1-Q(leaf['d4'][1]),1-Q(leaf['d4'][0]))
        assert [tuple(map(Q,b)) for b in raw['settings']['bounds']]==[(Q(0),box[i][1]) for i in [0,1]]
        u,counts=verify(raw,box,cert);assert u==Q(leaf['exact_upper']) and u<0
        from row_audit import check as check_rows
        row_counts=check_rows(raw,{int(b[0]):b[1:] for b in leaf['branch']})
        receipts.append({'type':'leaf','file':leaf['certificate'],'upper':str(u),'row_counts':row_counts,**counts});print(leaf['certificate'],float(u),'rows',sum(row_counts.values()),flush=True)
    result={'label':'CERTIFIED','run':str(d.resolve()),'record_sha256':hashlib.sha256((d/'record.json').read_bytes()).hexdigest(),'band':r['band'],'mu':r['mu'],'scope':'full band' if selected is None else 'one selected leaf plus cap chain: '+selected,'receipts':receipts}
    Path(out).write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':run(*sys.argv[1:])
