from generate import *
import time
def emit(id):
    d,P,k,l,h=inputs(id)
    datafile(id,P,k,l,h)
    n=len(P)
    st=time.monotonic()
    stats=Counter()
    typ=f'{k} {l} {h}'
    ns=f'namespace W{id}\n'
    end=f'end W{id}\nend Kuramoto.Near\n'
    s='import Kuramoto.Near.Table\n'+f'import Kuramoto.Near.Data{id}\n'+head+ns
    s+=f'def xs{n} : List Patch := []\n'
    for i in reversed(range(n)):s+=f'def xs{i} : List Patch := p{i} :: xs{i+1}\n'
    (out/f'List{id}.lean').write_text(s+end)
    parts=[]
    for start in range(0,n,5):
        pn=f'Chunk{id}_{start}'
        parts.append(pn)
        s=f'import Kuramoto.Near.List{id}\n'+head+ns
        for i in range(start,min(start+5,n)):
            p=P[i]
            a=tree([univ(p.row[0])])
            stats['b']+=1;stats['b_leaves']+=a.count('tip')
            ts=[]
            for q in P[i:]:
                t=pairtree(p,q)
                stats['pairs']+=1;stats['leaves']+=t.count('tip')
                lo=hi='tip'
                if p.lo==q.lo and p.hi==q.hi:
                    lo=scalar(p,q,k,l*l)
                    hi=scalar(p,q,k,h*h)
                    stats['polar']+=2;stats['polar_leaves']+=(lo+hi).count('tip')
                ts.append('⟨'+','.join([t,lo,hi])+'⟩')
            s+=f'def ts{i} : List Tests := [\n'+',\n'.join(ts)+']\n'
            s+=f'theorem row{i} : rowOK {typ} p{i} xs{i+1} := by\n'
            s+=f'  refine ⟨{a},ts{i},?_,?_⟩ <;> decide +kernel\n'
        (out/f'{pn}.lean').write_text(s+end)
    s=''.join(f'import Kuramoto.Near.{pn}\n' for pn in parts)+head+ns
    s+=f'theorem verified : Verified {typ} xs0 :=\n  '+''.join(f'⟨row{i},' for i in range(n))+'True.intro'+'⟩'*n+'\n'
    (out/f'Root{id}.lean').write_text(s+end)
    print(id,stats,time.monotonic()-st,flush=True)
    Path(f'stats{id}.json').write_text(json.dumps(stats,indent=1)+'\n')
if __name__=='__main__':
    for arg in sys.argv[1:]:emit(int(arg))
