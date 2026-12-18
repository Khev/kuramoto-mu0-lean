"""CERTIFIED untrusted export of a once-scaled forward table, checked in Lean."""
from pathlib import Path
import os, sys, json, hashlib
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
from physical_recipe_export import rat
from gmpy2 import mpq as Q
if sys.argv[1].startswith('PL'):
    from low_projection_inputs import load,H
else:
    from low_inputs import load,H
sys.path.insert(0,str(H/'inputs'))
from exact_audit import compile_model

ID=sys.argv[1]
z,leaf,raw,D=load(ID)
_,_,_,trans=compile_model(raw,tuple(tuple(map(Q,p)) for p in leaf['box']))
scale=Q(D['D']);n=len(raw['names'])
NS='LeanFar.Frozen.'+ID;N='Kuramoto.Mu0.LeanFar.Frozen.'+ID
body=''
for i in range(n):
    entries=[(scale*c,2 if key==-1 else key+3) for key,c in sorted(trans[i].items()) if c]
    body+=f'def scaledRow{i:04d} : _root_.LeanFar.QLin := ['+','.join('('+rat(c)+','+str(k)+')' for c,k in entries)+']\n'
def tree(a,b):
    if b-a==1:return f'scaledRow{a:04d}'
    m=(a+b)//2
    return f'(if key < {m+3} then '+tree(a,m)+' else '+tree(m,b)+')'
body+=f'def scaledCache (key : Nat) : _root_.LeanFar.QLin := if key = 2 then [({rat(scale)},2)] else if 3 ≤ key ∧ key < {n+3} then {tree(0,n)} else []\n'
body+=f'theorem scaled_cache_check : ((List.range {n+3}).all fun key => decide (_root_.LeanFar.qscale {rat(scale)} (cachedTransport key) = scaledCache key)) = true := by decide +kernel\n'
body+=f'theorem scaled_cache_eq (key : Nat) : _root_.LeanFar.qscale {rat(scale)} (cachedTransport key) = scaledCache key := by\n'
body+=f'  by_cases h : key < {n+3}\n  · exact of_decide_eq_true (List.all_eq_true.mp scaled_cache_check key (List.mem_range.mpr h))\n'
body+=f'  · have h2 : key ≠ 2 := by omega\n    have hout : ¬ (3 ≤ key ∧ key < {n+3}) := by omega\n'
body+='    simp only [cachedTransport,scaledCache,if_neg h2,if_neg hout,_root_.LeanFar.qscale,List.map_nil]\n#print axioms scaled_cache_eq\n'
imports=['LeanFar.ScaledTransport',NS+'.TransportCache']
source=''.join('import '+i+'\n' for i in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace '+N+'\n'+body+'\nend '+N+'\n'
p=H/'lean'/(NS.replace('.','/'))/'ScaledTransport.lean';p.write_text(source)
row=dict(module=NS+'.ScaledTransport',imports=imports,sha256=hashlib.sha256(source.encode()).hexdigest(),bytes=len(source.encode()),kind='scaled-transport-cache')
(H/'results'/ID/'scaled-transport-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='generated proposal; no acceptance before kernel compilation/replay',raw_sha256=leaf['raw_sha256'],scale=str(D['D']),coordinates=n,modules=[row]),indent=2)+'\n')
print('CERTIFIED scaled transport proposal',ID,n,flush=True)
