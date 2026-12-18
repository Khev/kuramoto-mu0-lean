"""CERTIFIED untrusted balanced affine-table cache; equality is checked in Lean."""
from pathlib import Path
import json,sys,hashlib,gzip
from physical_recipe_export import rc,coord
ID=sys.argv[1];import farpaths;H=farpaths.WORK;C=json.loads((H/'results'/ID/'physical-coordinate-manifest.json').read_text());n=C['coordinates'];NS='LeanFar.Frozen.'+ID;N='Kuramoto.Mu0.LeanFar.Frozen.'+ID

def tree(a,b):
 if b-a==1:return f'row{a:04d}'
 m=(a+b)//2;return f'(if key < {m+3} then '+tree(a,m)+' else '+tree(m,b)+')'
B=f'def cachedTransport (key : Nat) : QLin := if key = 2 then [(1,2)] else if 3 ≤ key ∧ key < {n+3} then {tree(0,n)} else []\n'
B+=f'theorem cache_check : ((List.range {n+3}).all fun key => decide (forwardTable coordinates.bindings key = cachedTransport key)) = true := by decide +kernel\n'
B+=f'theorem bindings_length : coordinates.bindings.length = {n} := by decide +kernel\n'
B+='theorem transport_eq_cache : forwardTable coordinates.bindings = cachedTransport := by\n  funext key\n'
B+=f'  by_cases h : key < {n+3}\n  · exact of_decide_eq_true (List.all_eq_true.mp cache_check key (List.mem_range.mpr h))\n'
B+='  · have h2 : key ≠ 2 := by omega\n    have h3 : 3 ≤ key := by omega\n'
B+=f'    have hout : ¬ (3 ≤ key ∧ key < {n+3}) := by omega\n'
B+='    simp only [forwardTable,cachedTransport,if_neg h2,if_pos h3,if_neg hout]\n'
B+='    have hi : coordinates.bindings.length ≤ key-3 := by rw [bindings_length]; omega\n'
B+='    rw [List.getElem?_eq_none hi]\n'
P=farpaths.WORK;SP=P/'low' if ID.startswith('Low') else P;SID=ID[3:] if ID.startswith('Low') else ID
bands=json.loads((SP/'results/selection.json').read_text())['bands'];band,leafsel=next((b,l) for b in bands for l in b['leaves'] if l['id']==SID);record=json.loads((farpaths.archive(band['source'])/'record.json').read_text());leaf=record['leaves'][leafsel['record_index']];blob=gzip.decompress((farpaths.archive(band['source'])/leaf['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==C['raw_sha256'];raw=json.loads(blob)
def rawtree(a,b):
 if b-a==1:return 'some ('+rc(coord(*raw['names'][a]))+')'
 m=(a+b)//2;return f'(if idx < {m} then '+rawtree(a,m)+' else '+rawtree(m,b)+')'
B+=f'def cachedRawLookup (idx : Nat) : Option RawCoord := if idx < {n} then {rawtree(0,n)} else none\n'
B+=f'theorem raw_cache_check : ((List.range {n}).all fun idx => decide (rawTable[idx]? = cachedRawLookup idx)) = true := by decide +kernel\n'
B+=f'theorem raw_length : rawTable.length = {n} := by decide +kernel\n'
B+='theorem raw_eq_cache : (fun idx => rawTable[idx]?) = cachedRawLookup := by\n  funext idx\n'
B+=f'  by_cases h : idx < {n}\n  · exact of_decide_eq_true (List.all_eq_true.mp raw_cache_check idx (List.mem_range.mpr h))\n'
B+='  · simp only [cachedRawLookup,if_neg h]\n    exact List.getElem?_eq_none (by rw [raw_length]; omega)\n'
B+='\n#print axioms transport_eq_cache\n#print axioms raw_eq_cache\n'

imports=['LeanFar.PhysicalTriangular',NS+'.Coordinates'];s=''.join('import '+i+'\n' for i in imports)+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace '+N+'\nopen _root_.LeanFar\n'+B+'\nend '+N+'\n';p=H/'lean'/NS.replace('.','/')/'TransportCache.lean';p.write_text(s);(H/'results'/ID/'transport-cache-manifest.json').write_text(json.dumps(dict(label='CERTIFIED',scope='generated cache; pending kernel checking',modules=[dict(module=NS+'.TransportCache',imports=imports,kind='transport-cache',sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()))]),indent=2)+'\n');print('CERTIFIED cache proposal',ID,n)
