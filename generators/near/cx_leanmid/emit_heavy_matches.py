from emit_heavy_controls import *
from emit_grams import qstr
aliases=json.loads(Path('field-aliases.json').read_text())
out=Path('lean/Kuramoto/Middle/HeavyMatches');out.mkdir(exist_ok=True)
def emit(idx):
 from emit_heavy_moments import emit as emit_moments
 emit_moments(idx)
 key='H106';V,j,L,H,tree=list(heavy(key))[idx];theta,W=rat(tree[0]),tree[1]
 TT=[heavyrow(key,j,H,tuple(sorted(w.items()))) for w in W]
 _,D=QM(len(V)*200,7,[x for t in TT for x in t]).numer_denom()
 ts=[];fs=set()
 for row in W:
  terms=[]
  for k,wt in sorted(row.items()):
   f,p,s,t,th=decode(key,k);assert th is None
   fn=aliases[key][f];fs.add(fn)
   terms.append('⟨source Fields.'+fn+'.packet,'+('true' if s<0 else 'false')+','+str(t)+','+('true' if k.startswith('#') else 'false')+','+str(wt)+'⟩')
  ts.append('['+','.join(terms)+']')
 name='H106M'+str(idx);tab='HeavyControls.H106C'+str(idx)+'.table'
 s=f'import Kuramoto.Middle.HeavyMomentData.H106D{idx}\nimport Kuramoto.Middle.HeavyPriceMatch\nimport Kuramoto.Middle.HeavyControls.H106C'+str(idx)+'\n'
 s+=''.join('import Kuramoto.Middle.Fields.'+f+'\n' for f in sorted(fs))
 s+='namespace Kuramoto.Middle.HeavyMatches.'+name+'\nopen HeavyPrice\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 for i,terms in enumerate(ts):
  s+=f'def terms{i} : List Term := {terms}\n'
  s+=f'theorem safe{i} : termsSafe {j} terms{i} = true := by decide +kernel\n'
  s+=f'theorem match{i} : checkMatch {tab} {i} {D} {qstr(H)} terms{i} = true := by decide +kernel\n'
 s+='end Kuramoto.Middle.HeavyMatches.'+name+'\n'
 (out/(name+'.lean')).write_text(s)
 print('CERTIFIED emitted exact source coefficient matches',idx,len(ts),'rows',flush=True)
if __name__=='__main__':
 for arg in sys.argv[1:]:emit(int(arg))
