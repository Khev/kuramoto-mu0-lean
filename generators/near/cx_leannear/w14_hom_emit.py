"""Propose conservative rational prices; the dense kernel remains exact."""
import sys,json,os
sys.dont_write_bytecode=True
from w14_signed_helpers import *
out=Path(os.environ.get('W14_GENERATED_ROOT','lean/Kuramoto/Middle'))/'W14Dense';out.mkdir(parents=True,exist_ok=True)
aliases=json.load(open('../cx_leanmid/field-aliases.json'))['W14']
def low(p):return P([Q(int((p[i]*D).floor()),D) for i in range(5)])
def high(p):return P([Q(int((p[i]*D).ceil()),D) for i in range(5)])
for name,tag in aliases.items():
 d=hom('W14',name);patches=[];denseids=[]
 s='import Kuramoto.Middle.PriceDense\nimport Kuramoto.Middle.Fields.'+tag+'\n'
 s+='namespace Kuramoto.Middle.W14Dense.'+tag+'\nopen Kuramoto.Near PolygonAssembly\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
 for k in range(len(d.K)-1):
  for e in [1,-1]:
   for j in range(4):
    x=e*P([d.K[k],d.K[k+1]-d.K[k]])
    b,t,A,p,q=interp(d,j,e,k)
    exactA=[x*x*(m*b-y+q*d.H*d.H) for y in A]
    a=[low(y) for y in exactA];dd=high(x*x*q)
    row=(P([]),P([]),a,P([]),dd,[],[])
    pi=len(patches);di=(j*2+int(e<0))*5+k
    s+=f'def p{pi} : Patch := ⟨{j},{int(x[0]*1000)},{int(x(1)*1000)},\n{rowstr(row)}⟩\n'
    s+=f'def q{pi} := Fields.{tag}.packet.pieces.get ⟨{di},by decide⟩\n'
    s+=f'theorem match{pi} : matchCheck Fields.{tag}.packet q{pi} p{pi}=true := by decide +kernel\n'
    patches.append(row);denseids.append(di)
 s+='def xs : List Patch := ['+','.join(f'p{i}' for i in range(len(patches)))+']\n'
 s+=f'theorem dominates : PriceDominates Fields.{tag}.packet xs := by\n  intro a ha\n  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at ha\n  rcases ha with '+' | '.join(['rfl']*len(patches))+'\n'
 for pi,di in enumerate(denseids):
  s+=f'  · exact ⟨q{pi},List.get_mem _ _,match{pi}⟩\n'
 s+=f'end Kuramoto.Middle.W14Dense.{tag}\n'
 (out/f'{tag}Data.lean').write_text(s)
 # Shared F51/F72 proofs will be copied unchanged from H106 owner.
 env=('Kuramoto.Envelope.H106.' if tag in ['F51','F72'] else 'Kuramoto.Envelope.M6.')+tag+'.Complete'
 (out/f'{tag}.lean').write_text('import '+env+'\nimport Kuramoto.Middle.W14Dense.'+tag+'Data\nnamespace Kuramoto.Middle.W14Dense.'+tag+'\nopen PolygonAssembly\ntheorem verified : PriceVerified xs 1000 := priceVerified_of_dense Fields.'+tag+'.packet Fields.'+tag+'.packetSigns dominates\nend Kuramoto.Middle.W14Dense.'+tag+'\n')
 print('CERTIFIED proposed dense conservative prices',name,tag,len(patches),flush=True)
