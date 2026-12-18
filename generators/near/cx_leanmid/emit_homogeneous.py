"""Exact concrete homogeneous fields, reusing the certified dense Gram forms."""
from emit_grams import *
out=Path('lean/Kuramoto/Middle/Fields');out.mkdir(exist_ok=True)

def quad(p):
 assert p.degree()<=2
 return '⟨'+','.join(qstr(p[i]) for i in range(3))+'⟩'
def piece(D,j,e,k):
 b,t,L,p,q=interp(D,j,e,k)
 assert min(b[0],2*b[0]+b[1],b(1))>=0,(j,e,k,b)
 return '⟨'+','.join([str(j),qstr(e*D.K[k]),qstr(e*D.K[k+1]),quad(b),quad(t),
 '!['+','.join(map(quad,L))+']',quad(p),quad(q)])+'⟩'
def emit():
 aliases=json.loads(Path('gram-aliases.json').read_text());seen={};mapping={};counts={}
 for key in KEYS:
  mapping[key]={}
  for f,gg in aliases[key].items():
   D=hom(key,f)
   ps=[piece(D,j,e,k) for j in range(4) for e in (1,-1) for k in range(len(D.K)-1)]
   body=f'def pieces : List Piece := [\n'+',\n'.join(ps)+']\n'
   body+=f'def packet : Packet {len(D.G)} {len(D.S)} :=\n  ⟨Grams.{gg[0]}.data,Grams.{gg[1]}.data,{qstr(D.H)},{qstr(D.om)},{qstr(D.fee)},{D.inc},pieces⟩\n'
   tag=hashlib.sha256(body.encode()).hexdigest()
   if tag not in seen:
    name='F'+str(len(seen));seen[tag]=name;counts[name]=len(ps)
    s='import Kuramoto.Middle.HomogeneousCover\n'+''.join('import Kuramoto.Middle.Grams.'+g+'\n' for g in gg)
    s+='namespace Kuramoto.Middle.Fields.'+name+'\nopen Homogeneous\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    s+=body
    s+='def knots : List ℚ := ['+','.join(qstr(k) for k in D.K[1:])+']\n'
    s+='theorem cover_pos : spans pieces 1 0 knots = true := by decide +kernel\n'
    s+='theorem cover_neg : spans pieces (-1) 0 knots = true := by decide +kernel\n'
    s+='theorem beta_checked : pieces.all (fun q => betaCheck q.b) = true := by decide +kernel\n'
    s+='theorem checked : Homogeneous.checked packet = true := by\n'
    s+='  change (Gram.check Grams.'+gg[0]+'.data && Gram.check Grams.'+gg[1]+'.data && decide (0 < ('+qstr(D.H)+':ℚ) ∧ 0 ≤ ('+qstr(D.om)+':ℚ) ∧ 0 ≤ ('+qstr(D.fee)+':ℚ) ∧ (('+str(D.inc)+':Fin 5) = 2 ∨ ('+str(D.inc)+':Fin 5) = 4)) && pieces.all (fun q => betaCheck q.b)) = true\n'
    s+='  rw [Grams.'+gg[0]+'.checked,Grams.'+gg[1]+'.checked,beta_checked]\n  decide +kernel\n'
    s+='theorem beta (q : Piece) (hq : q ∈ pieces) (u : ℝ) (hu : u ∈ Kuramoto.Near.UnitI) :\n    0 ≤ (Homogeneous.atom packet q u).r.b := Homogeneous.atom_beta packet checked q hq u hu\n'
    s+='theorem fields {V : Type} [Fintype V] {θ : V → ℝ} (P : Mu0.FullSheets θ) :\n    ∃ F, Homogeneous.Fields P packet F := Homogeneous.fields P checked cover_pos cover_neg\n'
    s+='end Kuramoto.Middle.Fields.'+name+'\n'
    (out/(name+'.lean')).write_text(s)
   mapping[key][f]=seen[tag]
 Path('field-aliases.json').write_text(json.dumps(mapping,indent=1)+'\n')
 Path('field-counts.json').write_text(json.dumps(counts,indent=1)+'\n')
 Path('lean/Kuramoto/Middle/Fields.lean').write_text(''.join('import Kuramoto.Middle.Fields.'+n+'\n' for n in seen.values()))
 print('CERTIFIED generated',len(seen),'packets',sum(counts.values()),'pieces from',sum(map(len,mapping.values())),'base names',flush=True)
if __name__=='__main__':emit()
