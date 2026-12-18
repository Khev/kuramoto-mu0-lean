"""Untrusted layout proposals; every equality and membership is proved in Lean."""
from pathlib import Path
import re,json
root=Path('lean/Kuramoto/Middle')
def vec(xs):return '!['+','.join(map(str,xs))+']'
def parse_terms(s):
 return re.findall(r'⟨W6Bases.B(\d+).p(\d+),(-?\d+),(-?\d+),(-?\d+),!\[([^]]+)\]⟩',s)
# Base membership uses explicit list constructors, never equality of function-valued patches.
s='import Kuramoto.Middle.SignedW6\nnamespace Kuramoto.Middle.W6PatchMembers\n'
for bi in range(len(json.loads(Path('w6-signed-index.json').read_text()))):
 text=(root/f'W6Bases/B{bi}Data.lean').read_text()
 n=len(re.findall(r'^def p\d+ : Patch',text,re.M))
 for pi in range(n):
  proof='List.Mem.head _'
  for _ in range(pi):proof='List.Mem.tail _ ('+proof+')'
  s+=f'theorem b{bi}p{pi} : W6Bases.B{bi}.p{pi} ∈ W6Bases.B{bi}.xs0 := {proof}\n'
s+='end Kuramoto.Middle.W6PatchMembers\n'
(root/'W6PatchMembers.lean').write_text(s)
(root/'W6Layouts').mkdir(parents=True,exist_ok=True)
stats=[]
for c,cell in enumerate(json.loads(Path('signed-scalar-W6.json').read_text())):
 mesh=rect=cell['family'][1:]
 rlo,rhi,hlo,hhi=('59/5000','3/250','73/1000','89/1000') if rect=='5' else ('233/20000','237/20000','7/125','73/1000')
 txt=(root/f'PrismSigned/W6C{c}.lean').read_text()
 rows={m[0]:(m[1],parse_terms(m[1]),m[2]) for m in re.findall(r'^def (row\w+_\d) : Row := ⟨(\[.*\]),(!\[.*\])⟩$',txt,re.M)}
 srcs=re.findall(r'^def source(\w+) : Source := ⟨(.*?)⟩$',txt,re.M)
 refs={}
 s=f'import Kuramoto.Middle.PrismPacket\nimport Kuramoto.Middle.W6PatchMembers\nimport Kuramoto.Middle.PrismSigned.W6C{c}\nnamespace Kuramoto.Middle.W6Layouts.C{c}\nopen Kuramoto.Near Mu0 SignedScalar PrismAssembly\nopen PrismSigned.W6C{c}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option maxSynthPendingDepth 16\n'
 for j in range(3):
  _,terms,ids=rows[f'rowK0S0A0_{j}'];n=len(terms);ref=[]
  for bi,pi,wt,l,r,pp in terms:
   perm=list(map(int,pp.split(',')));t=perm[0];sg=1 if perm[1]==(t+1)%4 else -1
   assert perm==[(t+sg*k)%4 for k in range(4)]
   ref.append((bi,wt,t,sg))
  refs[j]=(ref,ids)
  s+=f'def recipe{j} : Recipe where\n  n := {n}\n  patches := '+vec([f'W6Bases.B{bi}.xs0' for bi,wt,t,sg in ref])+'\n  checked := by\n    intro i; fin_cases i\n'+''.join(f'    · exact W6Bases.B{bi}.verified\n' for bi,wt,t,sg in ref)
  s+='  weight := '+vec([wt for bi,wt,t,sg in ref])+'\n  nonneg := by intro i; fin_cases i <;> decide +kernel\n  turn := '+vec([t for bi,wt,t,sg in ref])+'\n  reflect := '+vec(['true' if sg<0 else 'false' for bi,wt,t,sg in ref])+'\n  ids := '+ids+'\n'
 s+='def recipes : Fin 3 → Recipe := ![recipe0,recipe1,recipe2]\n'
 for tag,source in srcs:
  for j in range(3):
   lits,terms,ids=rows[f'row{tag}_{j}'];ref,expected_ids=refs[j]
   assert len(terms)==len(ref) and ids==expected_ids
   s+=f'def terms{tag}_{j} : Fin {len(terms)} → Term := '+ '!['+lits[1:-1]+']'+'\n'
   s+=f'def layout{tag}_{j} : Layout recipe{j} source{tag} row{tag}_{j} where\n  terms := terms{tag}_{j}\n  eq := rfl\n  ids := rfl\n  fits := by\n    have h : ∀ i, NumericFits recipe{j} i source{tag} (terms{tag}_{j} i) := by unfold recipe{j}; decide +kernel\n    intro i\n    apply TermFits.of_numeric ?_ (h i)\n    fin_cases i\n'
   for (bi,pi,wt,l,r,pp),(bi0,wt0,t,sg) in zip(terms,ref):
    assert bi==bi0 and wt==wt0 and list(map(int,pp.split(',')))==[(t+sg*k)%4 for k in range(4)]
    s+=f'    · exact W6PatchMembers.b{bi}p{pi}\n'
 data=s+f'end Kuramoto.Middle.W6Layouts.C{c}\n'
 (root/f'W6Layouts/C{c}Data.lean').write_text(data)
 s=f'import Kuramoto.Middle.W6Layouts.C{c}Data\nimport Kuramoto.Middle.W6Parameters\nimport Kuramoto.Middle.W6Mesh{mesh}\nnamespace Kuramoto.Middle.W6Layouts.C{c}\nopen Kuramoto.Near Mu0 SignedScalar PrismAssembly\nopen PrismSigned.W6C{c}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option maxSynthPendingDepth 16\n'
 from fractions import Fraction
 def finfn(xs):
  v='(fun i => Fin.elim0 i)'
  for x in reversed(xs):v=f'(Fin.cases {x} {v})'
  return v
 blocks=[]
 for tag,source in srcs[::8]:
  base=tag[:-1];name=base[:-1]
  entries=[(tt,ss) for tt,ss in srcs if tt.startswith(base)]
  assert len(entries)==8
  den,zd,zl,zr,label,sg=map(int,source.split(','))
  lo=Fraction(zl,zd);hi=Fraction(zr,zd)
  def rat(q):return f'({q.numerator}/{q.denominator})'
  blocks.append('block'+name)
  s+=f'def block{name} : Block recipes moments where\n  lo := {rat(lo)}\n  hi := {rat(hi)}\n  lt := by decide +kernel\n'
  s+='  src := '+vec(['source'+tt for tt,ss in entries])+'\n  rows := '+vec(['rows'+tt for tt,ss in entries])+'\n'
  for field in ['den','zden','label','sign','left','right']:
   s+=f'  {field} := by intro c; fin_cases c <;> decide +kernel\n'
  s+='  layout := '+finfn([finfn([f'layout{tt}_{j}' for j in range(3)]) for tt,ss in entries])+'\n'
  s+='  positive := by\n    intro c; fin_cases c\n'
  for tt,ss in entries:s+=f'    · exact positive{tt}\n'
 s+='def blocks : List (Block recipes moments) := ['+','.join(blocks)+']\n'
 proof='(by unfold spansBlocks; decide +kernel)'
 for _ in blocks:proof='⟨(by decide +kernel),'+proof+'⟩'
 s+=f'theorem cover : spansBlocks 0 (83/100) blocks := {proof}\n'
 s+=f'theorem matched : checkMoments W6Parameters.rectangle{rect} moments W6Mesh{mesh}.triangle{c}=true := by decide +kernel\n'
 s+='theorem common : ∀ r e i j, (moments r e i).one=(moments r e j).one := by decide +kernel\n'
 s+=f'theorem exclude {{V : Type}} [Fintype V] [Nonempty V] {{s : Far.St V}}\n    (O : OrderedSheets s.θ) (hd : DegreeGE s m) (d : ℝ) (hp : 0<d)\n    (shape : PrismGeometry.Mem W6Mesh{mesh}.triangle{c} (fun j => (O.X j-1/4)/d))\n    (hh : d ∈ Set.Icc ({rlo}:ℝ) ({rhi}))\n    (hz : O.sheets.z ∈ Set.Icc (({hlo}:ℝ)^2) (({hhi}:ℝ)^2)) : False :=\n  packet_exclude_rect W6Parameters.rectangle{rect} recipes moments W6Mesh{mesh}.triangle{c} matched common blocks cover O hd d hp shape (by norm_num [W6Parameters.rectangle{rect}] at hh ⊢ <;> assumption) (by norm_num [W6Parameters.rectangle{rect}] at hz ⊢ <;> assumption)\n' 
 s+=f'end Kuramoto.Middle.W6Layouts.C{c}\n'
 (root/'W6Layouts').mkdir(exist_ok=True)
 (root/f'W6Layouts/C{c}.lean').write_text(s)
 stats.append(dict(cell=c,sources=len(srcs),layouts=3*len(srcs),bytes=len(s)+len(data)))
Path('w6-layout-proposals.json').write_text(json.dumps(stats,indent=2)+'\n')
print('CERTIFIED generated layout proposals',sum(x['layouts'] for x in stats),sum(x['bytes'] for x in stats))
