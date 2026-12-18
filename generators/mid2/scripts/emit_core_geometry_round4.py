"""Exact original M6 geometry, with small independently checkable split modules."""
from pathlib import Path
import sys,json,re
sys.path.insert(0,'../ax_g1b/unified')
from prices import *
from math import lcm
part=sys.argv[1];assert part in ['core1','core2','edge12'];ns='M6'+part.capitalize()+'Geometry';out=Path('lean/Kuramoto/Middle')/ns;out.mkdir(exist_ok=True)
meta=json.load(open(f'm6-{part}-geometry-input-round4.json'));boxes=json.load(open(f'm6-{part}-boxes-round4.json'));j=meta['j'];core=meta['core'];upper=rat('.285') if j==2 else rat('.299');lower=rat('.26189') if core else rat('.265')
U=sector(j,lower,upper)
if core:U=clip(U,lin('.235',B=-1),lin('.235',C=-1))
else:U=clip(U,lin('-.235',B=1))
T=json.load(open(f'm6-{part}-tree-round4.json'))
def point(v):
 dd=lcm(*(int(t.denominator) for t in v));return '⟨'+','.join(map(str,[int(v[1]*dd),int(v[2]*dd),int(v[3]*dd),dd]))+'⟩'
def vsstr(U):return '['+','.join(point(v) for v in vertices(U))+']'
def pstr(p):return '⟨'+','.join(map(str,[p[1]-p[0],p[2]-p[0],p[3]-p[0],p[0]]))+'⟩'
def rootpoints(ps):return '['+','.join('⟨'+','.join(map(str,p))+'⟩' for p in ps)+']'
pls=[lin(lower,**{'WABC'[j]:-1}),lin(-upper,**{'WABC'[j]:1})]
pls+= [lin('.235',B=-1),lin('.235',C=-1)] if core else [lin('-.235',B=1)]
head=f'namespace Kuramoto.Middle.{ns}\nopen Kuramoto.Near Mu0 Poly\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnoncomputable section\n'
end=f'end\nend Kuramoto.Middle.{ns}\n'
s='import Kuramoto.Near.Pieces\nimport Kuramoto.Middle.M6Join\n'+head
s+=f'def planes : List Plane := Exterior.simplex ++ Exterior.sector {j} ++ ['+','.join(pstr(p) for p in pls)+']\n'
s+=f'def vs : List Point := {vsstr(U)}\n'
s+='def boxes : List Box := ['+','.join('⟨'+str(lo)+','+str(hi)+','+rootpoints(vs)+'⟩' for lo,hi,vs in boxes)+']\n'
Path(f'lean/Kuramoto/Middle/{ns}Data.lean').write_text(s+end)
nodes=[]
def rec(t,u,ps):
 if type(t)==list:return None
 idx=len(nodes);nodes.append(None)
 if 'h' in t:
  a=rec(t['kids'][0],u,ps);b=rec(t['kids'][1],u,ps)
  row=dict(idx=idx,kind='height',h=t['h'],a=a,b=b,ps=ps,vs=vsstr(u))
 else:
  pp=plane(t['p']);left,right=split(u,pp);p=pstr(pp)
  a=rec(t['kids'][0],left,[p]+ps);b=rec(t['kids'][1],right,['(rev '+p+')']+ps)
  row=dict(idx=idx,kind='plane',p=p,a=a,b=b,ps=ps,vs=vsstr(u),lv=vsstr(left),rv=vsstr(right))
 nodes[idx]=row;return idx
root=rec(T,U,[])
# Topological traversal, chunked without forcing unrelated subtrees to serialize.
ordered=[]
def topo(i):
 if i is None:return
 topo(nodes[i]['a']);topo(nodes[i]['b']);ordered.append(i)
topo(root);chunks=[ordered[i:i+24] for i in range(0,len(ordered),24)];owner={idx:ch for ch,ids in enumerate(chunks) for idx in ids}
for ch,ids in enumerate(chunks):
 deps={owner[k] for i in ids for k in [nodes[i]['a'],nodes[i]['b']] if k is not None and owner[k]!=ch}
 ss=f'import Kuramoto.Middle.{ns}Data\n'+''.join(f'import Kuramoto.Middle.{ns}.P{k}\n' for k in sorted(deps))+head
 for i in ids:
  r=nodes[i];left='.endp' if r['a'] is None else f't{r["a"]}';right='.endp' if r['b'] is None else f't{r["b"]}'
  ps=''.join(p+'::' for p in r['ps'])+'planes'
  exp=f'.height {r["h"]} {left} {right}' if r['kind']=='height' else f'.plane {r["p"]} {r["lv"]} {r["rv"]} {left} {right}'
  ss+=f'def t{i} : Split := {exp}\ntheorem ok{i} : Split.fast ({ps}) {r["vs"]} t{i}=true := by\n'
  ss+='  apply fastHeight\n' if r['kind']=='height' else '  apply fastPlane\n  · decide +kernel\n  · decide +kernel\n'
  for k in [r['a'],r['b']]:ss+='  · '+('rfl' if k is None else f'exact ok{k}')+'\n'
 (out/f'P{ch}.lean').write_text(ss+end)
s=f'import Kuramoto.Middle.{ns}.P{owner[root]}\n'+head
s+=f'def root : Root := ⟨planes,vs,t{root}⟩\ntheorem verified : root.fast=true := fastRoot (by decide +kernel) ok{root}\n'
s+='def nonemptyBoxes : List Box := (root.leaves 750 1060).filter (fun b => !b.vs.isEmpty)\ntheorem leaves : nonemptyBoxes=boxes := rfl\n'
s+='''lemma bounded : Bounded planes := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ Exterior.simplex,p.dir v ≤ 0 := fun p hp => h p (by simp [planes,hp])
  simp [Exterior.simplex,Plane.dir] at hh
  apply hv; ext <;> simp <;> linarith
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
'''
domain='235/1000 ≤ O.X 2 ∧ 235/1000 ≤ O.X 3' if core else 'O.X 2 ≤ 235/1000'
lowerstr='26189/100000' if core else '265/1000';upperstr='57/200' if j==2 else '299/1000'
s+=f'''lemma feasible (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X {j})
    (hl : {lowerstr} ≤ O.X {j}) (hh : O.X {j} ≤ {upperstr}) (hc : {domain}) :
    Feasible planes (Exterior.abc O) := by
  have h1 : Feasible Exterior.simplex (Exterior.abc O) := by
    have h := O.mass_one
    rw [Fin.sum_univ_four] at h
    simp [Feasible,Exterior.simplex,Exterior.abc,Plane.val,Plane.dir]
    (repeat' apply And.intro) <;> linarith [O.mass_nonneg 0,O.mass_nonneg 1,O.mass_nonneg 2,O.mass_nonneg 3]
  have h2 : Feasible (Exterior.sector {j}) (Exterior.abc O) := by
    norm_num [Feasible,Exterior.sector,Exterior.form_eq]
    (repeat' apply And.intro) <;> linarith [O.C_le_A,O.W_le 2,O.W_le 3,hm 1,hm 2]
  intro p hp
  simp only [planes,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · exact h1 p hp
  · exact h2 p hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with '''+'|'.join(['rfl']*len(pls))+' <;>\n'
if core:s+='      norm_num [Plane.val,Plane.dir,Exterior.abc] <;> linarith [hc.1,hc.2]\n'
else:s+='      norm_num [Plane.val,Plane.dir,Exterior.abc] <;> linarith\n'
s+=f'''theorem cover (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X {j})
    (hl : {lowerstr} ≤ O.X {j}) (hh : O.X {j} ≤ {upperstr}) (hc : {domain})
    (hw0 : 3/40 ≤ O.sheets.width) (hw1 : O.sheets.width ≤ 53/500) :
    ∃ b ∈ boxes,b.Contains (Exterior.abc O) O.sheets.width := by
  obtain ⟨b,hb,hc⟩ := root.quick bounded (feasible O hm hl hh hc)
    (show (750:ℝ) ≤ O.sheets.width*10000 by linarith)
    (show O.sheets.width*10000 ≤ (1060:ℝ) by linarith) verified
  by_cases he : b.vs=[]
  · simpa [he,hull] using hc.2.2
  · have hn : (!b.vs.isEmpty)=true := by
      cases hv : b.vs with
      | nil => exact False.elim (he hv)
      | cons p ps => rfl
    exact ⟨b,leaves ▸ List.mem_filter.mpr ⟨hb,hn⟩,hc⟩
'''
Path(f'lean/Kuramoto/Middle/{ns}.lean').write_text(s+end)
print('CERTIFIED proposed exact original geometry',part,'cells',len(boxes),'split nodes',len(nodes),'chunks',len(chunks))
