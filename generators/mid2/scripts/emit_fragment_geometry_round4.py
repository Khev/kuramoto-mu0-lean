"""Exact original tree geometry, including every closed split boundary."""
from pathlib import Path
import sys
name=sys.argv[1];assert name in ['edge13','edge12']
# Load only immutable setup and coordinate rendering; no scalar emission.
s=Path(f'round4_templates/{name}_scalar.py').read_text()
exec(s.split('# Proxy price rows')[0])
snippet=s.split('def point(v):')[1].split('# Proxy price rows')[0]
exec('def point(v):'+snippet)
k=int(name[-1]);ns={'edge13':'M6Edge13','edge12':'M6Edge12'}[name]
def pstr(p):
 # Homogeneous W,A,B,C plane to affine A,B,C,k plane.
 return '⟨'+','.join(map(str,[-p[0]+p[1],-p[0]+p[2],-p[0]+p[3],p[0]]))+'⟩'
def vsstr(U):return '['+','.join(point(v) for v in vertices(U))+']'
def tree(T,U):
 if type(T)==list:return '.endp'
 if 'h' in T:return '(.height '+str(T['h'])+' '+tree(T['kids'][0],U)+' '+tree(T['kids'][1],U)+')'
 p=plane(T['p']);a,b=split(U,p)
 return '(.plane '+pstr(p)+' '+vsstr(a)+' '+vsstr(b)+' '+tree(T['kids'][0],a)+' '+tree(T['kids'][1],b)+')'
T=data('M6',f'trees/{name}.json')
lo=lin('.265',A=-1);hi=lin('-.299',A=1);edge=lin('-.235',**{'WABC'[k]:1})
st=f'''import Kuramoto.Middle.{ns}.Moments
import Kuramoto.Middle.M6Join
import Kuramoto.Near.Clip
namespace Kuramoto.Middle.{ns}
open Kuramoto.Near Mu0 Poly
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section

def planes : List Plane := Exterior.simplex ++ Exterior.sector 1 ++
  [{pstr(lo)},{pstr(hi)},{pstr(edge)}]
def root : Root := ⟨planes,{vsstr(U)},\n  {tree(T,U)}⟩
theorem verified : root.verify=true := by decide +kernel
def boxes : List Box := (root.leaves 750 1060).filter (fun b => !b.vs.isEmpty)
theorem leaves : boxes=['''+','.join(f'C{i}.box' for i in range(len(C)))+'''] := rfl
lemma bounded : Bounded planes := by
  intro v hv
  by_contra! h
  have hh : ∀ p ∈ Exterior.simplex,p.dir v ≤ 0 := fun p hp => h p (by simp [planes,hp])
  simp [Exterior.simplex,Plane.dir] at hh
  apply hv; ext <;> simp <;> linarith

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
'''
st+=f'''lemma feasible (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X 1)
    (hl : 265/1000 ≤ O.X 1) (hh : O.X 1 ≤ 299/1000) (hc : O.X {k} ≤ 235/1000) :
    Feasible planes (Exterior.abc O) := by
  have h1 : Feasible Exterior.simplex (Exterior.abc O) := by
    have h := O.mass_one
    rw [Fin.sum_univ_four] at h
    simp [Feasible,Exterior.simplex,Exterior.abc,Plane.val,Plane.dir]
    (repeat' apply And.intro) <;> linarith [O.mass_nonneg 0,O.mass_nonneg 1,O.mass_nonneg 2,O.mass_nonneg 3]
  have h2 : Feasible (Exterior.sector 1) (Exterior.abc O) := by
    norm_num [Feasible,Exterior.sector,Exterior.form_eq]
    (repeat' apply And.intro) <;> linarith [O.C_le_A,O.W_le 2,O.W_le 3,hm 1,hm 2]
  intro p hp
  simp only [planes,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · exact h1 p hp
  · exact h2 p hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;>
      norm_num [Plane.val,Plane.dir,Exterior.abc] <;> linarith

theorem cover (O : OrderedSheets s.θ) (hm : ∀ i,O.X i ≤ O.X 1)
    (hl : 265/1000 ≤ O.X 1) (hh : O.X 1 ≤ 299/1000) (hc : O.X {k} ≤ 235/1000)
    (hw0 : 3/40 ≤ O.sheets.width) (hw1 : O.sheets.width ≤ 53/500) :
    ∃ b ∈ boxes,b.Contains (Exterior.abc O) O.sheets.width := by
  obtain ⟨b,hb,hc⟩ := root.cover bounded (feasible O hm hl hh hc)
    (show (750:ℝ) ≤ O.sheets.width*10000 by linarith)
    (show O.sheets.width*10000 ≤ (1060:ℝ) by linarith) verified
  by_cases he : b.vs=[]
  · simpa [he,hull] using hc.2.2
  · have hn : (!b.vs.isEmpty)=true := by
      cases hv : b.vs with
      | nil => exact False.elim (he hv)
      | cons p ps => rfl
    exact ⟨b,List.mem_filter.mpr ⟨hb,hn⟩,hc⟩
end
end Kuramoto.Middle.{ns}
'''
(out/'Geometry.lean').write_text(st)
st=f'''import Kuramoto.Middle.{ns}Cells
import Kuramoto.Middle.{ns}.Geometry
namespace Kuramoto.Middle.{ns}
open Kuramoto.Near Mu0 Poly
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
theorem fragment : M6.Part 1 (265/1000) (299/1000) (fun X => X {k} ≤ 235/1000) := by
  intro V _ _ s hd O hm hw0 hw1 hl hh hc
  have hp : 0 < O.sheets.width := by linarith
  obtain ⟨b,hb,hc⟩ := cover O hm hl hh hc hw0 hw1
  rw [leaves] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with '''+'|'.join('rfl' for _ in C)+'\n'+''.join(f'  · exact C{i}.exclude O hd hp hc\n' for i in range(len(C)))+f'end\nend Kuramoto.Middle.{ns}\n'
Path(f'lean/Kuramoto/Middle/{ns}Complete.lean').write_text(st)
print('CERTIFIED proposed original geometry',name,len(C),flush=True)
