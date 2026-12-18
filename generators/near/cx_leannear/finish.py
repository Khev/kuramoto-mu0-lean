from generate import *
def endgame():
    O='import Kuramoto.Near.Integration\n'+''.join(f'import Kuramoto.Near.Root{i}\n' for i in range(1,7))
    O+='''
namespace Kuramoto.Near
open Mu0
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
theorem star {k l h : ℤ} {ps : List Patch} {xs : List ℤ}
    (ok : Verified k l h ps) (hp : spans ps 1 0 xs = true)
    (hn : spans ps (-1) 0 xs = true) (hk : 1/4 < threshold k)
    (hl : 0 ≤ (l:ℝ)) (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hw : (l:ℝ)/1000 ≤ O.sheets.width) (hw' : O.sheets.width ≤ (h:ℝ)/1000)
    (hm : ∀ i, O.X i ≤ threshold k) : False := by
  have hz : O.sheets.z ∈ Set.Icc (sqZ l) (sqZ h) := by
    rw [← O.sheets.width_sq]
    exact ⟨pow_le_pow_left₀ (by positivity) hw 2,
      pow_le_pow_left₀ O.sheets.width_nonneg hw' 2⟩
  obtain ⟨F,e⟩ := testsAt ok hp hn O.sheets hz
  apply e.exclude hd hk
  intro i
  obtain ⟨j,rfl⟩ := (axes O.base O.reflect).surjective i
  exact hm j

def Slab (l h k : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ O : OrderedSheets s.θ, l ≤ O.sheets.width → O.sheets.width ≤ h →
      (∀ i, O.X i ≤ k) → False

'''
    for i,(name,_,l,h,k) in enumerate(slabs('W5'),1):
        d=signed('W5',name)
        xs=[int(x*1000) for x in d.K[1:]]
        O+=f'''theorem slab{i} : Slab ({int(l*1000)}/1000) ({int(h*1000)}/1000) ({int(k*100000)}/100000) := by
  intro V _ _ s hd O hw hw' hm
  apply star (xs:={xs}) W{i}.verified (by decide +kernel) (by decide +kernel)
    (by norm_num [threshold]) (by norm_num) hd O
  · norm_num at hw ⊢; exact hw
  · norm_num at hw' ⊢; exact hw'
  · norm_num [threshold] at hm ⊢; exact hm

'''
    O+='''/-- PROVED. The entire raw W5 packet at the rational floor. -/
theorem W5 (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (ha : 1/100 ≤ O.sheets.width) (hb : O.sheets.width ≤ 53/500) :
    ∃ i, 26142/100000 < O.X i := by
  by_contra! hn
'''
    for i,(_,_,l,h,k) in enumerate(slabs('W5'),1):
        if i<6:O+=f'  by_cases t{i} : O.sheets.width ≤ {int(h*1000)}/1000\n  · '
        else: O+='  '
        O+=f'exact slab{i} V s hd O (by linarith) (by linarith) (fun j => by linarith [hn j])\n'
    O+='end Kuramoto.Near\n'
    (out/'W5.lean').write_text(O)
if __name__=='__main__':endgame()
