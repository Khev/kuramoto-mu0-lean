"""Generate and prove E3's ten bands and sixty supporting planes."""
from generate import *
r=data('E3','all.json')
assert r['upper']==30805 and rat(r['H'])==Q(101,10000) and rat(r['e'])==Q(9,100000)
K=[25000,25900,26142,26400,26741,27141,28100,29100,30000,30500,30805]
edges=[100,114,123,134,148,160]
s='''import Kuramoto.Near.Small
/-! PROVED. E3 root bands with the exact integer triples from all.json.
    Every endpoint inequality and both mass alternatives are checked. -/
namespace Kuramoto.Near.Exterior
open Mu0 Bounds
structure Line where
  p : ℕ
  u : ℕ
  v : ℕ
structure Band where
  lo : ℕ
  hi : ℕ
  lines : List Line

def Above (t : Line) (M W C : ℝ) : Prop :=
  (t.u:ℝ)/100000*M+t.v/100000 ≤ (t.p:ℝ)/100*W+C

def EndOK (t : Line) (X : ℝ) : Prop :=
  ((t.u:ℝ)/100000*X+t.v/100000)^2 ≤
    (t.p:ℝ)/100 * (2*X*(6929/10000-X)-36/100000)
def Good (b : Band) : Prop :=
  ∀ t ∈ b.lines, EndOK t (b.lo/100000) ∧ EndOK t (b.hi/100000)

def InBand (b : Band) (M : ℝ) : Prop :=
  (b.lo:ℝ)/100000 ≤ M ∧ M ≤ b.hi/100000
def Inside (b : Band) (M W B C : ℝ) : Prop :=
  InBand b M ∧ 1-30805/100000 ≤ 2*W+C ∧
  (b.hi ≤ 26741 → C ≤ 25542/100000 ∨ B ≤ 25542/100000) ∧
  (∀ t ∈ b.lines, Above t M W C)
'''
for i,(l,h,slopes) in enumerate(zip(K[:-1],K[1:],r['slopes'],strict=True)):
    triples=','.join(f'⟨{p},{u},{v}⟩' for p,(u,v) in zip(edges,slopes,strict=True))
    s+=f'''
def band{i} : Band := ⟨{l},{h},[{triples}]⟩
lemma good{i} : Good band{i} := by
  intro t ht
  simp only [band{i},List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [EndOK,band{i}]
'''
s+='''
def bands : List Band := ['''+','.join('band'+str(i) for i in range(10))+''']
theorem cover {M : ℝ} (ha : 1/4 ≤ M) (hb : M ≤ 30805/100000) :
    ∃ b ∈ bands, Good b ∧ InBand b M := by
'''
for i,h in enumerate(K[1:]):
    if i<9:s+=f'  by_cases h{i} : M ≤ {h}/100000\n  · '
    else:s+='  '
    s+=f'refine ⟨band{i},by simp [bands],good{i},?_⟩\n    ' if i<9 else f'refine ⟨band{i},by simp [bands],good{i},?_⟩\n  '
    s+=f'simp only [InBand,band{i}]; push_cast; constructor <;> linarith\n'
s+='''
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {O : OrderedSheets s.θ}
theorem route (hd : DegreeGE s m) (hp : 0 < O.sheets.width)
    (hh : O.sheets.width ≤ 101/10000) (hs : 6/1000 ≤ deviation O)
    {i : Fin 4} (hm : ∀ j, O.X j ≤ O.X i) :
    ∃ b ∈ bands, Inside b (O.X i) (O.X 0) (O.X 2) (O.X 3) := by
  have h := small hd hm hp hh
  obtain ⟨b,hb,g,hM⟩ := cover (quarter O hm) h.top
  refine ⟨b,hb,hM,h.plane,?_,?_⟩
  · intro he
    apply small_split hs hm
    have hh' : (b.hi:ℝ) ≤ 26741 := by exact_mod_cast he
    exact hM.2.trans (by linarith)
  · intro t ht
    obtain ⟨el,eh⟩ := g t ht
    exact secant (by positivity) hM.1 hM.2 (O.mass_nonneg _) (O.mass_nonneg _) h.wc el eh

def Residual : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s m →
    ∀ (O : OrderedSheets s.θ), 0 < O.sheets.width → O.sheets.width ≤ 101/10000 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 → (∀ j, O.X j ≤ O.X i) →
      ∀ b ∈ bands, Inside b (O.X i) (O.X 0) (O.X 2) (O.X 3) → False

theorem e3 (res : Residual) : E3 := by
  intro V _ _ s hd O hp hh hs
  have he : DegreeGE s m := fun i => packet_floor_lt_mu0.le.trans (hd i)
  rcases O.heaviest with hm|hm
  · obtain ⟨b,hb,h⟩ := route he hp hh hs hm
    exact res V s he O hp hh 1 (by decide) hm b hb h
  · obtain ⟨b,hb,h⟩ := route he hp hh hs hm
    exact res V s he O hp hh 2 (by decide) hm b hb h
end Kuramoto.Near.Exterior
'''
(out/'Exterior.lean').write_text(s)
