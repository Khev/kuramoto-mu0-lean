import Kuramoto.Middle.Integration
namespace Kuramoto.Middle
open Kuramoto.Near
open Mu0
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
theorem star {k l h : ℤ} {ps : List Patch} {xs : List ℤ}
    (ok : Verified k l h ps) (hp : spans ps 1 0 xs = true)
    (hn : spans ps (-1) 0 xs = true) (hk : 1/4 < threshold k)
    (hl : 0 ≤ (l:ℝ)) (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hw : (l:ℝ)/10000 ≤ O.sheets.width) (hw' : O.sheets.width ≤ (h:ℝ)/10000)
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

end Kuramoto.Middle
