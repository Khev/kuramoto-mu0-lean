import Kuramoto.P3.SplitRigid
/-! PROVED. The static coefficient test follows from the component degree
counts. All masses and rates are normalized by the vertex count. -/
open Finset
namespace Kuramoto.P3

theorem degree_controls_signed_rates {I : Type*} [Fintype I] (side : I → Bool)
    (size rate : I → ℝ) {μ l : ℝ} (hμ : 11/16 ≤ μ) (hl : l ≤ 1-μ)
    (hsz : ∀ i, 0 ≤ size i) (hk : ∀ i, 0 ≤ rate i)
    (hdeg : ∀ i, μ ≤ size i+2*rate i) (hcap : ∀ i, rate i ≤ l)
    (htotal : (∑ i, size i)+2*l ≤ 1)
    (htwo : ∀ b, (univ.filter (fun i => side i=b)).card ≤ 2)
    (hother : ∀ b, (univ.filter (fun i => side i=b)).Nonempty)
    (hlower : ∀ b, μ ≤ l+2*∑ i ∈ univ.filter (fun i => side i=b), size i) :
    ∀ i, (if side i then (1:ℝ) else -1)*
      (∑ j, (if side j then (1:ℝ) else -1)*rate j) ≤ (13/9)*rate i := by
  classical
  intro i
  let S := univ.filter (fun j => side j=side i)
  let O := univ.filter (fun j => side j=(!side i))
  have hi : i ∈ S := by simp [S]
  obtain ⟨o,ho⟩ := hother (!side i)
  have hoo : o ∈ O := ho
  have hsplit (f : I → ℝ) : (∑ j ∈ S, f j)+(∑ j ∈ O, f j)=∑ j, f j := by
    have h1 : Disjoint S O := by
      rw [disjoint_left]
      intro j hj hj'
      have hh := (mem_filter.mp hj).2
      have hh' := (mem_filter.mp hj').2
      cases h : side i <;> simp_all [S,O]
    have h2 : S∪O=univ := by ext j; cases h : side i <;> cases h' : side j <;> simp [S,O,h,h']
    rw [← sum_union h1,h2]
  have heq : (if side i then (1:ℝ) else -1)*(∑ j, (if side j then (1:ℝ) else -1)*rate j)=
      (∑ j ∈ S, rate j)-(∑ j ∈ O, rate j) := by
    rw [← hsplit]
    have hs (j) (hj : j ∈ S) : side j=side i := (mem_filter.mp hj).2
    have hop (j) (hj : j ∈ O) : side j=(!side i) := (mem_filter.mp hj).2
    have h1 : (∑ j ∈ S,(if side j then (1:ℝ) else -1)*rate j)=
        (if side i then (1:ℝ) else -1)*∑ j ∈ S,rate j := by
      rw [mul_sum]; exact sum_congr rfl (fun j hj => by rw [hs j hj])
    have h2 : (∑ j ∈ O,(if side j then (1:ℝ) else -1)*rate j)=
        (if !side i then (1:ℝ) else -1)*∑ j ∈ O,rate j := by
      rw [mul_sum]; exact sum_congr rfl (fun j hj => by rw [hop j hj])
    rw [h1,h2]
    cases h : side i <;> norm_num <;> ring 
  rw [heq]
  have hOn : 0 ≤ ∑ j ∈ O, rate j := sum_nonneg fun j _ => hk j
  by_cases h : S={i}
  · rw [h,sum_singleton]
    linarith [hk i]
  have hj' : ∃ j ∈ S, j≠i := by
    by_contra! hn
    apply h
    ext j
    simpa using (show j ∈ S ↔ j=i from ⟨fun hj => hn j hj,fun e => e ▸ hi⟩)
  obtain ⟨j,hj,hne⟩ := hj'
  have pair : ({i,j} : Finset I) ⊆ S := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have hpair := sum_le_sum_of_subset_of_nonneg (f := size) pair (fun k _ _ => hsz k)
  simp [Ne.symm hne] at hpair
  have ho1 : size o ≤ ∑ j ∈ O, size j := single_le_sum (fun j _ => hsz j) hoo
  have ho2 : rate o ≤ ∑ j ∈ O, rate j := single_le_sum (fun j _ => hk j) hoo
  have hside : ∑ j ∈ S, rate j ≤ 2*l := by
    have h1 := sum_le_sum (s := S) (fun j _ => hcap j)
    have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast htwo (side i)
    have hlpos := (hk i).trans (hcap i)
    simpa using h1.trans (show (∑ _j ∈ S,l) ≤ 2*l by
      simpa using mul_le_mul_of_nonneg_right h2 hlpos)
  let y := ∑ j ∈ O, size j
  have ht : (∑ j ∈ S, size j)+y+2*l ≤ 1 := by simpa only [y,hsplit] using htotal
  apply split_mass_coefficient hμ hl (y := y) (xi := size i)
  · have h0 := hlower (!side i); change μ ≤ l+2*y at h0; linarith
  · linarith [hdeg i,hdeg j,hcap i,hcap j]
  · linarith [hdeg j,hcap j]
  · exact hdeg i
  · change size o ≤ y at ho1
    linarith [hdeg o]

#print axioms degree_controls_signed_rates
end Kuramoto.P3
