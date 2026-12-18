import Kuramoto.Near.Variance
namespace Kuramoto.Near.Central
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}

/-- A common lower bound usable before the certificate weights are known. -/
def reserve (P : FullSheets θ) := max 0 ((norm2 P - 12/1000*S P)/2)

omit [Nonempty V] in
open Bounds in
lemma cuts (hd : DegreeGE s mu0) (O : OrderedSheets s.θ) (hs : deviation O ≤ 61/10000) :
    Cut O (reserve O.sheets) := by
  let e := axes O.base O.reflect
  let P := O.sheets
  have hm (j) : P.X j ≤ 268/1000 := by
    obtain ⟨k,rfl⟩ := e.surjective j
    exact (max_mass O hs k).le
  have core (j k : Fin 4) : ∃ r, (frame P (e j)).X r*(frame P (e j)).X (r+1) =
      O.X k*O.X (k+1) := by
    cases ht : O.reflect
    · refine ⟨e k-e j,?_⟩
      rw [mass,mass,sub_add_cancel,show e k-e j+1+e j = e (k+1) by
        unfold e; simp [axes,ht]; abel]
      rfl
    · refine ⟨e (k+1)-e j,?_⟩
      rw [mass,mass,sub_add_cancel,show e (k+1)-e j+1+e j = e k by
        unfold e; simp [axes,ht]; abel,mul_comm]
      rfl
  have hmass (j) : (frame P (e j)).M = O.X j := by rw [Frame.M,mass,zero_add]; rfl
  have hcut (j) : deficit O j ≤ (frame P (e j)).loss + 2*Central.opp s O := by
    obtain ⟨k,hk⟩ := core j 3
    have h := (frame P (e j)).transfer_bound (fun v => packet_floor_lt_mu0.le.trans (hd v)) k
    rw [hmass,opp_same P (e j) 0,mul_assoc 2,hk,show (3:Fin 4)+1=0 by decide] at h
    unfold deficit Central.opp
    unfold P at *
    linarith only [h]
  refine ⟨le_max_left _ _,?_,?_⟩
  · intro j _
    exact (hcut j).trans (add_le_add_left (var_bounds P (e j) hm).1 _)
  · intro j _
    have h : (norm2 P - 12/1000*S P)/2 ≤ reserve P := le_max_right _ _
    have hd' := hcut j
    have h' := (var_bounds P (e j) hm).2
    unfold P at *
    linarith only [hd',h',h]

lemma cancel {S z V O g L y G : ℝ} (hs : 0 < S) (hb : S ≤ 281/10^6)
    (hz : z ≤ S) (hw : z ≤ (101/10000)^2) (hv : 0 ≤ V) (hc : S-z ≤ 3/2*V)
    (ho : 0 ≤ O) (ho' : O ≤ 54/100*S) (hg : 0 ≤ g) (hg' : g ≤ G)
    (hj : L ≤ 8*S) (upper : y-1/10^12*S+14/10000*O+G ≤ 0)
    (lower : 23/100*z*L+4/1000*V+2*(1/10^12)*S ≤ y+shift S O g*L) :
    False := by
  have h0 : 0 ≤ shift S O g - 23/100*z := by
    unfold shift; rw [min_def]; split <;> linarith
  have h1 : shift S O g ≤ 23/100*S+165/100*G+165/100*O+1/10^15 := by
    unfold shift; linarith only [hg',min_le_right (33/100*S) (23/100*S+165/100*g)]
  have h2 : (S-z)*S ≤ 3/2*V*(281/10^6) := mul_le_mul hc hb hs.le (by positivity)
  have h3 := mul_le_mul_of_nonneg_left ho' (sub_nonneg.mpr hz)
  have h4 := mul_le_mul_of_nonneg_right hw ho
  have h5 := mul_le_mul_of_nonneg_right hb (hg.trans hg')
  linarith only [hs,hv,ho,hg.trans hg',upper,lower,h2,h3,h4,h5,
    mul_le_mul_of_nonneg_right h1 hs.le,mul_le_mul_of_nonneg_left hj h0]
end
end Kuramoto.Near.Central
