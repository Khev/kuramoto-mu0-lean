import Kuramoto.P3.OrientedPieces
import Kuramoto.P3.LinkCensus
open Finset
namespace Kuramoto.P3.CornerColor
open ComponentChart
variable {V : Type} [Fintype V] [Nonempty V] [LinearOrder V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def edgeCount (i : D.EvenPiece G) := pairCount G (D.label G) i false
lemma count_eq_sum (i : D.EvenPiece G) (b : Bool) :
    pairCount G (D.label G) i b=∑ u ∈ D.verts G i.val, (D.links G u b).card := by
  unfold pairCount verts
  rw [sum_filter]
  apply sum_congr rfl; intro u _
  by_cases h : D.comp G u=i.val
  · have hl := (D.label_left G u i).2 h
    have hc := D.color_left G hl
    simp only [h,ite_true,hl,true_and,D.label_right]
    rw [card_eq_sum_ones,links,sum_filter]
    apply sum_congr rfl; intro v _
    simp [links,hc,and_comm]
  · have hl : D.label G u≠.inl i := fun e => h ((D.label_left G u i).1 e)
    simp [h,hl]

lemma count_both (heq : IsEquilibrium G p) (i : D.EvenPiece G) (b : Bool) :
    pairCount G (D.label G) i b=D.edgeCount G i := by
  unfold edgeCount; rw [D.count_eq_sum,D.count_eq_sum]; apply sum_congr rfl; intro u _
  cases b <;> first | rfl | exact (D.links_balance G heq u).symm

lemma signed_balance (heq : IsEquilibrium G p) :
    (∑ i, (if D.side G i then (1:ℝ) else -1)*(D.edgeCount G i : ℝ))=0 := by
  let sig := fun (i : D.EvenPiece G) => if D.side G i then (1:ℝ) else -1
  let f := fun i b => if b=false then sig i else 0
  have he (u v : V) : byPair G (D.label G) f u v=
      if D.label G v=.inr false then (if G.Adj v u then Real.sin (p u-p v) else 0) else 0 := by
    rw [D.label_turn G u v]
    cases hu : D.label G u with
    | inl i =>
      cases hv : D.label G v with
      | inl j => simp [byPair,hu,hv]
      | inr b => cases h : D.side G i <;> cases b <;> simp [byPair,hu,hv,G.adj_comm u v,f,sig,turn,Turn.value,h]
    | inr d =>
      cases hv : D.label G v with
      | inl j => simp [byPair,hu,hv]
      | inr b => cases b <;> simp [byPair,hu,hv,turn,Turn.value]
  have hsum : (∑ u,∑ v,byPair G (D.label G) f u v)=0 := by
    rw [sum_comm]; apply sum_eq_zero; intro v _
    simp only [he]; split_ifs <;> first | exact heq v | simp
  rw [sum_byPair] at hsum
  simpa [f,sig,edgeCount,mul_comm] using hsum

noncomputable def rate (i : D.EvenPiece G) : ℝ :=
    ((D.edgeCount G i : ℝ)/((D.verts G i.val).card:ℝ))/(Fintype.card V : ℝ)

lemma rate_degree {μ : ℝ} (hG : AugmentedConnectivityGE G μ) (hf : IsFlat G p) (hs : IsSquare p)
    (i : D.EvenPiece G) : μ ≤ D.mass G i.val+2*D.rate G i := by
  have hd (u) (hu : u ∈ D.verts G i.val) :
      μ*(Fintype.card V:ℝ) ≤ ((D.verts G i.val).card:ℝ)+2*(D.links G u false).card := by
    have h := D.vertex_degree G hf hs u
    rw [(mem_filter.mp hu).2] at h
    exact hG.trans (by exact_mod_cast h)
  have hsum := sum_le_sum hd
  have he : (D.edgeCount G i:ℝ)=∑ u ∈ D.verts G i.val, ((D.links G u false).card:ℝ) := by
    exact_mod_cast D.count_eq_sum G i false
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← he] at hsum
  have hz : (0:ℝ)<(D.verts G i.val).card := by exact_mod_cast D.count_mass_pos G i.val
  have hn : (0:ℝ)<Fintype.card V := by positivity
  unfold mass rate
  field_simp; nlinarith only [hsum]

lemma rate_cap (heq : IsEquilibrium G p) (i : D.EvenPiece G) : D.rate G i ≤ D.little true := by
  have cap (b : Bool) : D.rate G i ≤ D.frac (true,b) := by
      have hsum := sum_le_sum (s := D.verts G i.val) (fun u hu => show (D.links G u b).card≤(D.group (true,b)).card by
        have hc := D.color_left G ((D.label_left G u i).2 (mem_filter.mp hu).2)
        simpa [hc] using D.links_cap G u b)
      rw [← D.count_eq_sum, D.count_both G heq, sum_const,nsmul_eq_mul] at hsum
      have hz : (0:ℝ)<(D.verts G i.val).card := by exact_mod_cast D.count_mass_pos G i.val
      unfold rate frac
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ hz).2
      rw [mul_comm]; exact_mod_cast hsum
  exact le_min (cap false) (cap true)

end Kuramoto.P3.CornerColor
