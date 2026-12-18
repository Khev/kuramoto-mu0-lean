import Kuramoto.P3.CornerCounts
open Finset
namespace Kuramoto.P3.CornerColor
variable {V : Type} [Fintype V] [Nonempty V] {p : V → ℝ} (D : CornerColor p)
    (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def frac (k : FourCorner) : ℝ := (D.group k).card/(Fintype.card V:ℝ)
noncomputable def mass (c : D.Comp G) : ℝ := (D.verts G c).card/(Fintype.card V:ℝ)
noncomputable def little (a : Bool) : ℝ := min (D.frac (a,false)) (D.frac (a,true))

lemma total_any (a b d : Bool) : D.frac (a,b)+D.frac (!a,d)+D.frac (a,!b)+D.frac (!a,!d)=1 := by
  have hn : (Fintype.card V:ℝ)≠0 := by positivity
  have h : (((D.group (false,false)).card:ℝ)+(D.group (false,true)).card+
      (D.group (true,false)).card+(D.group (true,true)).card)=Fintype.card V := by exact_mod_cast D.group_total
  cases a <;> cases b <;> cases d <;> simp only [Bool.not_true,Bool.not_false,frac] <;> field_simp <;> linarith

lemma sum_member_mass (k) : (∑ c ∈ D.members G k, D.mass G c)=D.frac k := by
  unfold mass frac; rw [← sum_div]; congr 1; exact_mod_cast D.sum_mass G k

lemma upper_frac {μ : ℝ} (hμ : 1/2 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) (k : FourCorner) : D.frac k ≤ 1-μ := by
  exact (div_le_iff₀ (by positivity : (0:ℝ)<Fintype.card V)).2 (D.group_upper G hμ hG hf hs hn k)

lemma mass_degree {μ : ℝ} (hG : AugmentedConnectivityGE G μ) (hf : IsFlat G p) (hs : IsSquare p)
    (c : D.Comp G) : μ ≤ D.mass G c+2*D.little (!(D.loc G c).1) := by
  obtain ⟨i,rfl⟩ := D.comp_onto G c
  have hd := D.vertex_degree G hf hs i
  have h (b : Bool) : μ ≤ D.mass G (D.comp G i)+2*D.frac (!(D.color i).1,b) := by
    have hc := D.links_cap G i b
    have he : (D.links G i false).card=(D.links G i b).card := by cases b <;> first | rfl | exact D.links_balance G hf.1 i
    have h0 : G.minDegree+1 ≤ (D.verts G (D.comp G i)).card+2*(D.group (!(D.color i).1,b)).card := by omega
    have hh : (G.minDegree:ℝ)+1 ≤ ((D.verts G (D.comp G i)).card:ℝ)+2*(D.group (!(D.color i).1,b)).card := by exact_mod_cast h0
    unfold AugmentedConnectivityGE at hG
    unfold mass frac; rw [← mul_div_assoc,← add_div]; exact (le_div_iff₀ (by positivity)).2 (hG.trans hh)
  rw [loc_comp]; change μ ≤ _+2*min _ _
  rcases le_total (D.frac (!(D.color i).1,false)) (D.frac (!(D.color i).1,true)) with h1|h1
  · rw [min_eq_left h1]; exact h false
  · rw [min_eq_right h1]; exact h true

lemma group_degree {μ : ℝ} (hG : AugmentedConnectivityGE G μ) (hf : IsFlat G p) (hs : IsSquare p)
    (k : FourCorner) : μ ≤ D.frac k+2*D.little (!k.1) := by
  obtain ⟨c,hc⟩ := D.member_nonempty G k
  have hh := D.mass_degree G hG hf hs c
  rw [show D.loc G c=k from (mem_filter.mp hc).2] at hh
  have hm := single_le_sum (s := D.members G k) (f := D.mass G) (fun _ _ => by unfold mass; positivity) hc
  rw [D.sum_member_mass] at hm
  linarith

lemma small_member (k : FourCorner) (h : 1 < (D.members G k).card) :
    ∃ c ∈ D.members G k, D.mass G c ≤ D.frac k/2 := by
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp h
  have hp : ({a,b} : Finset _) ⊆ D.members G k := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (f := D.mass G) hp (fun _ _ _ => by unfold mass; positivity)
  rw [D.sum_member_mass] at hh; simp [hab] at hh
  by_cases h : D.mass G a ≤ D.frac k/2
  · exact ⟨a,ha,h⟩
  · exact ⟨b,hb,by linarith⟩

lemma adjacent_cannot_split {μ : ℝ} (hμ : 5/8 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (a b d : Bool)
    (h : 1 < (D.members G (a,b)).card) : (D.members G (!a,d)).card ≤ 1 := by
  by_contra! h'
  obtain ⟨c,hc,hcs⟩ := D.small_member G _ h
  obtain ⟨e,he,hes⟩ := D.small_member G _ h'
  have hd := D.mass_degree G hG hf hs c
  have hd' := D.mass_degree G hG hf hs e
  rw [show D.loc G c=(a,b) from (mem_filter.mp hc).2] at hd
  rw [show D.loc G e=(!a,d) from (mem_filter.mp he).2] at hd'
  simp only [Bool.not_not] at hd'
  have small (x y : Bool) : D.little x ≤ D.frac (x,y) := by cases y <;> first | exact min_le_left .. | exact min_le_right ..
  exact (not_lt_of_ge (adjacent_split_degree (D.total_any a b d) (small (!a) d) (small (!a) (!d))
    (small a b) (small a (!b)) (by linarith) (by linarith))) hμ

lemma at_most_two {μ : ℝ} (hμ : 11/16 < μ) (hG : AugmentedConnectivityGE G μ)
    (hf : IsFlat G p) (hs : IsSquare p) (hn : ¬IsSync p) (a b : Bool) :
    (D.members G (a,b)).card ≤ 2 := by
  by_contra! h
  let l := D.little (!a)
  have hd (c) (hc : c ∈ D.members G (a,b)) : μ-2*l ≤ D.mass G c := by
    have hh := D.mass_degree G hG hf hs c
    rw [show D.loc G c=(a,b) from (mem_filter.mp hc).2] at hh; linarith
  have hl : l ≤ 1-μ := (min_le_left ..).trans (D.upper_frac G (by linarith) hG hf hs hn (!a,false))
  have h3 : (3:ℝ) ≤ (D.members G (a,b)).card := by exact_mod_cast h
  have hh := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul,D.sum_member_mass] at hh
  have ha : 3*(μ-2*l) ≤ D.frac (a,b) := by
    apply le_trans _ hh; exact mul_le_mul_of_nonneg_right h3 (by linarith)
  have htot := D.total_any a b false
  have h1 : l ≤ D.frac (!a,false) := min_le_left ..
  have h2 : l ≤ D.frac (!a,true) := min_le_right ..
  have hc : μ ≤ l+2*D.frac (a,!b) := by
    have h0 := D.group_degree G hG hf hs (!a,false)
    have h1' := D.group_degree G hG hf hs (!a,true)
    have he : D.little a ≤ D.frac (a,!b) := by cases b <;> first | exact min_le_right .. | exact min_le_left ..
    simp only [Bool.not_not] at h0 h1'
    rcases le_total (D.frac (!a,false)) (D.frac (!a,true)) with h'|h'
    · change μ ≤ min _ _+_; rw [min_eq_left h']; linarith
    · change μ ≤ min _ _+_; rw [min_eq_right h']; linarith
  exact (not_lt_of_ge (triple_split_degree (by simp only [Bool.not_false] at htot; linarith) hc hl ha)) hμ
end Kuramoto.P3.CornerColor
