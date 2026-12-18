import Kuramoto.Near.Planes
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
  {O : OrderedSheets s.θ} {i : Fin 4}
structure Small (O : OrderedSheets s.θ) (i : Fin 4) : Prop where
  top : O.X i ≤ 30805/100000
  bottom : ∀ j, 19/100 < O.X j
  cut : ∀ a b, O.X a*(6929/10000-O.X a) ≤ 2*O.X b*O.X (b+1)+18/100000
  plane : 1-30805/100000 ≤ 2*O.X 0 + O.X 3
  wc : O.X i*(6929/10000-O.X i) ≤ 2*O.X 0*O.X 3+18/100000

theorem small (hd : DegreeGE s m) (hm : ∀ j, O.X j ≤ O.X i)
    (hp : 0 < O.sheets.width) (hh : O.sheets.width ≤ 101/10000) : Small O i := by
  have hc := necessary hd hm (by norm_num : (0:ℝ) < 101/10000) hh
  have h1 : O.X i ≤ 37/100 := mass_bound hd _ hp (by linarith) _
  have hq := prod_min (quarter O hm) h1
  have hmin (k) : 149/1000 < O.X k := by
    have e := hc.small le_rfl i k
    linarith only [e,hq,h1,mul_le_mul_of_nonneg_left ((hm (k+1)).trans h1) (O.mass_nonneg k)]
  have ht : O.X i ≤ 30805/100000 := by
    have e := hc.opp
    by_contra! h
    have he : 0 < O.X i+m-1 := by unfold m; linarith
    have hu := mul_lt_mul_of_pos_right (hmin (i+2)) he
    unfold m at e hu
    linarith only [h,e,hu]
  have hcut (a b) : O.X a*(6929/10000-O.X a) ≤ 2*O.X b*O.X (b+1)+18/100000 := by
    have e := hc.small le_rfl a b
    unfold m at e
    linarith only [e,ht,O.mass_nonneg a]
  have hbot (k) : 19/100 < O.X k := by
    by_contra! h
    have e := hcut (k+1) k
    nlinarith only [e,mul_le_mul_of_nonneg_right h (O.mass_nonneg (k+1)),
      mul_le_mul_of_nonneg_left ((hm (k+1)).trans ht) (O.mass_nonneg (k+1)), hmin (k+1)]
  have hw (a) : O.X a*(6929/10000-O.X a) ≤ 2*O.X 0*O.X 3+18/100000 := by
    have e := hcut a 3
    rw [show (3:Fin 4)+1 = 0 by decide] at e
    linarith only [e]
  refine ⟨ht,hbot,hcut,?_,hw i⟩
  by_contra! h
  nlinarith only [hw 3,hbot 3,mul_le_mul_of_nonneg_left h.le (O.mass_nonneg 3)]

omit [Nonempty V] in
lemma small_split (hs : 6/1000 ≤ deviation O) (hm : ∀ j, O.X j ≤ O.X i)
    (ht : O.X i ≤ 26741/100000) : O.X 3 ≤ 25542/100000 ∨ O.X 2 ≤ 25542/100000 := by
  have h0 : 26141/100000 < nominal := by norm_num [nominal]
  have h1 : nominal < 26142/100000 := by norm_num [nominal]
  by_contra! hn
  apply (not_lt_of_ge hs)
  unfold deviation
  simp only [max_lt_iff,abs_lt]
  constructor
  · constructor <;> linarith [O.C_le_A,hm 1]
  · constructor <;> constructor <;> linarith [hm 2,hm 3]

lemma secant {L H p a b M W C : ℝ} (hp : 0 ≤ p) (hl : L ≤ M) (hh : M ≤ H)
    (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : M*(6929/10000-M) ≤ 2*W*C+18/100000)
    (eL : (a*L+b)^2 ≤ p*(2*L*(6929/10000-L)-36/100000))
    (eH : (a*H+b)^2 ≤ p*(2*H*(6929/10000-H)-36/100000)) :
    a*M+b ≤ p*W+C := by
  have he : (a*M+b)^2 ≤ p*(2*M*(6929/10000-M)-36/100000) := by
    rcases hl.eq_or_lt with he|he
    · rw [← he]; exact eL
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hh))
    have hn : 0 ≤ (a^2+2*p)*(H-L)*(M-L)*(H-M) := by
      have := sub_nonneg.mpr hh
      have := sub_nonneg.mpr hl
      have := sub_nonneg.mpr (hl.trans hh)
      positivity
    linarith only [mul_le_mul_of_nonneg_left eL (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_left eH (sub_nonneg.mpr hl),hn]
  have he' : (a*M+b)^2 ≤ (p*W+C)^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hw hp,sq_nonneg (p*W-C)]
  nlinarith only [he',add_nonneg (mul_nonneg hp hW) hC]
end
end Kuramoto.Near.Bounds
