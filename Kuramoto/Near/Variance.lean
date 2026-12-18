import Kuramoto.Near.Projection
namespace Kuramoto.Near.Central
open Mu0 Bounds Finset
noncomputable section
variable {V : Type} [Fintype V] {s : Far.St V} {θ : V → ℝ}
def z (P : FullSheets θ) (i : V) := chart (P.u i)
def part1 (P : FullSheets θ) (B : V → ℝ) := avg fun i => B i*z P i
def part2 (P : FullSheets θ) (B : V → ℝ) := avg fun i => B i*(z P i)^2
def first (P : FullSheets θ) (j : Fin 4) := part1 P (fun i => I j (P.corner i))
def norm2 (P : FullSheets θ) := ∑ j, (first P j)^2

lemma chord (P : FullSheets s.θ) (a b : V) :
    1 - (arc P a).C (arc P b) ≤ (z P a - z P b)^2/2 := by
  let x := z P a; let y := z P b
  have hx : 1 ≤ chartD x := by unfold chartD;linarith [sq_nonneg x]
  have hy : 1 ≤ chartD y := by unfold chartD;linarith [sq_nonneg y]
  have hp : 1 ≤ chartD x*chartD y := one_le_mul_of_one_le_of_one_le hx hy
  have he : (1-(arc P a).C (arc P b))*(chartD x*chartD y) = (x-y)^2/2 := by
    simp only [Arc.C,arc,chart_cos (P.abs_u a),chart_cos (P.abs_u b),chart_sin]
    change (1-(chartC x/chartD x*(chartC y/chartD y)+x/chartD x*(y/chartD y)))*_ = _
    have := chartD_pos x; have := chartD_pos y
    field_simp; unfold chartD chartC; ring
  exact (le_mul_of_one_le_right (sub_nonneg.mpr (Arc.Cu _ _)) hp).trans_eq he

lemma part_sq (P : FullSheets θ) (B : V → ℝ) (h : ∀ i, 0 ≤ B i) :
    part1 P B ^2 ≤ avg B * part2 P B :=
  Ultra.cauchy3 h (fun i => mul_nonneg (h i) (sq_nonneg (z P i))) (fun _ => le_of_eq (by ring))

lemma sum_var (P : FullSheets s.θ) (i : Fin 4) :
    let B (a : V) := I 0 ((frame P i).J a)
    let N (a : V) := adj ((frame P i).J a)
    (frame P i).loss ≤
      (part2 P B*avg N+avg B*part2 P N-2*part1 P B*part1 P N)/2 := by
  intro B N
  let R (a b : V) := B a*(z P a)^2*N b + B a*(N b*(z P b)^2) -
    2*(B a*z P a)*(N b*z P b)
  have h : (frame P i).loss ≤ pairAvg (fun a b => (1/2)*R a b) := by
    apply pairAvg_mono; intro a b
    have hB : 0 ≤ B a := by unfold B I;split <;> norm_num
    have hN : 0 ≤ N b := (adj_bounds _).1
    have hp := mul_nonneg (mul_nonneg hB hN) (sub_nonneg.mpr (Arc.Cu (arc P a) (arc P b)))
    apply (mul_le_of_le_one_left hp (s.le_one a b)).trans
    apply (mul_le_mul_of_nonneg_left (chord P a b) (mul_nonneg hB hN)).trans
    unfold R; exact le_of_eq (by ring)
  unfold R at h
  simp_rw [mul_assoc (2:ℝ)] at h
  rw [pairAvg_mul,pair_sub,pairAvg_add,pairAvg_mul,
    product (fun a => B a*(z P a)^2) N,product B (fun a => N a*(z P a)^2),
    product (fun a => B a*z P a) (fun b => N b*z P b)] at h
  unfold part1 part2; linarith only [h]

lemma var_bounds (P : FullSheets s.θ) (i : Fin 4) (hm : ∀ j, P.X j ≤ 268/1000) :
    (frame P i).loss ≤ 405/1000*S P ∧
    (frame P i).loss ≤ 268/1000*S P + norm2 P := by
  let F := frame P i
  let B (a : V) := I 0 (F.J a)
  let N (a : V) := adj (F.J a)
  have hb (a) : 0 ≤ B a := by unfold B I; split <;> norm_num
  have hn (a) : 0 ≤ N a := (adj_bounds _).1
  have hv (a) : B a+N a ≤ 1 := by
    unfold B N adj
    have h : 0 ≤ I 2 (F.J a) := by unfold I;split <;> norm_num
    linarith
  have N_eq (a) : N a = I 1 (F.J a)+I 3 (F.J a) := by
    unfold N; generalize F.J a = k; fin_cases k <;> norm_num [adj,I]
  have hB : avg B ≤ 268/1000 := by change F.X 0 ≤ _;unfold F;rw [mass];apply hm
  have hN : avg N ≤ 536/1000 := by
    rw [show N = fun a => I 1 (F.J a)+I 3 (F.J a) from funext N_eq,avg_add]
    change F.X 1+F.X 3 ≤ _
    unfold F; rw [mass,mass];linarith [hm (1+i),hm (3+i)]
  have h2B : 0 ≤ part2 P B := avg_nonneg fun a => mul_nonneg (hb a) (sq_nonneg _)
  have h2N : 0 ≤ part2 P N := avg_nonneg fun a => mul_nonneg (hn a) (sq_nonneg _)
  have hsum : part2 P B + part2 P N ≤ S P := by
    unfold part2 S; rw [← avg_add]; apply avg_mono; intro a
    rw [← add_mul,X,sq_abs]; exact mul_le_of_le_one_left (sq_nonneg _) (hv a)
  have h1 (j : Fin 4) : part1 P (fun a => I j (F.J a)) = first P (j+i) := by
    simp only [part1,first,I,F,frame,sub_eq_iff_eq_add]
  have h1B : part1 P B = first P (0+i) := h1 0
  have h1N : part1 P N = first P (1+i)+first P (3+i) := by
    rw [← h1,← h1]; unfold part1; simp_rw [N_eq,add_mul,avg_add]
  have he : (part1 P B)^2+(part1 P N)^2 ≤ 2*norm2 P := by
    rw [h1B,h1N,norm2,← Equiv.sum_comp (Equiv.addRight i),Fin.sum_univ_four]
    simp only [Equiv.coe_addRight]
    linarith only [sq_nonneg (first P (1+i)-first P (3+i)),sq_nonneg (first P (2+i)),sq_nonneg (first P (0+i))]
  have hl := sum_var P i
  change F.loss ≤ (part2 P B*avg N+avg B*part2 P N-2*part1 P B*part1 P N)/2 at hl
  have hc := sq_nonneg (part1 P B + part1 P N)
  change F.loss ≤ _ ∧ F.loss ≤ _
  constructor
  · linarith only [hl,hc,part_sq P B hb,part_sq P N hn,hsum,h2B,h2N,
      mul_le_mul_of_nonneg_right hN h2B,mul_le_mul_of_nonneg_right hN h2N,
      mul_le_mul_of_nonneg_right hB h2B,mul_le_mul_of_nonneg_right hB h2N]
  · linarith only [hl,hc,he,hsum,h2N,mul_le_mul_of_nonneg_right hN h2B,mul_le_mul_of_nonneg_right hB h2N]
end
end Kuramoto.Near.Central
