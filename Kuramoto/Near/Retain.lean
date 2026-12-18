import Kuramoto.Near.Transfer
namespace Kuramoto.Near.Central
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {θ : V → ℝ}
abbrev Four := Fin 4 → ℝ
def inn (y w : Four) := ∑ i, y i*w i
def sqmean (y : V → Four) := ∑ j, (avg fun a => y a j)^2

lemma paired (y : V → Four) :
    pairAvg (fun u v => inn (y u) (y v)) = sqmean y := by
  unfold inn sqmean
  rw [show pairAvg (fun u v => ∑ i, y u i*y v i) =
    ∑ i, pairAvg (fun u v => y u i*y v i) by simp only [pairAvg,avg_sum]]
  exact sum_congr rfl fun j _ => by
    rw [Bounds.product (fun u => y u j) (fun u => y u j),pow_two]

def chartVec (P : FullSheets θ) (a : V) : Four :=
  fun i => Bounds.I i (P.corner a)*z P a

lemma norm_avg (y : V → Four) (P : FullSheets θ)
    (h : ∀ a, ∑ j, (y a j)^2 ≤ (5/2)^2*(X P a)^4) :
    sqmean y ≤ (5/2)^2*S P^2 := by
  have he : pairAvg (fun u v => inn (y u) (y v)) ≤
      pairAvg (fun u v => (5/2)^2*((X P u)^2*(X P v)^2)) := by
    apply pairAvg_mono; intro u v
    apply le_of_sq_le_sq _ (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq univ (y u) (y v)).trans
    apply (mul_le_mul (h u) (h v) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  rw [paired,pairAvg_mul,Bounds.product (fun u => (X P u)^2) (fun u => (X P u)^2),← pow_two] at he
  exact he

lemma reserve_le [Nonempty V] (P : FullSheets θ) (hh : P.width ≤ 101/10000)
    (y : V → Four) (h : ∀ a, ∑ j, (chartVec P a j-y a j)^2 ≤ (5/2)^2*(X P a)^4) :
    reserve P ≤ 2*sqmean y := by
  have hs := (moments P).high
  rw [← P.width_sq] at hs
  have hb : S P ≤ 281/10^6 := by
    linarith only [hs,pow_le_pow_left₀ P.width_nonneg hh 2]
  have h0 := P.z_nonneg.trans (moments P).low
  let d := fun a j => chartVec P a j-y a j
  have hd := norm_avg d P h
  have ht : norm2 P ≤ 2*sqmean y + 2*sqmean d := by
    unfold norm2 sqmean
    rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_le_sum; intro j _
    unfold first part1 d chartVec
    rw [avg_sub]; nlinarith only [sq_nonneg ((avg fun a => Bounds.I j (P.corner a)*z P a)-
      2*(avg fun a => y a j))]
  have hy : 0 ≤ sqmean y := sum_nonneg fun _ _ => sq_nonneg _
  unfold reserve; rw [max_le_iff]; constructor <;>
    linarith only [ht,hd,hy,h0,mul_le_mul_of_nonneg_right hb h0]
end
end Kuramoto.Near.Central
