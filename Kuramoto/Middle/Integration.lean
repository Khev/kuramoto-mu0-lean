import Kuramoto.Middle.Strips
namespace Kuramoto.Middle
open Kuramoto.Near Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V]
variable {θ : V → ℝ}
lemma kernel_eq {s : Far.St V} {O : FullSheets s.θ} {i : Fin 4} {f : V → Atom}
    (g : Represents O i f) (u v : V) :
    kernel s (fun a => (f a).r.b) (fun a => (f a).r.t)
      (fun a (b : Fin 23) => (f a).r.v b) u v = kern (f u) (f v) := by
  unfold kernel kern
  rw [(g.diff u v).1,(g.diff u v).2,← Fin.sum_univ_eq_sum_range]
variable {i : Fin 4} {f : V → Atom}
theorem row_bound {s : Far.St V} {Q : FullSheets s.θ} (hd : DegreeGE s m)
    (h : Represents Q i f) (hb : ∀ v, 0 ≤ (f v).r.b)
    (he : ∀ v u, PairGood (f v) (f u)) :
    avg (fun v => price Q i (f v)) ≤ 0 := by
  let B := fun v => (f v).r.b
  let T := fun v => (f v).r.t
  let U := fun v (b : Fin 23) => (f v).r.v b
  let R := fun v u => envelope (f v) (f u)
  have hlo := kernel_lower s hd B T U hb
  have hup : pairAvg (fun v u => s.A v u*kernel s B T U v u) ≤ pairAvg R := by
    apply pairAvg_mono; intro v u
    exact link_majorant (s.nonneg v u) (s.le_one v u) (he v u).1
      ((kernel_eq h v u).le.trans (he v u).2)
  have er : pairAvg R =
      2*(m*avg B-avg (fun v => price Q i (f v))) -
      pairAvg (fun a b => ∑ k ∈ range 12, (f a).r.u k*(f b).r.u k) := by
    unfold R envelope
    rw [pair_sub,pairAvg_add,pairAvg_swap (fun v u => part (f v) (f u)),← two_mul]
    congr 2
    unfold pairAvg
    simp_rw [h.part_mean]
    rw [avg_sub,avg_mul]
  rw [er] at hup
  linarith only [hlo,hup,gram_nonneg f]

def weights (P : FullSheets θ) (k : ℤ) (i : Fin 4) :=
  (threshold k-P.X i)/(4*threshold k-1)
variable {k : ℤ}
lemma weight_sum (P : FullSheets θ) (hk : 1/4 < threshold k) :
    ∑ j, weights P k j = 1 := by
  have h : 4*threshold k-1 ≠ 0 := by linarith
  unfold weights
  rw [← sum_div,sum_sub_distrib,P.mass_one,div_eq_iff h]
  simp

lemma price_eq (P : FullSheets θ) (hk : 1/4 < threshold k) (i : Fin 4) (l : Atom) :
    price P i l = ∑ j, weights P k j * corner k l.r (j-i) P.z := by
  have e : ∑ j, l.r.a (j-i) = ∑ j, l.r.a j := Equiv.sum_comp (Equiv.subRight i) l.r.a
  have h : 4*threshold k-1 ≠ 0 := by linarith
  have h' (j : Fin 4) : weights P k j * ((4*threshold k-1)*l.r.a (j-i)) =
      threshold k*l.r.a (j-i) - l.r.a (j-i)*P.X j := by
    unfold weights; rw [← mul_assoc,div_mul_cancel₀ _ h]; ring
  unfold price corner
  simp only [mul_sub (weights P k _) _ _]
  simp_rw [h']
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,weight_sum P hk,
    sum_sub_distrib,← mul_sum,e]
  ring

theorem TestsAt.exclude {s : Far.St V} {Q : FullSheets s.θ} {F : Fin 4 → V → Atom}
    (ok : TestsAt Q k F) (hd : DegreeGE s m) (hk : 1/4 < threshold k)
    (hm : ∀ i, Q.X i ≤ threshold k) : False := by
  let g (i j : Fin 4) (v : V) := corner k (F i v).r (j-i) Q.z
  apply polar_impossible (weights Q k) (fun i j => avg (g i j))
    (fun j => div_nonneg (sub_nonneg.mpr (hm j)) (by linarith)) (weight_sum Q hk)
  · intro i j; rw [← avg_add]
    apply avg_strict; intro v
    have e := ok.polar i j v
    unfold charge at e
    rw [(ok.rep i).j,(ok.rep j).j,show Q.corner v-i-(Q.corner v-j) = j-i by abel,
      show Q.corner v-j-(Q.corner v-i) = i-j by abel] at e
    exact e
  · intro i
    have e := row_bound hd (ok.rep i) (ok.b i) (ok.pair i)
    simp_rw [price_eq Q hk] at e
    rw [avg_sum] at e
    simp_rw [avg_mul] at e
    exact e
end
end Kuramoto.Middle
