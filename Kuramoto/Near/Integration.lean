import Kuramoto.Near.Phase
import Kuramoto.Kernel.Moments
import Kuramoto.Kernel.Polarization
namespace Kuramoto.Near
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V]
variable {θ : V → ℝ} {P : FullSheets θ} {i : Fin 4} {f : V → Atom}
omit [Nonempty V] in
lemma avg_sub (f g : V → ℝ) : avg (fun u => f u-g u) = avg f-avg g := by
  simp [avg,sum_sub_distrib,sub_div]
omit [Nonempty V] in
lemma avg_sum {I : Type} [Fintype I] (F : I → V → ℝ) :
    avg (fun v => ∑ i, F i v) = ∑ i, avg (F i) := by
  unfold avg; rw [sum_comm, sum_div]
omit [Nonempty V] in
lemma pair_sub (f g : V → V → ℝ) :
    pairAvg (fun u v => f u v-g u v) = pairAvg f-pairAvg g := by
  simp only [pairAvg,avg_sub]
omit [Nonempty V] in
lemma pair_eq (f : V → V → ℝ) :
    pairAvg f = Kernel.pair (fun _ : V => (Fintype.card V:ℝ)⁻¹) f := by
  rw [pairAvg_eq]; unfold Kernel.pair
  simp_rw [← mul_sum]; ring

omit [Nonempty V] in
lemma gram_nonneg (f : V → Atom) :
    0 ≤ pairAvg (fun a b => ∑ i ∈ range 12, (f a).r.u i*(f b).r.u i) := by
  rw [pair_eq]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Kernel.pair_gram _ (fun (i : Fin 12) v => (f v).r.u i)]
  exact sum_nonneg fun _ _ => sq_nonneg _

def price (P : FullSheets θ) (i : Fin 4) (l : Atom) :=
  (∑ j, l.r.a (j-i)*P.X j) - l.r.d*P.z

omit [Nonempty V] in
lemma Represents.avg_a (h : Represents P i f) (a : Fin 4 → ℝ) :
    avg (fun v => a (f v).j) = ∑ j, a (j-i)*P.X j := by
  simp_rw [P.mass_indicator, ← avg_mul]
  rw [← avg_sum]
  simp [h.j,mul_ite]

lemma Represents.part_mean (h : Represents P i f) (l : Atom) :
    avg (fun v => part l (f v)) = m*l.r.b-price P i l := by
  unfold part price
  rw [avg_add,avg_add,avg_sub,avg_const,h.avg_a,avg_mul,avg_mul,h.meanP,h.meanQ]
  ring

theorem row_bound {s : Far.St V} {Q : FullSheets s.θ} (hd : DegreeGE s m)
    (h : Represents Q i f) (hb : ∀ v, 0 ≤ (f v).r.b)
    (he : ∀ v u, PairGood (f v) (f u)) :
    avg (fun v => price Q i (f v)) ≤ 0 := by
  let B := fun v => (f v).r.b
  let T := fun v => (f v).r.t
  let U := fun v (b : Fin 19) => (f v).r.v b
  let R := fun v u => envelope (f v) (f u)
  have hlo := kernel_lower s hd B T U hb
  have hup : pairAvg (fun v u => s.A v u*kernel s B T U v u) ≤ pairAvg R := by
    apply pairAvg_mono; intro v u
    exact link_majorant (s.nonneg v u) (s.le_one v u) (he v u).1
      ((h.kernel_eq v u).le.trans (he v u).2)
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

lemma avg_strict {g : V → ℝ} (h : ∀ v, 0 < g v) : 0 < avg g :=
  div_pos (sum_pos (fun i _ => h i) univ_nonempty) (by exact_mod_cast Fintype.card_pos)

lemma polar_impossible (t : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1)
    (hp : ∀ i j, 0 < G i j + G j i) (hg : ∀ i, ∑ j, t j * G i j ≤ 0) : False := by
  have hz : ∃ i, 0 < t i := by
    by_contra! hn
    have : ∑ i, t i ≤ 0 := sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨u,hu⟩ := hz
  have hn : ∑ i, ∑ j, t i*t j*G i j ≤ 0 := by
    simp only [mul_assoc,← mul_sum]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i) (hg i)
  have hm : 0 < ∑ i, ∑ j, t i*t j*(G i j+G j i) := by
    have ha (i j) := mul_nonneg (mul_nonneg (h0 i) (h0 j)) (hp i j).le
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => ha i j)
    exact ⟨u,mem_univ _,sum_pos' (fun j _ => ha u j)
      ⟨u,mem_univ _,mul_pos (mul_pos hu hu) (hp u u)⟩⟩
  rw [Kernel.polarization_identity] at hn; linarith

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
end Kuramoto.Near
