import Kuramoto.Near.StarJoin
namespace Kuramoto.Near.Ultra
open Mu0 Finset
open Kuramoto.Near.Central (Four inn sqmean paired)
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}

def y (O : OrderedSheets θ) (i : V) := maskI 60 (O.offset i) (Real.sin (O.offset i))
def Y (O : OrderedSheets θ) (i : V) (j : Fin 4) := if O.label i = j then y O i else 0
def power (O : OrderedSheets θ) (i : V) := maskI 60 (O.offset i) (inner2 (O.offset i))
def fourth (O : OrderedSheets θ) (i : V) := maskI 60 (O.offset i) (inner4 (O.offset i))
def insideB (O : OrderedSheets θ) (f : Test V) (i : V) := maskI 60 (O.offset i) (f.β i)

structure Majorant (V : Type) where
  price : V → Four
  err : V → Four
  gram : V → Four

def Majorant.localPart (m : Majorant V) (O : OrderedSheets θ) (i j : V) :=
  m.price i (O.label j) + inn (m.err i) (Y O j)
def Majorant.bound (m : Majorant V) (O : OrderedSheets θ) (i j : V) :=
  (m.localPart O i j + m.localPart O j i) +
  2*(y O i*y O j) - 32/10*inn (Y O i) (Y O j) -
  inn (m.gram i) (m.gram j) + 4*(power O i*power O j)

structure Inner (O : OrderedSheets s.θ) (f : Test V) (m : Majorant V) : Prop where
  one : ∀ i, (∑ j, m.price i j*O.X j) - mu0*insideB O f i ≤
    154/10*O.sheets.radianSq*power O i-26*fourth O i
  small : ∀ i, ∑ j, (m.err i j)^2 ≤ 19*power O i^2
  pos : ∀ i j, 0 ≤ m.bound O i j
  linked : ∀ i j, inside 60 (O.offset i) (O.offset j)*f.K s i j ≤ m.bound O i j

omit [Nonempty V] in
lemma error_mean (m : Majorant V) (O : OrderedSheets θ)
    (h : ∀ i, ∑ j, (m.err i j)^2 ≤ 19*power O i^2) :
    sqmean m.err ≤ 19*S O^2 := by
  have he : pairAvg (fun u v => inn (m.err u) (m.err v)) ≤
      pairAvg (fun u v => 19*(power O u*power O v)) := by
    apply pairAvg_mono; intro u v
    have hn (a) : 0 ≤ power O a := by
      unfold power maskI;split
      · exact inner2_pos _
      · exact le_rfl
    have := hn u;have := hn v
    apply le_of_sq_le_sq _ (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq univ (m.err u) (m.err v)).trans
    apply (mul_le_mul (h u) (h v) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  rw [paired,pairAvg_mul,Bounds.product (power O) (power O),← pow_two] at he
  exact he

omit [Nonempty V] in
lemma cross (m : Majorant V) (O : OrderedSheets θ)
    (h : ∀ i, ∑ j, (m.err i j)^2 ≤ 19*power O i^2) :
    pairAvg (fun i j => inn (m.err i) (Y O j)) ≤
    11/10*meanSq O 60 Real.sin+19/(44/10)*S O^2 := by
  have he : pairAvg (fun i j => inn (m.err i) (Y O j)) ≤
      11/10*sqmean (Y O)+1/(44/10)*sqmean m.err := by
    unfold inn sqmean
    rw [show pairAvg (fun u v => ∑ i, m.err u i*Y O v i) =
      ∑ i, pairAvg (fun u v => m.err u i*Y O v i) by simp only [pairAvg,avg_sum]]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [Bounds.product (fun u => m.err u i) (fun v => Y O v i)]
    linarith only [sq_nonneg ((avg fun u => m.err u i)-22/10*(avg fun v => Y O v i))]
  change _ ≤ 11/10*sqmean (Y O)+_
  linarith only [he,error_mean m O h]

omit [Nonempty V] in
lemma local_mean (O : OrderedSheets s.θ) (f : Test V) {m : Majorant V} (h : Inner O f m) :
    pairAvg (m.localPart O) - mu0*avg (insideB O f) ≤
      154/10*O.sheets.radianSq*S O-26*F4 O+
        (11/10*meanSq O 60 Real.sin+19/(44/10)*S O^2) := by
  have hn := avg_mono h.one
  rw [avg_sub,avg_mul,avg_sub,avg_mul,avg_mul] at hn
  have he : pairAvg (fun i j => m.price i (O.label j)) = avg (fun i => ∑ j, m.price i j*O.X j) := by
    unfold pairAvg; simp_rw [sheet_avg]
  unfold Majorant.localPart
  rw [pairAvg_add,he,add_sub_right_comm]
  exact add_le_add hn (cross m O h.small)

omit [Nonempty V] in
lemma mixed (O : OrderedSheets s.θ) (f : Test V) {m : Majorant V} (h : Inner O f m) :
    centerPay O f 60 ≤
      154/10*O.sheets.radianSq*S O - 26*F4 O + gauge O 60 Real.sin -
      1/2*meanSq O 60 Real.sin + (19/(44/10)+2)*S O^2 := by
  have he : pairAvg (fun i j => inside 60 (O.offset i) (O.offset j)*(s.A i j*f.K s i j)) ≤
      pairAvg (m.bound O) := by
    apply pairAvg_mono;intro i j
    rw [mul_left_comm]
    exact link_majorant (s.nonneg i j) (s.le_one i j) (h.pos i j) (h.linked i j)
  unfold Majorant.bound at he
  rw [pairAvg_add,pair_sub,pair_sub,pairAvg_add,Bounds.flip,pairAvg_mul,Bounds.product,
    pairAvg_mul,paired,paired,pairAvg_mul,Bounds.product] at he
  have hg : 0 ≤ sqmean m.gram := sum_nonneg fun _ _ => sq_nonneg _
  have ha : avg (y O) = ∑ i, PM O 60 Real.sin i := (pm_sum O 60 Real.sin).symm
  rw [ha,show sqmean (Y O) = meanSq O 60 Real.sin by rfl,show avg (power O) = S O by rfl] at he
  unfold centerPay gauge
  have hl := local_mean O f h
  unfold insideB at hl
  linarith only [he,hg,hl]
end
end Kuramoto.Near.Ultra
