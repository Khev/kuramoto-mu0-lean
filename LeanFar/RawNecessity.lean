import LeanFar.Coordinates
import LeanFar.Marked
import LeanFar.Selected

/-! PROVED: raw table readers for arbitrary marked torque rows and phase Grams.
No archive label is accepted as a proof. -/
namespace Kuramoto.Mu0.LeanFar
open _root_.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma raw_table_torque (table : List RawCoord) (i j : Nat) (c d : RawCoord)
    (k : Int) (ks : List Int) (hi : table[i]? = some c) (hj : table[j]? = some d)
    (hc : c.Equivalent (.edge (k+1) (-1) ks))
    (hd : d.Equivalent (.edge (k-1) 1 ks)) :
    qev (rawTableValue s table) [(1,i+3),(-1,j+3)] = 0 := by
  simp only [qev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,add_zero]
  rw [rawTable_entry s table i c hi,rawTable_entry s table j d hj,
    hc.value_eq s,hd.value_eq s]
  exact marked_torque s k (marks s ks)

noncomputable def markedPhase (f g : Int × ℂ) : ℝ :=
  (s.rho (g.1-f.1)*(starRingEnd ℂ f.2*g.2)).re

lemma markedPhase_psd : Far.PSDk (markedPhase s) := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply Far.psdk_of_nonneg (P := V) (fun _ => (1:ℝ)/(Fintype.card V:ℝ))
    (fun f u => s.e f.1 u*f.2) (fun _ => by positivity)
  intro f g
  rw [Far.St.re_sum_real]
  unfold markedPhase
  congr 1
  have he (u : V) : starRingEnd ℂ (s.e f.1 u*f.2)*(s.e g.1 u*g.2) =
      s.e (g.1-f.1) u*(starRingEnd ℂ f.2*g.2) := by
    rw [map_mul,← Far.St.conj_mul_e]
    ring
  simp only [he]
  unfold Far.St.rho Far.St.nn
  push_cast
  rw [← Finset.mul_sum,← Finset.sum_mul]
  ring


lemma raw_localizer_lower (e : RawExpr) (k : Int) (a : ℝ)
    (he : 0 ≤ rawExprValue s e) (ha : a ≤ invariant s k) :
    0 ≤ rawExprValue s (localizeExpr k e)-a*rawExprValue s e := by
  rw [localizeExpr_value]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) he]

lemma raw_localizer_upper (e : RawExpr) (k : Int) (b : ℝ)
    (he : 0 ≤ rawExprValue s e) (hb : invariant s k ≤ b) :
    0 ≤ b*rawExprValue s e-rawExprValue s (localizeExpr k e) := by
  rw [localizeExpr_value]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) he]

/-- Edge and complement E/C scalar rows are singleton capacity Grams. -/
lemma capacityScalar_nonneg (B : V → V → ℝ)
    (hB : ∀ u v, B u v = B v u) (h0 : ∀ u v, 0 ≤ B u v)
    (a : Int) (par : ℝ) (hp : par^2 = 1) :
    0 ≤ (s.NB B 0 0).re+par*(s.NB B a (-a)).re := by
  have h := _root_.LeanFar.psd_diagonal (markedCapacity_psd s B hB h0 par (by simpa [pow_two] using hp))
    ((0,a,(1:ℂ)) : Int × Int × ℂ)
  simpa [markedCapacity] using h

lemma hessianScalar_nonneg (a : Int) :
    0 ≤ (s.N (-1) 1).re -
      ((s.N (-(a-1)) (a-1)).re+(s.N (-(a+1)) (a+1)).re)/2 := by
  have h := _root_.LeanFar.psd_diagonal (markedHessian_psd s) ((a,(1:ℂ)):Int × ℂ)
  simp only [markedHessian,sub_self,zero_add,zero_sub,starRingEnd_apply,map_one,
    mul_one,one_mul,Complex.sub_re,Complex.add_re] at h
  rw [s.N_symm 1 (-1)] at h
  have h1 : -a+1 = -(a-1) := by ring
  have h2 : -a-1 = -(a+1) := by ring
  rw [h1,h2] at h
  linarith only [h]

#print axioms capacityScalar_nonneg
#print axioms hessianScalar_nonneg
#print axioms raw_table_torque
#print axioms markedPhase_psd
end Kuramoto.Mu0.LeanFar
