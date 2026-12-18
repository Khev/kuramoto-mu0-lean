import Kuramoto.Middle.Budget
import Kuramoto.Middle.Tilt
/-! Actual ordered-frame auxiliary credit and the invariant opposite budget. -/
namespace Kuramoto.Middle.OrderedBudget
open Mu0 Kuramoto.Near Bounds Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

lemma opp_dihedral (b j k : Fin 4) (r : Bool) :
    opp (axes b r j) (axes b r k) = opp j k := by
  have h : axes b r k-axes b r j=2 ↔ k-j=2 := by
    cases r <;> fin_cases b <;> fin_cases j <;> fin_cases k <;> decide
  simp only [opp,h]

lemma opp_shift (i j k : Fin 4) : opp (j-i) (k-i) = opp j k := by
  have h : (k-i)-(j-i)=k-j := by abel
  simp only [opp,h]

def opposite (O : OrderedSheets s.θ) :=
  pairAvg (fun u v => s.A u v*opp (O.label u) (O.label v))

lemma frame_opposite (O : OrderedSheets s.θ) (i : Fin 4) :
    (frame O.sheets i).O = opposite O := by
  unfold Frame.O frame opposite
  congr 1; funext u v
  rw [opp_shift,← O.label_transport u,← O.label_transport v,opp_dihedral]

lemma opposite_nonneg (O : OrderedSheets s.θ) : 0 ≤ opposite O := by
  rw [← frame_opposite O 0]
  exact Incident.opp_nonneg _

def edge (O : OrderedSheets s.θ) (j : Fin 4) : Fin 4 :=
  if O.reflect then O.base-axes O.base O.reflect j
  else O.base+3-axes O.base O.reflect j

lemma edge_mass (O : OrderedSheets s.θ) (j : Fin 4) :
    (frame O.sheets (axes O.base O.reflect j)).X (edge O j)*
      (frame O.sheets (axes O.base O.reflect j)).X (edge O j+1) = O.X 0*O.X 3 := by
  have tags :
      edge O j+axes O.base O.reflect j = axes O.base O.reflect (if O.reflect then 0 else 3) ∧
      (edge O j+1)+axes O.base O.reflect j = axes O.base O.reflect (if O.reflect then 3 else 0) := by
    unfold edge
    generalize O.base=bb
    cases O.reflect <;> fin_cases bb <;> fin_cases j <;> decide
  rw [mass,mass,tags.1,tags.2]
  change O.X (if O.reflect then 0 else 3)*O.X (if O.reflect then 3 else 0)=_
  cases O.reflect <;> simp [mul_comm]

lemma deficit_eq (O : OrderedSheets s.θ) (j : Fin 4) :
    Incident.deficit (frame O.sheets (axes O.base O.reflect j)) (edge O j) =
      O.X j*(m-O.X j)-2*O.X 0*O.X 3 := by
  unfold Incident.deficit Frame.M
  rw [mass,zero_add]
  rw [mul_assoc (2:ℝ),edge_mass]
  rw [← mul_assoc]
  rfl

lemma tilted_eq (O : OrderedSheets s.θ) (j : Fin 4) (τ : ℝ) :
    Incident.tilted (frame O.sheets (axes O.base O.reflect j)) (edge O j)
      (O.X 3-O.X 0-τ) = massTilt j τ O.X := by
  rw [Incident.tilted,deficit_eq,massTilt_identity]

lemma chart_sq (O : OrderedSheets s.θ) (v : V) :
    chart (O.offset v)^2 = chart (O.sheets.u v)^2 := by
  cases hr : O.reflect <;> simp [OrderedSheets.offset,hr,chart,neg_div]

lemma raw25_eq (x : ℝ) : Heavy.raw25 x = x^2*(1-3*x^2/4)^2 := by
  unfold Heavy.raw25
  split_ifs <;>
    norm_num [Heavy.value,Heavy.localAt,Heavy.poly,Heavy.first0,Heavy.first1,
      Heavy.first2,Heavy.first3,Heavy.first4,sum_range_succ] <;> ring_nf <;> simp

def multiplier (x H : ℝ) := x^2*(1-3*x^2/4)^2/H^2

lemma field25 (O : OrderedSheets s.θ) (H : ℝ) (v : V) :
    Heavy.field O.sheets true v/H^2 = multiplier (chart (O.offset v)) H := by
  simp only [Heavy.field,Heavy.multiplier,if_true,raw25_eq,sq_abs,multiplier,chart_sq]

lemma auxiliary_eq (O : OrderedSheets s.θ) (j : Fin 4) :
    Auxiliary.auxiliary (frame O.sheets (axes O.base O.reflect j))
      (fun v => chart (O.sheets.u v)) =
    avg (fun v => (1/2)*(1-O.X (j+2))*
      (1-(if O.label v=j+2 then 1 else 0))*chart (O.offset v)^2) := by
  unfold Auxiliary.auxiliary
  rw [mass]
  have htag : 2+axes O.base O.reflect j = axes O.base O.reflect (j+2) := by
    cases hr : O.reflect <;> simp [axes,hr]
    · abel
    · have : (-(2:Fin 4))=2 := by decide
      simp [sub_add_eq_sub_sub,this]; abel
  rw [htag]
  have tag (v : V) :
      Auxiliary.weight ((frame O.sheets (axes O.base O.reflect j)).J v) =
      1-(if O.label v=j+2 then 1 else 0) := by
    have h : O.sheets.corner v-axes O.base O.reflect j=2 ↔ O.label v=j+2 := by
      rw [sub_eq_iff_eq_add,htag,← O.label_transport v]
      exact (axes O.base O.reflect).injective.eq_iff
    change 1-(if O.sheets.corner v-axes O.base O.reflect j=2 then 1 else 0)=_
    simp only [h]
  rw [← avg_mul]
  apply congrArg avg; funext v
  rw [tag,← chart_sq O v]
  unfold OrderedSheets.X
  ring

theorem auxiliary (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j : Fin 4)
    (τ H : ℝ) (hH : 0 < H) (hz : O.sheets.z ≤ H^2) :
    avg (fun v => multiplier (chart (O.offset v)) H*massTilt j τ O.X-
      (1/2)*(1-O.X (j+2))*(1-(if O.label v=j+2 then 1 else 0))*
        chart (O.offset v)^2) ≤ opposite O := by
  have h := Budget.auxiliary_h25 hd O.sheets (axes O.base O.reflect j)
    (edge O j) (O.X 3-O.X 0-τ) hH hz
  simp_rw [field25,tilted_eq,auxiliary_eq,frame_opposite] at h
  rwa [avg_sub]
end
end Kuramoto.Middle.OrderedBudget
