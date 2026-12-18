import Kuramoto.Middle.Charged
/-! PROVED. Complete the incident losses away from the opposite sheet.
This is the auxiliary opposite-budget row used by L31 and H25. -/
namespace Kuramoto.Middle.Auxiliary
open Kuramoto.Near Mu0 Bounds Finset
noncomputable section
set_option maxHeartbeats 1000000

lemma half_angle_loss (x y : ℝ) :
    1-(chartC x/chartD x*(chartC y/chartD y)+x/chartD x*(y/chartD y)) =
      (x-y)^2/(2*chartD x*chartD y) := by
  have hx := (chartD_pos x).ne'
  have hy := (chartD_pos y).ne'
  field_simp
  unfold chartC chartD
  ring

lemma half_angle_bound (x y : ℝ) :
    1-(chartC x/chartD x*(chartC y/chartD y)+x/chartD x*(y/chartD y)) ≤ (x-y)^2/2 := by
  rw [half_angle_loss,div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (chartD_pos x)) (chartD_pos y)) (by norm_num : (0:ℝ)<2)]
  have hx : 1 ≤ chartD x := by unfold chartD; nlinarith only [sq_nonneg x]
  have hy : 1 ≤ chartD y := by unfold chartD; nlinarith only [sq_nonneg y]
  have h := mul_le_mul hx hy (by norm_num : (0:ℝ)≤1) (chartD_pos x).le
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (sub_nonneg.mpr h)]

variable {V : Type} [Fintype V] [Nonempty V]
lemma weighted_square (w x : V → ℝ) :
    pairAvg (fun u v => w u*w v*(x u-x v)^2) =
      2*avg w*avg (fun u => w u*x u^2)-2*(avg (fun u => w u*x u))^2 := by
  have he : (fun u v => w u*w v*(x u-x v)^2) = fun u v =>
      (w u*x u^2)*w v+w u*(w v*x v^2)-2*((w u*x u)*(w v*x v)) := by
    funext u v; ring
  rw [he,pair_sub,pairAvg_add,pairAvg_mul,product,product,product]
  ring

def weight (j : Fin 4) : ℝ := 1-I 2 j
lemma weight_nonneg (j : Fin 4) : 0 ≤ weight j := by
  unfold weight I; split <;> norm_num

variable {s : Far.St V} (F : Frame s)
def auxiliary (x : V → ℝ) :=
  (1/2)*(1-F.X 2)*avg (fun u => weight (F.J u)*x u^2)

lemma auxiliary_nonneg (x : V → ℝ) : 0 ≤ auxiliary F x := by
  have he : 1-F.X 2 = avg (fun u => weight (F.J u)) := by
    unfold weight Frame.X; rw [avg_sub,avg_const]
  rw [auxiliary,he]
  exact mul_nonneg (mul_nonneg (by norm_num) (avg_nonneg fun u => weight_nonneg _))
    (avg_nonneg fun u => mul_nonneg (weight_nonneg _) (sq_nonneg _))

lemma loss_bound (x : V → ℝ)
    (hx : ∀ u v, 1-(F.a u).C (F.a v) ≤ (x u-x v)^2/2) :
    F.loss ≤ auxiliary F x := by
  let G (u v : V) := s.A u v*lost (F.J u) (F.J v) (F.a u) (F.a v)
  have hp (u v : V) : G u v+G v u ≤
      (1/2)*(weight (F.J u)*weight (F.J v)*(x u-x v)^2) := by
    have hL := sub_nonneg.mpr ((F.a u).Cu (F.a v))
    have he : (F.a v).C (F.a u) = (F.a u).C (F.a v) := by unfold Arc.C; ring
    have hA := mul_le_of_le_one_left hL (s.le_one u v)
    have h := hx u v
    unfold G lost weight
    rw [s.symm v u,he]
    generalize F.J u = j; generalize F.J v = k
    fin_cases j <;> fin_cases k <;> norm_num [I,adj] <;>
      nlinarith only [hA,h,sq_nonneg (x u-x v)]
  have hb := pairAvg_mono hp
  rw [Bounds.flip,pairAvg_mul,weighted_square] at hb
  have he : avg (fun u => weight (F.J u)) = 1-F.X 2 := by
    unfold weight Frame.X; rw [avg_sub,avg_const]
  rw [he] at hb
  change 2*F.loss ≤ _ at hb
  unfold auxiliary
  nlinarith only [hb,sq_nonneg (avg fun u => weight (F.J u)*x u)]

lemma degree_bound (hd : DegreeGE s m) (r : Fin 4) (x : V → ℝ)
    (hx : ∀ u v, 1-(F.a u).C (F.a v) ≤ (x u-x v)^2/2) :
    Incident.deficit F r ≤ F.O+auxiliary F x := by
  have h1 := Incident.deficit_bound F hd r
  have h2 := loss_bound F x hx
  linarith only [h1,h2]

/-- The auxiliary row consumes one ordered opposite budget (two unordered). -/
lemma credit (hd : DegreeGE s m) (r : Fin 4) (a : ℝ) (x R : V → ℝ)
    (hx : ∀ u v, 1-(F.a u).C (F.a v) ≤ (x u-x v)^2/2)
    (hR : ∀ u, 0 ≤ R u) (hR1 : avg R ≤ 1) :
    avg (fun u => R u*Incident.tilted F r a) - auxiliary F x ≤ F.O := by
  rw [show (fun u => R u*Incident.tilted F r a) = fun u => Incident.tilted F r a*R u by funext u; ring,avg_mul]
  have h := degree_bound F hd r x hx
  by_cases hp : 0 ≤ Incident.tilted F r a
  · have ht := mul_le_of_le_one_right hp hR1
    unfold Incident.tilted at ht ⊢
    linarith only [ht,h,sq_nonneg a]
  · have ht := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (avg_nonneg hR)
    linarith only [ht,auxiliary_nonneg F x,Incident.opp_nonneg F]
end
end Kuramoto.Middle.Auxiliary
