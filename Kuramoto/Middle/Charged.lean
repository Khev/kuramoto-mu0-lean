import Kuramoto.Middle.Integration
import Kuramoto.Near.Adjacent
/-! PROVED. Charged finite-law rows and incident-price credits.
All charges remain linked until their integrals have been evaluated. -/
namespace Kuramoto.Middle
open Kuramoto.Near Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V]

/-- The signed envelope yields its actual linked charge, for any sign of J. -/
theorem charged_row_bound {s : Far.St V} {Q : FullSheets s.θ} {i : Fin 4}
    {f : V → Atom} (hd : DegreeGE s m) (h : Represents Q i f)
    (hb : ∀ v, 0 ≤ (f v).r.b) (J : V → V → ℝ)
    (he : ∀ v u, 0 ≤ envelope (f v) (f u) ∧
      kern (f v) (f u)+J v u ≤ envelope (f v) (f u)) :
    avg (fun v => price Q i (f v)) +
      (1/2)*pairAvg (fun v u => s.A v u*J v u) ≤ 0 := by
  have hk := signed_kernel s hd (fun v => (f v).r.b) (fun v => (f v).r.t)
    (fun v (b : Fin 23) => (f v).r.v b) hb J
    (fun v u => envelope (f v) (f u)) (fun v u => (he v u).1)
    (fun v u => by rw [kernel_eq h v u]; exact (he v u).2)
  have er : pairAvg (fun v u => envelope (f v) (f u)) =
      2*(m*avg (fun v => (f v).r.b)-avg (fun v => price Q i (f v))) -
      pairAvg (fun a b => ∑ k ∈ range 12, (f a).r.u k*(f b).r.u k) := by
    unfold envelope
    rw [pair_sub,pairAvg_add,pairAvg_swap (fun v u => part (f v) (f u)),← two_mul]
    congr 2
    unfold pairAvg
    simp_rw [h.part_mean]
    rw [avg_sub,avg_mul]
  rw [er] at hk
  linarith only [hk,gram_nonneg f]

namespace Incident
open Bounds
variable {s : Far.St V} (F : Frame s)
def charge (ω d : ℝ) (u v : V) :=
  (ω+2*d)*opp (F.J u) (F.J v) +
    d*(lost (F.J u) (F.J v) (F.a u) (F.a v) +
      lost (F.J v) (F.J u) (F.a v) (F.a u))

lemma charge_mean (ω d : ℝ) :
    (1/2)*pairAvg (fun u v => s.A u v*charge F ω d u v) =
      (ω/2+d)*F.O+d*F.loss := by
  have hflip : pairAvg (fun u v => s.A u v*
      lost (F.J v) (F.J u) (F.a v) (F.a u)) = F.loss := by
    rw [← pairAvg_swap]
    simp only [Frame.loss,s.symm]
  have he : (fun u v => s.A u v*charge F ω d u v) =
      fun u v => (ω+2*d)*(s.A u v*opp (F.J u) (F.J v)) +
        d*((s.A u v*lost (F.J u) (F.J v) (F.a u) (F.a v)) +
          s.A u v*lost (F.J v) (F.J u) (F.a v) (F.a u)) := by
    funext u v; unfold charge; ring
  rw [he,pairAvg_add,pairAvg_mul,pairAvg_mul,pairAvg_add,hflip]
  change (1/2)*((ω+2*d)*F.O+d*(F.loss+F.loss)) = _
  ring

lemma opp_nonneg : 0 ≤ F.O := by
  apply avg_nonneg; intro u; apply avg_nonneg; intro v
  apply mul_nonneg (s.nonneg u v)
  unfold opp; split <;> norm_num
lemma loss_nonneg : 0 ≤ F.loss := by
  apply avg_nonneg; intro u; apply avg_nonneg; intro v
  apply mul_nonneg (s.nonneg u v)
  unfold lost I adj
  have hc := sub_nonneg.mpr ((F.a u).Cu (F.a v))
  generalize F.J u = j; generalize F.J v = k
  fin_cases j <;> fin_cases k <;> norm_num [I] <;> linarith only [hc]

def deficit (r : Fin 4) := F.M*(m-F.M)-2*F.X r*F.X (r+1)
def tilted (r : Fin 4) (a : ℝ) := deficit F r-a^2/2

lemma deficit_bound (hd : DegreeGE s m) (r : Fin 4) :
    deficit F r ≤ F.O+F.loss := by
  have h := F.transfer_bound hd r
  unfold deficit; linarith only [h]
lemma tilted_bound (hd : DegreeGE s m) (r : Fin 4) (a : ℝ) :
    tilted F r a ≤ F.O+F.loss := by
  have h := deficit_bound F hd r
  unfold tilted; linarith only [h,sq_nonneg a]

/-- An arbitrary nonnegative multiplier of mean at most one can receive the tilt.
This explicitly handles negative tilted deficits. -/
lemma credit (hd : DegreeGE s m) (r : Fin 4) (a : ℝ)
    (R : V → ℝ) (hR : ∀ u, 0 ≤ R u) (hR1 : avg R ≤ 1) :
    avg (fun u => R u*tilted F r a) ≤ F.O+F.loss := by
  rw [show (fun u => R u*tilted F r a) = fun u => tilted F r a*R u by funext u; ring,avg_mul]
  by_cases h : 0 ≤ tilted F r a
  · exact (mul_le_of_le_one_right h hR1).trans (tilted_bound F hd r a)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (avg_nonneg hR)).trans
      (add_nonneg (opp_nonneg F) (loss_nonneg F))

lemma with_credit (hd : DegreeGE s m) (r : Fin 4) (a ω d : ℝ)
    (hd0 : 0 ≤ d) (g R : V → ℝ) (hR : ∀ u, 0 ≤ R u) (hR1 : avg R ≤ 1)
    (hg : avg g+(ω/2+d)*F.O+d*F.loss ≤ 0) :
    avg (fun u => g u+d*(R u*tilted F r a)) ≤ -(ω/2)*F.O := by
  have h := mul_le_mul_of_nonneg_left (credit F hd r a R hR hR1) hd0
  rw [avg_add,avg_mul]
  linarith only [h,hg]
end Incident
end
end Kuramoto.Middle
