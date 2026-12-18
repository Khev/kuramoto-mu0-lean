import Kuramoto.Near.Width
/-! PROVED. A sheet torque multiplier transfers the two incident
    cosine terms to either copy of any one adjacent cut. -/
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section

def tau (r j : Fin 4) : ℝ :=
  if j=0 then 0 else if j.val ≤ r.val then 1 else -1
def base (r j k : Fin 4) := I 0 j*I 0 k + 2*(I r j*I (r+1) k)
def lost (j k : Fin 4) (a b : Arc) := I 0 j*adj k*(1-a.C b)

set_option maxHeartbeats 1800000 in
lemma transfer (r j k : Fin 4) (a b : Arc) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*(I 0 j+I 0 k+(tau r j-tau r k)*ds j k a b) ≤
      base r j k + base r k j + p*(lost j k a b+lost k j b a) + 2*(p*opp j k) := by
  have hl := mul_le_mul_of_nonneg_left (a.Sl b) hp
  have hr := mul_le_mul_of_nonneg_left (a.Su b) hp
  have ht := mul_le_mul_of_nonneg_left (a.Cu b) hp
  unfold lost
  rw [show b.C a = a.C b by unfold Arc.C; ring]
  fin_cases j <;> fin_cases k <;> fin_cases r <;> unfold ds base opp tau adj <;>
    simp only [Fin.sub_def,Fin.add_def] <;> norm_num [I,turn] <;> linarith only [hp,hu,hl,hr,ht]

variable {V : Type} [Fintype V] {s : Far.St V}
namespace Frame
variable (F : Frame s)

def loss := pairAvg (fun u v => s.A u v*lost (F.J u) (F.J v) (F.a u) (F.a v))
lemma transfer_bound (hd : DegreeGE s m) (r : Fin 4) :
    F.M*(m-F.M) ≤ 2*F.X r*F.X (r+1)+F.loss+F.O := by
  let B (u : V) := I 0 (F.J u)
  let T (u : V) := tau r (F.J u)
  let U (_ : V) (_ : Fin 0) : ℝ := 0
  let G (u w : V) := lost (F.J u) (F.J w) (F.a u) (F.a w)
  let R (u w : V) := base r (F.J u) (F.J w)
  have hk := kernel_lower s hd B T U (fun u => by unfold B I; split <;> norm_num)
  have he : pairAvg (fun u w => s.A u w*kernel s B T U u w) ≤
      pairAvg (fun u w => R u w+R w u+(s.A u w*G u w+s.A w u*G w u)+2*(s.A u w*opp (F.J u) (F.J w))) := by
    apply pairAvg_mono; intro u w
    simp only [kernel,F.hs,sum_empty, univ_eq_empty, zero_mul,add_zero]
    rw [s.symm w u,← mul_add]
    exact transfer r _ _ _ _ _ (s.nonneg u w) (s.le_one u w)
  rw [pairAvg_add,pairAvg_add,flip R,flip (fun u w => s.A u w*G u w),pairAvg_mul] at he
  have hr : pairAvg R = F.M*F.M+2*(F.X r*F.X (r+1)) := by
    unfold R base
    rw [pairAvg_add,pairAvg_mul,product B B,
      product (fun u => I r (F.J u)) (fun w => I (r+1) (F.J w))]
    rfl
  rw [hr] at he
  have ht : 2*m*F.M ≤ 2*(F.M*F.M+2*(F.X r*F.X (r+1)))+2*F.loss+2*F.O := hk.trans he
  linarith

lemma loss_calc {M a b d : ℝ} (hm : ∀ j, F.X j ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : ∀ u v, 1-(F.a u).C (F.a v) ≤
      a*(F.a u).q+b*(F.a v).q+d*((F.a u).q*(F.a v).q)) :
    F.loss ≤ 2*a*M*F.Q 0 + b*M*(F.Z-F.Q 0) + d*F.Z*F.Q 0 := by
  let B (u : V) := I 0 (F.J u)
  let N (u : V) := adj (F.J u)
  let q (u : V) := (F.a u).q
  let U (u : V) := B u*q u
  let W (u : V) := N u*q u
  have hB (u) : 0 ≤ B u := by unfold B I; split <;> norm_num
  have hN (u) : 0 ≤ N u := (adj_bounds _).1
  have hq (u) : 0 ≤ q u := (F.a u).qp
  have hn : avg N ≤ 2*M := by
    have he (u) : N u = I 1 (F.J u)+I 3 (F.J u) := by
      unfold N; generalize F.J u = t
      fin_cases t <;> norm_num [adj,I]
    have hh : avg N = F.X 1 + F.X 3 := by
      unfold X; rw [← avg_add]; exact congrArg avg (funext he)
    rw [hh]; linarith [hm 1,hm 3]
  have hz : avg W ≤ F.Z-F.Q 0 := by
    rw [le_sub_iff_add_le]
    unfold Q W Z
    rw [← avg_add]
    apply avg_mono; intro u
    unfold q; rw [← add_mul]
    apply mul_le_of_le_one_left (F.a u).qp
    unfold N adj; have h' : 0 ≤ I 2 (F.J u) := by unfold I; split <;> norm_num
    linarith
  have he : F.loss ≤ pairAvg (fun u v =>
      a*(U u*N v)+b*(B u*W v)+d*(U u*q v)) := by
    apply pairAvg_mono; intro u v
    have hh : 0 ≤ B u*N v*(1-(F.a u).C (F.a v)) :=
      mul_nonneg (mul_nonneg (hB u) (hN v)) (sub_nonneg.mpr ((F.a u).Cu _))
    apply (mul_le_of_le_one_left hh (s.le_one u v)).trans
    apply (mul_le_mul_of_nonneg_left (h u v) (mul_nonneg (hB u) (hN v))).trans
    have e := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (hB u) hd) (mul_nonneg (hq u) (hq v))) (show N v ≤ 1 from (adj_bounds _).2)
    unfold U W; unfold q at *
    linarith only [e]
  rw [pairAvg_add,pairAvg_add,pairAvg_mul,pairAvg_mul,pairAvg_mul,product U N,product B W,
      product U q] at he
  have c : avg U = F.Q 0 := rfl
  have e : avg q = F.Z := rfl
  rw [c,e] at he
  have h1 := mul_le_mul_of_nonneg_left hn (mul_nonneg ha (F.Qp 0))
  have h2 := mul_le_mul (show avg B ≤ M from hm 0) hz
    (avg_nonneg fun u => mul_nonneg (hN u) (hq u)) ((F.Xp 0).trans (hm 0))
  linarith only [he,h1,mul_le_mul_of_nonneg_left h2 hb]
end Frame
end
end Kuramoto.Near.Bounds
