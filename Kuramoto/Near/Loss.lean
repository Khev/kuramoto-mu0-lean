import Kuramoto.Near.Adjacent
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
namespace Arc
variable {a b : Arc}
lemma crisp (ha : 1/2 ≤ a.c^2) : 1-a.c ≤ (1172/1000)*a.q := by
  have hc : 1 ≤ 1172/1000*(1+a.c)*a.c^2 := by
    have he := mul_le_mul (show 1+707/1000 ≤ 1+a.c by linarith [a.lo])
      ha (by norm_num) (by linarith [a.lo])
    linarith
  unfold q; rw [show a.s^2 = (1-a.c)*(1+a.c) by nlinarith [a.norm]]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr a.le1)]

lemma sec (ha : 1/2 ≤ a.c^2) : 1 ≤ (1+4*a.q)*a.c^2 := by
  have h : 1 ≤ 4*(a.c^2)^2 := by nlinarith
  unfold q
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a.s),a.norm]

lemma mid_loss (ha : 1/2 ≤ a.c^2) (hb : 1/2 ≤ b.c^2) :
    1-a.C b ≤ 165/100*a.q+33/10*b.q+0*(a.q*b.q) := by
  have ha' : a.s^2 ≤ 2*a.q := by
    unfold q; nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg a.s)]
  have hb' : b.s^2 ≤ 2*b.q := by
    unfold q; nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg b.s)]
  unfold C
  nlinarith only [a.qp,b.qp,crisp ha,crisp hb,ha',hb',sq_nonneg (47/100*a.s+b.s),
    mul_nonneg (sub_nonneg.mpr a.le1) (sub_nonneg.mpr b.le1)]

lemma low_loss (ha : 1/2 ≤ a.c^2) (hb : 1/2 ≤ b.c^2) :
    1-a.C b ≤ 134/100*a.q+268/100*b.q+7*(a.q*b.q) := by
  have h : -(a.s*b.s) ≤ (1/6)*a.q*(1+4*b.q)+(3/2)*b.q*(1+4*a.q) := by
    have hh := sq_nonneg (a.s*a.c^2+3*b.s*b.c^2)
    have h1 := mul_le_mul_of_nonneg_left (sec hb) a.qp
    have h2 := mul_le_mul_of_nonneg_left (sec ha) b.qp
    apply le_of_mul_le_mul_right _ (show 0 < a.c^2*b.c^2 from mul_pos (by linarith) (by linarith))
    unfold q at *
    linarith only [hh,mul_le_mul_of_nonneg_left h1 (sq_nonneg a.c),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg b.c)]
  unfold C
  linarith only [h,crisp ha,crisp hb,a.qp,b.qp,mul_nonneg a.qp b.qp,
    mul_nonneg (sub_nonneg.mpr a.le1) (sub_nonneg.mpr b.le1)]
end Arc

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
namespace Frame
variable (F : Frame s)
def Sharp := ∀ u, 1/2 ≤ (F.a u).c^2

lemma abs_bound {H : ℝ} (hh : 0 < H) (hz : F.Z ≤ H^2) : F.L ≤ 142/100*H := by
  let c := 142/100*H
  have h : avg (fun u => 2*c*|(F.a u).s|) ≤
      avg (fun u => 201/100*(F.a u).q + c^2) := by
    apply avg_mono; intro u
    nlinarith only [(F.a u).s2,sq_abs (F.a u).s,sq_nonneg (|(F.a u).s|-c)]
  rw [avg_add,avg_mul,avg_mul,avg_const] at h
  unfold L; unfold Z at hz
  apply le_of_mul_le_mul_left _ (show 0 < 2*c by unfold c; positivity)
  unfold c at *
  linarith only [h,hz,sq_nonneg H]

omit [Nonempty V] in
lemma cut_middle (hd : DegreeGE s m) (hs : F.Sharp)
    {M : ℝ} (hm : ∀ j, F.X j ≤ M) (r : Fin 4) :
    F.M*(m-F.M) ≤ 2*F.X r*F.X (r+1)+33/10*M*F.Z+F.O := by
  have he := F.loss_calc hm (a:=165/100) (b:=33/10) (d:=0)
    (by norm_num) (by norm_num) (by norm_num) (fun u v => Arc.mid_loss (hs u) (hs v))
  linarith only [he,F.transfer_bound hd r]

omit [Nonempty V] in
lemma cut_small (hd : DegreeGE s m) (hs : F.Sharp)
    {M : ℝ} (hm : ∀ j, F.X j ≤ M) (r : Fin 4) :
    F.M*(m-F.M) ≤ 2*F.X r*F.X (r+1)+(268/100*M+7*F.Z)*F.Z+F.O := by
  have he := F.loss_calc hm (a:=134/100) (b:=268/100) (d:=7)
    (by norm_num) (by norm_num) (by norm_num) (fun u v => Arc.low_loss (hs u) (hs v))
  linarith only [he,F.transfer_bound hd r,mul_le_mul_of_nonneg_left (F.Qle 0) F.Zp]

end Frame
omit [Nonempty V] in
lemma sharp (P : FullSheets s.θ) (i : Fin 4) : (frame P i).Sharp := by
  intro u
  change 1/2 ≤ Real.cos (P.u u)^2
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) (P.abs_u u)
  rw [Real.cos_abs,Real.cos_pi_div_four] at hc
  nlinarith only [pow_le_pow_left₀ (by positivity) hc 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
end
end Kuramoto.Near.Bounds
