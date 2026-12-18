import Kuramoto.Near.Frame
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {s : Far.St V}
lemma product (f g : V → ℝ) : pairAvg (fun u v => f u*g v) = avg f * avg g := by
  rw [pairAvg_eq]
  simp only [← mul_sum,← sum_mul,avg]
  ring
lemma flip (f : V → V → ℝ) : pairAvg (fun u v => f u v + f v u) = 2*pairAvg f := by
  rw [pairAvg_add,pairAvg_swap, two_mul]
lemma from_test {K R : V → V → ℝ} (h : ∀ u v, K u v ≤ R u v) :
    pairAvg K ≤ pairAvg R := pairAvg_mono h
namespace Frame
variable (F : Frame s)

lemma pp (hm : ∀ j, F.X j ≤ F.M) : pairAvg F.price ≤ F.M*F.Z := by
  have he : pairAvg F.price = avg (fun u => F.X (F.J u)*(F.a u).q) := by
    unfold price pairAvg X
    congr 1; funext u; unfold avg; rw [← sum_mul]; ring
  rw [he, Z,← avg_mul]
  apply avg_mono; intro u
  exact mul_le_mul_of_nonneg_right (hm _) (F.a u).qp

lemma square_nonneg : 0 ≤ pairAvg (fun u v =>
    I (F.J u) (F.J v)*(F.a u).s*(F.a v).s) := by
  let U (j : Fin 4) (u : V) := I j (F.J u)*(F.a u).s
  have he (u v : V) : I (F.J u) (F.J v)*(F.a u).s*(F.a v).s = ∑ j, U j u*U j v := by
    simp [U,I,ite_mul]
    simp only [eq_comm]
  simp_rw [he]
  rw [pairAvg_sum (fun j u v => U j u*U j v)]
  simp_rw [product]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma opp_bound (hd : DegreeGE s m) (hm : ∀ j, F.X j ≤ F.M) :
    F.O ≤ (284/100)*(F.M+F.L)*F.Z := by
  let K := kernel s (fun _ => 0) (fun u => (F.a u).T) (fun u => v (F.J u))
  have hk : 0 ≤ pairAvg (fun u w => s.A u w * K u w) := by
    have e := kernel_lower s hd (fun _ => 0) (fun u => (F.a u).T)
      (fun u => v (F.J u)) (fun _ => le_rfl)
    simpa only [avg, sum_const_zero,zero_div,mul_zero] using e
  let S (u w : V) := I (F.J u) (F.J w)*(F.a u).s*(F.a w).s
  have he (u w : V) : s.A u w*K u w + 2*(s.A u w*opp (F.J u) (F.J w)) ≤
       284/100*(F.price u w+F.price w u) - 2*S u w +
       284/100*(F.cross u w+F.cross w u) := by
    have h := tan_bound (F.J u) (F.J w) (F.a u) (F.a w) _ (s.nonneg u w) (s.le_one u w)
    simp only [K,kernel,zero_add,F.hs,F.hc,distance]
    apply h.trans_eq
    unfold tanR price cross S
    rw [show I (F.J w) (F.J u) = I (F.J u) (F.J w) by simp [I,eq_comm]]
    ring
  have g := from_test he
  rw [pairAvg_add,pairAvg_mul,pairAvg_add,pair_sub,pairAvg_mul,flip,pairAvg_mul,
    pairAvg_mul,flip] at g
  have hs : 0 ≤ pairAvg S := F.square_nonneg
  have hc : pairAvg F.cross = F.Z*F.L := product _ _
  unfold O
  rw [hc] at g
  linarith only [g,hs,hk,F.pp hm]

variable [Nonempty V]
lemma opp_degree (hd : DegreeGE s m) : 2*F.Y*(F.M+m-1) ≤ F.O := by
  let B (u : V) := I 2 (F.J u)
  let R (u w : V) := B u*(1-I 0 (F.J w))
  have hb (u : V) : 0 ≤ B u := by unfold B I; split <;> norm_num
  have hc : 2*m*avg B ≤ pairAvg (fun u w => s.A u w*(B u+B w)) := by
    rw [degree_pair, mul_assoc, ← avg_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply avg_mono; intro u
    rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (hd u) (hb u)
  have he : pairAvg (fun u w => s.A u w*(B u+B w)) ≤
      pairAvg (fun u w => R u w + R w u + s.A u w*opp (F.J u) (F.J w)) :=
    pairAvg_mono fun u w => opposite_bound _ _ _ (s.nonneg u w) (s.le_one u w)
  have hr : pairAvg R = F.Y*(1-F.M) := by
    unfold R; rw [product B (fun w => 1-I 0 (F.J w)), avg_sub, avg_const]; rfl
  rw [pairAvg_add,flip,hr] at he
  change 2*m*F.Y ≤ _ at hc
  unfold O; linarith only [hc,he]

omit [Nonempty V] in
lemma proj_bound (hr : ‖orderParam s.θ 1‖ ≤ 1-m) :
    F.M-F.Y-118/100*F.Z-F.L ≤ 1-m := by
  have h := avg_mono (fun u => project (F.J u) (F.a u))
  simp_rw [← F.proj] at h
  rw [avg_sub,avg_sub,avg_sub,avg_mul] at h
  apply h.trans
  have he := P2.Caps.order_re (fun u => s.θ u-F.axis) 1
  simp only [Int.cast_one,one_mul,P2.Caps.avg_uniform] at he
  unfold avg; rw [← he]
  exact (Complex.re_le_norm _).trans ((P2.Caps.norm_shift_order _ _ _).le.trans hr)
end Frame
end
end Kuramoto.Near.Bounds
