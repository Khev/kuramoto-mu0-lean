import Kuramoto.Near.Opposite
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
namespace Frame
variable (F : Frame s)
lemma inc_bound (hm : ∀ j, F.X j ≤ F.M) :
    pairAvg (fun u w => inc (F.J u) (F.J w) (F.a u) (F.a w)) ≤
    F.M*F.M+F.Y*(1-F.M-F.Y)+22/5*F.M*F.Z := by
  let N := fun u => adj (F.J u)
  let ZN := avg (fun u => N u*(F.a u).q)
  have hn : avg N ≤ 2*F.M := by
    have he (u) : N u = I 1 (F.J u)+I 3 (F.J u) := by
      unfold N; generalize F.J u = t
      fin_cases t <;> norm_num [adj,I]
    have hh : avg N = F.X 1 + F.X 3 := by
      unfold X; rw [← avg_add]; exact congrArg avg (funext he)
    rw [hh]; linarith [hm 1,hm 3]
  have hz : F.Q 0 + ZN ≤ F.Z := by
    unfold Q ZN Z
    rw [← avg_add]
    apply avg_mono; intro u
    rw [← add_mul]
    apply mul_le_of_le_one_left (F.a u).qp
    unfold N adj; have h : 0 ≤ I 2 (F.J u) := by unfold I; split <;> norm_num
    linarith
  have e : pairAvg (fun u w => inc (F.J u) (F.J w) (F.a u) (F.a w)) =
      F.M*F.M+F.Y*avg N+11/5*(F.Q 0*avg N+F.M*ZN) := by
    unfold inc
    rw [pairAvg_add,pairAvg_add,pairAvg_mul,pairAvg_add,
      product (fun u => I 0 (F.J u)) (fun u => I 0 (F.J u)),
      product (fun u => I 2 (F.J u)) N, product (fun u => I 0 (F.J u)*(F.a u).q) N,
      product (fun u => I 0 (F.J u)) (fun u => N u*(F.a u).q)]
    rfl
  rw [e]
  have hp : 0 ≤ F.M := F.Xp 0
  have h : avg N = 1-F.M-F.Y := F.adj_avg
  rw [← h]
  linarith only [mul_le_mul_of_nonneg_left hn (F.Qp 0),
    mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_left (F.Qle 0) hp]

lemma heavy_cut (hd : DegreeGE s m) (hm : ∀ j, F.X j ≤ F.M) :
    F.M*(m-F.M) ≤ F.Y*(1-F.M-F.Y)+22/5*F.M*F.Z+F.O := by
  let B (u : V) := I 0 (F.J u)
  let T (u : V) := sign (F.J u)
  let U (_ : V) (_ : Fin 0) : ℝ := 0
  let R (u w : V) := inc (F.J u) (F.J w) (F.a u) (F.a w)
  have hb (u : V) : 0 ≤ B u := by unfold B I; split <;> norm_num
  have hk := kernel_lower s hd B T U hb
  have he : pairAvg (fun u w => s.A u w*kernel s B T U u w) ≤
      pairAvg (fun u w => R u w+R w u+2*(s.A u w*opp (F.J u) (F.J w))) := by
    apply pairAvg_mono; intro u w
    simp only [kernel,F.hs,Finset.sum_empty, univ_eq_empty, zero_mul,add_zero]
    exact incident_bound _ _ _ _ _ (s.nonneg u w) (s.le_one u w)
  rw [pairAvg_add,flip,pairAvg_mul] at he
  have ht : 2*m*F.M ≤ 2*pairAvg R+2*F.O := hk.trans he
  have hi : pairAvg R ≤ F.M*F.M+F.Y*(1-F.M-F.Y)+22/5*F.M*F.Z := F.inc_bound hm
  linarith only [ht,hi]

lemma upper (hd : DegreeGE s m) (hm : ∀ j, F.X j ≤ F.M)
    (hz : F.Z ≤ (53/500)^2) (hr : ‖orderParam s.θ 1‖ ≤ 1-m) : F.M ≤ 37/100 := by
  have ho := F.opp_bound hd hm
  have hdg := F.opp_degree hd
  have hp := F.proj_bound hr
  have hi := F.heavy_cut hd hm
  have hn : 0 ≤ F.M := F.Xp 0
  have hL := F.Lle hz
  have hO : F.O ≤ 32/1000*F.M + 49/10000 := by
    linarith only [ho,hL,hn,mul_le_mul_of_nonneg_left hz (add_nonneg hn F.Lp)]
  have hI : F.M*(m-F.M) ≤ F.Y*(1-F.M-F.Y)+82/1000*F.M + 49/10000 := by
    linarith only [hi,hO,hn,mul_le_mul_of_nonneg_left hz hn]
  unfold m at hdg hI hp
  by_contra! hlo
  rcases le_total F.M (48/100) with he | he
  · have hy : F.Y ≤ 134/1000 := by
      by_contra! h
      nlinarith only [hdg,hO,hlo,h,mul_pos (sub_pos.mpr h) (sub_pos.mpr hlo)]
    have hy' := mul_le_mul_of_nonneg_right hy (show 0 ≤ 8/10-F.M by linarith)
    nlinarith only [hI,hy',sq_nonneg (F.Y-1/10),
      mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr he)]
  · have hy : F.Y ≤ 59/1000 := by
      by_contra! h
      nlinarith only [hdg,hO,he,h,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr he)]
    have hx : F.M ≤ 55/100 := by linarith only [hp,hL,hz,hy]
    have hy' := mul_le_mul_of_nonneg_right hy (show 0 ≤ 1-F.M by linarith)
    nlinarith only [hI,hy',sq_nonneg F.Y, he,hx,
      mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx)]
end Frame

theorem mass_bound (hd : DegreeGE s m) (P : FullSheets s.θ)
    (hp : 0 < P.width) (hh : P.width ≤ 53/500) (j : Fin 4) : P.X j ≤ 37/100 := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image P.X univ_nonempty
  have hm (k) : (frame P i).X k ≤ (frame P i).M := by
    rw [Frame.M,mass,mass,zero_add]; exact hi _ (mem_univ _)
  have hz : (frame P i).Z ≤ (53/500)^2 := by
    rw [z_eq,← P.width_sq]; exact pow_le_pow_left₀ hp.le hh 2
  have he := (frame P i).upper hd hm hz (r1 P hd hp)
  rw [Frame.M,mass,zero_add] at he
  exact (hi j (mem_univ _)).trans he

theorem width : Width := by
  intro V _ _ s hd O hl hh j
  exact mass_bound hd O.sheets (by linarith) hh _
end
end Kuramoto.Near.Bounds
