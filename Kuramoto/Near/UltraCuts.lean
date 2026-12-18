import Kuramoto.Near.Ultra
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {s : Far.St V}
namespace Frame
variable (F : Frame s)
lemma transfer_at {μ : ℝ} (hd : DegreeGE s μ) (r : Fin 4) :
    F.M*(μ-F.M) ≤ 2*F.X r*F.X (r+1)+F.loss+F.O := by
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
  have ht : 2*μ*F.M ≤ 2*(F.M*F.M+2*(F.X r*F.X (r+1)))+2*F.loss+2*F.O := hk.trans he
  linarith
lemma cut_at {μ : ℝ} (hd : DegreeGE s μ) (hs : F.Sharp)
    {M : ℝ} (hm : ∀ j, F.X j ≤ M) (r : Fin 4) :
    F.M*(μ-F.M) ≤ 2*F.X r*F.X (r+1)+(268/100*M+7*F.Z)*F.Z+F.O := by
  have he := F.loss_calc hm (a:=134/100) (b:=268/100) (d:=7)
    (by norm_num) (by norm_num) (by norm_num) (fun u v => Arc.low_loss (hs u) (hs v))
  linarith only [he,F.transfer_at hd r,mul_le_mul_of_nonneg_left (F.Qle 0) F.Zp]

end Frame
variable [Nonempty V] {O : OrderedSheets s.θ} {i : Fin 4}
lemma cut_mu (hd : DegreeGE s mu0) (hm : ∀ j, O.X j ≤ O.X i)
    (hp : 0 < O.sheets.radianSq) (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2)
    (j k : Fin 4) :
    O.X j*(mu0-O.X j) ≤ 2*O.X k*O.X (k+1) + (552/100*O.X i+1/1000)*O.sheets.radianSq := by
  let e := axes O.base O.reflect
  let P := O.sheets
  let M := O.X i
  have hM : 1/4 ≤ M := quarter O hm
  have hM0 : 0 ≤ M := by linarith
  have hu (j) : P.X j ≤ P.X (e i) := by
    obtain ⟨k,rfl⟩ := e.surjective j
    exact hm k
  have hdeg : DegreeGE s m := fun v => packet_floor_lt_mu0.le.trans (hd v)
  have hZ : P.z ≤ P.radianSq := P.radianSq_bounds.1
  have hW : 0 < P.width := by
    apply Real.sqrt_pos_of_pos
    by_contra! h
    have := P.radianSq_bounds.2
    exact (not_le.mpr hp) (this.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hw : P.width ≤ 1/500000 := by nlinarith [P.width_sq]
  have ho := oppositeCap hdeg hu hW (le_refl _)
  have core (j k : Fin 4) : ∃ r, (frame P (e j)).X r*(frame P (e j)).X (r+1) =
      O.X k*O.X (k+1) := by
    cases ht : O.reflect
    · refine ⟨e k-e j,?_⟩
      rw [mass,mass,sub_add_cancel,show e k-e j+1+e j = e (k+1) by
        unfold e; simp [axes,ht]; abel]
      rfl
    · refine ⟨e (k+1)-e j,?_⟩
      rw [mass,mass,sub_add_cancel,show e (k+1)-e j+1+e j = e k by
        unfold e; simp [axes,ht]; abel,mul_comm]
      rfl
  have hmass (j) : (frame P (e j)).M = O.X j := by rw [Frame.M,mass,zero_add]; rfl
  have hub (j k) : (frame P (e j)).X k ≤ M := by rw [mass]; exact hu _
  obtain ⟨r,hr⟩ := core j k
  have h := (frame P (e j)).cut_at hd (sharp P _) (hub j) r
  rw [hmass,opp_same P (e j) (e i),z_eq,mul_assoc 2,hr] at h
  change (frame P (e i)).O ≤ 284/100*(M+142/100*P.width)*P.width^2 at ho
  rw [P.width_sq] at ho
  have h1 : (268/100*M+7*P.z+284/100*(M+142/100*P.width))*P.z ≤
      (552/100*M+1/1000)*P.radianSq :=
    mul_le_mul (by linarith only [hw,hh,hZ]) hZ P.z_nonneg (by positivity)
  change O.X j*(mu0-O.X j) ≤ _ + (552/100*M+1/1000)*P.radianSq
  linarith only [h1,h,ho]
end
end Kuramoto.Near.Bounds

namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

def gap (O : OrderedSheets s.θ) (j k : Fin 4) := O.X k*O.X (k+1)-O.X j*(mu0-O.X j)/2
structure Input (O : OrderedSheets s.θ) : Prop where
  lower : ∀ i, 19/100 < O.X i
  upper : ∀ i, O.X i ≤ 30805/100000
  cut : ∀ j k, -(1/10^6) < gap O j k
  sharp : ∀ j k, -(9/10)*O.sheets.radianSq ≤ gap O j k

theorem input (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.radianSq) (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2) : Input O := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image O.X univ_nonempty
  have hm (j) := hi j (mem_univ _)
  have hdeg : DegreeGE s m := fun v => packet_floor_lt_mu0.le.trans (hd v)
  have hW : 0 < O.sheets.width := by
    apply Real.sqrt_pos_of_pos
    by_contra! h
    exact (not_le.mpr hp) (O.sheets.radianSq_bounds.2.trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hz := O.sheets.radianSq_bounds.1
  have hH : O.sheets.width ≤ 101/10000 := by nlinarith [O.sheets.width_sq]
  have hs := Bounds.small hdeg hm hW hH
  have hcut (j k) : -(9/10)*O.sheets.radianSq ≤ gap O j k := by
    unfold gap
    have e := Bounds.cut_mu hd hm hp hh j k
    linarith only [e,hp,mul_le_mul_of_nonneg_right hs.top hp.le]
  exact ⟨hs.bottom,fun j => (hm j).trans hs.top,fun j k => by linarith only [hcut j k,hh],hcut⟩
end
end Kuramoto.Near.Ultra
