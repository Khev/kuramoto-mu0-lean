import Kuramoto.Near.Loss

namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
  {P : FullSheets s.θ} {O : OrderedSheets s.θ} {i : Fin 4}

omit [Nonempty V] in
lemma opp_same (P : FullSheets s.θ) (i j : Fin 4) : (frame P i).O = (frame P j).O := by
  simp only [Frame.O,frame,opp,sub_sub_sub_cancel_right]

lemma oppositeCap (hd : DegreeGE s m) (hm : ∀ j, P.X j ≤ P.X i)
    {H : ℝ} (hh : 0 < H) (hz : P.width ≤ H) :
    (frame P i).O ≤ 284/100*(P.X i + 142/100*H)*H^2 := by
  let F := frame P i
  have hf : F.M = P.X i := by unfold F Frame.M; rw [mass,zero_add]
  have hu (j) : F.X j ≤ F.M := by rw [hf]; unfold F; rw [mass]; exact hm _
  have he : F.Z ≤ H^2 := by
    unfold F; rw [z_eq,← P.width_sq]; exact pow_le_pow_left₀ P.width_nonneg hz 2
  have hs := F.abs_bound hh he
  have hn : 0 ≤ P.X i := P.X_nonneg i
  apply (F.opp_bound hd hu).trans
  apply mul_le_mul _ he F.Zp (by positivity)
  rw [hf]; gcongr

structure Necessary (O : OrderedSheets s.θ) (i : Fin 4) (H : ℝ) : Prop where
  opp : 2*O.X (i+2)*(O.X i+m-1) ≤ (284/100)*(O.X i + 142/100*H)*H^2
  cut : ∀ j k, O.X j*(m-O.X j) ≤
    2*O.X k*O.X (k+1)+(614/100*O.X i+566/100*H)*H^2
  small : H ≤ 101/10000 → ∀ j k, O.X j*(m-O.X j) ≤
    2*O.X k*O.X (k+1)+(5529/1000*O.X i+4*H)*H^2

theorem necessary (hd : DegreeGE s m) (hm : ∀ j, O.X j ≤ O.X i)
    {H : ℝ} (hh : 0 < H) (hz : O.sheets.width ≤ H) : Necessary O i H := by
  let e := axes O.base O.reflect
  let P := O.sheets
  let M := O.X i
  have hM : 1/4 ≤ M := quarter O hm
  have hM0 : 0 ≤ M := by linarith
  have hu (j) : P.X j ≤ P.X (e i) := by
    obtain ⟨k,rfl⟩ := e.surjective j
    exact hm k
  have ho := oppositeCap hd hu hh hz
  have he : e (i+2) = 2 + e i := by
    have h2 : (2:Fin 4) = -2 := by decide
    unfold e axes; simp only [Equiv.coe_fn_mk]; split
    · rw [sub_add_eq_sub_sub, sub_eq_add_neg _ (2:Fin 4), ← h2,add_comm]
    · abel
  have oppH : 2*O.X (i+2)*(M+m-1) ≤ (284/100)*(M + 142/100*H)*H^2 := by
    have ho' := ((frame P (e i)).opp_degree hd).trans ho
    rw [Frame.Y,Frame.M,mass,mass,zero_add,← he] at ho'
    exact ho'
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
  have hZ : P.z ≤ H^2 := by rw [← P.width_sq]; exact pow_le_pow_left₀ P.width_nonneg hz 2
  change (frame P (e i)).O ≤ 284/100*(M+142/100*H)*H^2 at ho
  refine ⟨oppH,?_,?_⟩
  · intro j k
    obtain ⟨r,hr⟩ := core j k
    have h := (frame P (e j)).cut_middle hd (sharp P _) (hub j) r
    rw [hmass,opp_same P (e j) (e i),z_eq,mul_assoc 2,hr] at h
    change _ ≤ _ + (614/100*M+566/100*H)*H^2
    linarith only [h,ho,mul_le_mul_of_nonneg_left hZ hM0,pow_pos hh 3]
  · intro hH j k
    obtain ⟨r,hr⟩ := core j k
    have h := (frame P (e j)).cut_small hd (sharp P _) (hub j) r
    rw [hmass,opp_same P (e j) (e i),z_eq,mul_assoc 2,hr] at h
    have he1 : (268/100*M+7*P.z)*P.z ≤ (268/100*M+7*H^2)*H^2 :=
      mul_le_mul (by linarith only [hZ]) hZ P.z_nonneg (by positivity)
    have he2 : 7*H^2+284/100*(142/100*H)-4*H ≤ 9/1000*M := by
      nlinarith only [hM,pow_le_pow_left₀ hh.le hH 2,hH]
    change _ ≤ _ + (5529/1000*M+4*H)*H^2
    linarith only [h,ho,he1,mul_le_mul_of_nonneg_right he2 (sq_nonneg H)]

lemma prod_min {M : ℝ} (ha : 1/4 ≤ M) (hb : M ≤ 37/100) : 1107/10000 ≤ M*(m-M) := by
  unfold m; nlinarith only [ha,hb,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem lower_mass (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.width) (hz : O.sheets.width ≤ 53/500) (k : Fin 4) :
    99/1000 < O.X k := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image O.X univ_nonempty
  have hm := fun i => hj i (mem_univ _)
  have ht : O.X j ≤ 37/100 := mass_bound hd _ hp hz _
  have h := (necessary hd hm (by norm_num : (0:ℝ)<53/500) hz).cut j k
  linarith only [prod_min (quarter O hm) ht,h,ht,
    mul_le_mul_of_nonneg_left ((hm (k+1)).trans ht) (O.mass_nonneg k)]
end
end Kuramoto.Near.Bounds
