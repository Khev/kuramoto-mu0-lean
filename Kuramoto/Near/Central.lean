import Kuramoto.Near.Raw
namespace Kuramoto.Near.Central
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} {s : Far.St V}
def X (P : FullSheets θ) (i : V) := |chart (P.u i)|
def S (P : FullSheets θ) := avg fun i => (X P i)^2
def T (P : FullSheets θ) := avg fun i => (X P i)^3
def V4 (P : FullSheets θ) := avg fun i => (X P i)^4
def opp (s : Far.St V) (O : OrderedSheets s.θ) := (Bounds.frame O.sheets 0).O/2

omit [Nonempty V] in
lemma comparison (P : FullSheets θ) (i : V) :
    P.q i ≤ (X P i)^2 ∧ (X P i)^2 ≤ 11/4*P.q i ∧
    (X P i)^2-P.q i ≤ 3/2*(X P i)^4 := by
  let t := P.u i
  have ht := P.abs_u i
  have h1 := (chartD_pos (chart t))
  have h2 : 1 ≤ chartD (chart t) := by unfold chartD; nlinarith [sq_nonneg (chart t)]
  have h3 : chartD (chart t) ≤ 1172/1000 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (chart_bound ht).le 2
    rw [sq_abs] at h; unfold chartD t; linarith
  have h4 : chart t^2 = Real.sin t^2*chartD (chart t)^2 := by
    rw [chart_sin]; field_simp
  have h5 : (707/1000:ℝ)^2 ≤ Real.cos t^2 :=
    pow_le_pow_left₀ (by norm_num) (chart_cos_lower ht) 2
  have hq : P.q i = Real.sin t^2*Real.cos t^2 := P.q_eq i
  have he : (X P i)^2 = chart t^2 := sq_abs _
  refine ⟨?_,?_,?_⟩
  · rw [he,h4,hq]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [h2,Real.sin_sq_add_cos_sq t,sq_nonneg (Real.sin t)]
  · rw [he,h4,hq,mul_left_comm]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [h5,pow_le_pow_left₀ h1.le h3 2]
  · have hs : Real.sin t^2 ≤ chart t^2 := by
      calc
        _ ≤ Real.sin t^2 * chartD (chart t)^2 :=
          le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h2)
        _ = _ := h4.symm
    have ha : 1-Real.cos t^2 = Real.sin t^2 := by linarith [Real.sin_sq_add_cos_sq t]
    have hb : chartD (chart t)^2-1 ≤ (chart t^2/2)*chartD (chart t)^2 := by
      unfold chartD; nlinarith only [show 0 ≤ chart t^4 by positivity,show 0 ≤ chart t^6 by positivity]
    have hc : chart t^2-Real.sin t^2 ≤ chart t^4/2 := by
      linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (Real.sin t)),h4,
        congrArg (fun x => chart t^2*x) h4]
    rw [hq,he,show (X P i)^4 = (chart t)^4 by rw [show 4=2*2 by rfl,pow_mul,he,pow_mul]]
    linarith only [hc, mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.sin t)),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (chart t)),congrArg (fun x => Real.sin t^2*x) ha]

structure Moments (P : FullSheets θ) : Prop where
  low : P.z ≤ S P
  high : S P ≤ 11/4*P.z
  gap : S P-P.z ≤ 3/2*V4 P
  vpos : 0 ≤ V4 P
  v3 : V4 P ≤ 83/100*T P
  cubic : P.width*S P ≤ T P

theorem moments (P : FullSheets θ) : Moments P := by
  have h0 : P.z ≤ S P := by rw [← P.mean_q]; exact avg_mono fun i => (comparison P i).1
  have hS := P.z_nonneg.trans h0
  have ht : 0 ≤ T P := avg_nonneg fun i => by unfold X; positivity
  refine ⟨h0,?_,?_,avg_nonneg fun i => by positivity,?_,?_⟩
  · rw [← P.mean_q,← avg_mul]; exact avg_mono fun i => (comparison P i).2.1
  · unfold S V4; rw [← P.mean_q,← avg_sub,← avg_mul]; exact avg_mono fun i => (comparison P i).2.2
  · unfold V4 T; rw [← avg_mul]
    apply avg_mono; intro i
    rw [show (X P i)^4 = X P i * X P i^3 by ring]
    apply mul_le_mul_of_nonneg_right _ (by unfold X; positivity)
    unfold X; linarith [chart_bound (P.abs_u i)]
  · have hX (i : V) : 0 ≤ X P i := abs_nonneg _
    have hm : avg (X P)^2 ≤ S P := by
      have he := Ultra.cauchy3 (f:=X P) (u:=fun _ => 1) (v:=fun i => X P i^2)
        (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp)
      rw [avg_const,one_mul] at he; exact he
    have hn : S P ^ 2 ≤ avg (X P)*T P := Ultra.cauchy3 (f:=fun i => X P i^2)
      (v:=fun i => X P i^3) hX (fun i => pow_nonneg (hX i) 3) (fun _ => le_of_eq (by ring))
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hn 2
    rw [mul_pow] at hsq
    have hl : S P^3 ≤ T P^2 := by
      rcases hS.eq_or_lt with he|he
      · rw [← he]; simp [sq_nonneg]
      apply le_of_mul_le_mul_left _ he
      linarith only [hsq,mul_le_mul_of_nonneg_right hm (sq_nonneg (T P))]
    apply le_of_sq_le_sq _ ht
    rw [mul_pow,P.width_sq]
    linarith only [hl,mul_le_mul_of_nonneg_right h0 (sq_nonneg (S P))]

lemma exceptional (P : FullSheets θ) (hl : 1/10^8 ≤ P.width) (hu : P.width ≤ 6/1000) :
    16/1000*T P ≥ 23/100*P.z*8*S P+4/1000*V4 P+3*(1/10^12)*S P := by
  have h := moments P
  have hS := P.z_nonneg.trans h.low
  have hw : P.z*S P ≤ 6/1000*T P := by
    rw [← P.width_sq]
    linarith only [h.cubic, mul_le_mul_of_nonneg_right hu (mul_nonneg P.width_nonneg hS)]
  linarith only [hw,h.v3,h.cubic,mul_le_mul_of_nonneg_right hl hS,hS]

omit [Nonempty V] in
lemma max_mass (O : OrderedSheets θ) (hs : deviation O ≤ 61/10000) (i : Fin 4) :
    O.X i < 268/1000 := by
  unfold deviation at hs
  simp only [max_le_iff,abs_le] at hs
  have h : nominal < 26142/100000 := by norm_num [nominal]
  fin_cases i <;> simp <;> linarith [O.W_le 1]

theorem opposite (hd : DegreeGE s mu0) (O : OrderedSheets s.θ) (hp : 0 < O.sheets.width)
    (hh : O.sheets.width ≤ 101/10000) (hs : deviation O ≤ 61/10000) :
    0 ≤ opp s O ∧ opp s O ≤ 54/100*S O.sheets := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image O.sheets.X univ_nonempty
  have he := Bounds.oppositeCap (s:=s) (fun v => packet_floor_lt_mu0.le.trans (hd v))
    (P:=O.sheets) (i:=i) (fun j => hi j (mem_univ _)) hp le_rfl
  obtain ⟨j,hj⟩ := (axes O.base O.reflect).surjective i
  have hu : O.sheets.X i ≤ 268/1000 := hj ▸ (max_mass O hs j).le
  unfold opp
  rw [Bounds.opp_same O.sheets 0 i]
  constructor
  · apply div_nonneg _ (by norm_num)
    apply avg_nonneg; intro v; apply avg_nonneg; intro u
    exact mul_nonneg (s.nonneg v u) (by unfold Bounds.opp;split <;> norm_num)
  · have hw := mul_le_mul_of_nonneg_right (show 284/100*(O.sheets.X i+142/100*O.sheets.width) ≤
        2*(54/100) by linarith) (sq_nonneg O.sheets.width)
    rw [O.sheets.width_sq] at he hw
    linarith only [he,hw,(moments O.sheets).low]
end
end Kuramoto.Near.Central
