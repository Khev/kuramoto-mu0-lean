import Kuramoto.Near.Outer
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}

def meanSq (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) := ∑ i, (PM O T g i)^2
def gauge (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) := (∑ i, PM O T g i)^2

def Central (O : OrderedSheets s.θ) :=
  ∃ f : Test V,
    centerPay O f 60 ≤
      154/10*O.sheets.radianSq*S O - 26*F4 O + gauge O 60 Real.sin -
      1/2*meanSq O 60 Real.sin + (19/(44/10)+2)*S O^2 ∧
    starPay O f 60 ≤ 1/2*meanSq O 60 Real.sin - 3*Z O 60/3600

lemma central_close (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.radianSq) (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2)
    (e : Central O) : False := by
  obtain ⟨f,hi,ho⟩ := e
  have hu := ordered_join hd O f 60
  have hg := central_gauge O hh
  have hs := (S_le O).trans hh
  have h1 := mul_le_mul_of_nonneg_right (rad_le O) (Sp O)
  have h2 := mul_le_mul_of_nonneg_right hs (Zp O 60)
  have h3 := mul_le_mul_of_nonneg_right hs (Fp O)
  have he : F4 O + Z O 60 ≤ 0 := by
    unfold gauge at hi
    linarith only [hi,ho,hu,hg,h1,h2,h3,S_F O,Fp O,Zp O 60]
  have h0 : S O = 0 := by nlinarith only [he,S_F O,Zp O 60]
  linarith only [hp,rad_le O,h0,he,Fp O]

lemma raw_gauge (O : OrderedSheets θ) {T : ℝ} (ht : 0 < T)
    (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2) :
    6*gauge O T id ≤ 12*Z O T/T^2+12*(64/9)*(T/500000)^4*ini O T rad := by
  let g (t : ℝ) := t-gau t
  have h1 : ini O T g ^ 2 ≤ (64/9)*(T/500000)^4*ini O T rad := by
    have he : ini O T g ^ 2 ≤ avg (fun _ : V => (64/9)*(T/500000)^4)*ini O T rad := by
      unfold ini
      apply cauchy3 (fun _ => by positivity)
      · intro i; unfold maskI rad; split <;> positivity
      intro i; unfold maskI rad; split
      · rename_i h
        let t := O.offset i
        have h2 : |g t| ≤ 8/3*|t|^3 := by
          have e := Real.abs_sub_sin_le (4*t)
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
            show 4*t-Real.sin (4*t) = 4*g t by unfold g gau;ring,
            abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at e
          linarith only [e]
        have e1 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at e1
        have e2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 4) (sq_nonneg t)
        change (g t)^2 ≤ _*t^2
        apply e1.trans
        rw [mul_pow,← pow_mul,show 3*2=4+2 by rfl,pow_add,sq_abs]
        change |t|^4*t^2 ≤ _ at e2
        linarith only [e2]
      · simp
    rwa [avg_const] at he
  change 6*(∑ j, PM O T id j)^2 ≤ _
  rw [pm_sum,gauge_eq]
  change 6*(ini O T g-out O T gau)^2 ≤ _
  have h2 := out_gauge O ht hh
  rw [mul_div_assoc]
  linarith only [h1,h2,sq_nonneg (ini O T g+out O T gau)]

def ExteriorTests (O : OrderedSheets s.θ) :=
  ∃ (f : Test V) (T ε : ℝ), 70 ≤ T ∧ T ≤ 1500 ∧ 0 < ε ∧
    centerPay O f T ≤ 6*gauge O T id - 6/10*meanSq O T id -
      (12*(64/9)*(T/500000)^4+ε)*ini O T rad ∧
    starPay O f T ≤ 6/10*meanSq O T id - 12*Z O T/T^2 ∧
    (0 < Z O T → starPay O f T < 6/10*meanSq O T id - 12*Z O T/T^2)

theorem exterior_close (hd : DegreeGE s mu0) (O : OrderedSheets s.θ)
    (hp : 0 < O.sheets.radianSq) (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2)
    (e : ExteriorTests O) : False := by
  obtain ⟨f,T,ε,ht,_,he,hi,ho,hs⟩ := e
  have hu := ordered_join hd O f T
  have hg := raw_gauge O (by linarith : 0<T) hh
  have hn : 0 ≤ ini O T rad := avg_nonneg fun i => by unfold maskI rad; split <;> positivity
  rcases hn.eq_or_lt with hz|hz
  · have hZ : 0 < Z O T := by linarith only [hp,hz,rad_sum O T]
    linarith only [hi,hs hZ,hu,hg,mul_nonneg he.le hn]
  · linarith only [hi,ho,hu,hg,mul_pos he hz]
end
end Kuramoto.Near.Ultra
