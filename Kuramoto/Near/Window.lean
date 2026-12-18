import Kuramoto.Near.Raw
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ}
def maskI (T t : ℝ) (b : ℝ) := if |t| ≤ T/500000 then b else 0
def maskO (T t : ℝ) (b : ℝ) := if |t| ≤ T/500000 then 0 else b
def ini (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) :=
  avg fun i => maskI T (O.offset i) (g (O.offset i))
def out (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) :=
  avg fun i => maskO T (O.offset i) (g (O.offset i))
def rad (t : ℝ) := t^2
def Z (O : OrderedSheets θ) (T : ℝ) := out O T rad
def S (O : OrderedSheets θ) := ini O 60 inner2
def F4 (O : OrderedSheets θ) := ini O 60 inner4
def PM (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) (j : Fin 4) :=
  avg (fun i => if O.label i = j then maskI T (O.offset i) (g (O.offset i)) else 0)
def gau (t : ℝ) := Real.sin (4*t)/4

omit [Nonempty V] in
lemma pm_sum (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) : ∑ i, PM O T g i = ini O T g := by
  unfold PM; rw [← avg_sum]; simp [ini]
omit [Nonempty V] in
lemma raw_eq (O : OrderedSheets θ) : avg (fun i => (O.offset i)^2) = O.sheets.radianSq := by
  cases h : O.reflect <;> simp [OrderedSheets.offset,h,FullSheets.radianSq]
omit [Nonempty V] in
lemma rad_sum (O : OrderedSheets θ) (T : ℝ) : ini O T rad + Z O T = O.sheets.radianSq := by
  unfold ini Z out; rw [← avg_add,← raw_eq]
  congr 1; funext i
  unfold maskI maskO rad; split <;> ring

omit [Nonempty V] in
lemma Zp (O : OrderedSheets θ) (T : ℝ) : 0 ≤ Z O T :=
  avg_nonneg fun _ => by unfold maskO rad; split <;> positivity
omit [Nonempty V] in
lemma Sp (O : OrderedSheets θ) : 0 ≤ S O :=
  avg_nonneg fun _ => by unfold maskI; split; exact inner2_pos _; exact le_rfl
omit [Nonempty V] in
lemma Fp (O : OrderedSheets θ) : 0 ≤ F4 O :=
  avg_nonneg fun _ => by unfold maskI; split; exact inner4_pos _; exact le_rfl
lemma markov (O : OrderedSheets θ) {T : ℝ} (ht : 0 < T)
    (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2) : out O T (fun _ => 1) ≤ 1/T^2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : (T/500000)^2*out O T (fun _ => 1) ≤ O.sheets.radianSq := by
    unfold out; rw [← avg_mul,← raw_eq]
    apply avg_mono; intro i
    unfold maskO; split
    · rw [mul_zero]; exact sq_nonneg _
    · rename_i hn
      have h := pow_le_pow_left₀ (by positivity) (not_le.mp hn).le 2
      rw [sq_abs] at h; rwa [mul_one]
  linarith

omit [Nonempty V] in
lemma S_le (O : OrderedSheets θ) : S O ≤ O.sheets.radianSq := by
  rw [← raw_eq]; apply avg_mono; intro i
  unfold maskI; split
  · exact i2le (O.offset_abs i)
  · exact sq_nonneg _
omit [Nonempty V] in
lemma rad_le (O : OrderedSheets θ) : O.sheets.radianSq ≤ 1001/1000*S O+Z O 60 := by
  unfold S ini Z out; rw [← avg_mul,← avg_add,← raw_eq]
  apply avg_mono; intro i
  unfold maskI maskO rad; split
  · rename_i h; rw [add_zero]; exact near_radian h
  · ring_nf;exact le_rfl

lemma S_F (O : OrderedSheets θ) : S O ^ 2 ≤ F4 O := by
  have h := cauchy3 (f:=fun i => maskI 60 (O.offset i) (inner2 (O.offset i)))
    (u:=fun _ => 1) (v:=fun i => maskI 60 (O.offset i) (inner4 (O.offset i)))
    (fun _ => zero_le_one) (fun i => by unfold maskI; split;exact inner4_pos _;exact le_rfl)
    (fun i => by unfold maskI; split;rw [one_mul];exact i24 _;norm_num)
  rw [avg_const,one_mul] at h; exact h

lemma out_gauge (O : OrderedSheets θ) {T : ℝ} (ht : 0 < T)
    (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2) : out O T gau ^2 ≤ Z O T / T^2 := by
  have h : out O T gau ^2 ≤ out O T (fun _ => 1)*Z O T := by
    unfold out Z
    apply cauchy3 (fun i => by unfold maskO;split <;> norm_num)
      (fun i => by unfold maskO rad;split <;> positivity)
    intro i; unfold maskO; split
    · norm_num
    · unfold gau rad
      have := Real.sin_sq_le_sq (x:=4*O.offset i)
      linarith
  apply h.trans
  rw [div_eq_mul_one_div,mul_comm (Z _ _)]
  exact mul_le_mul_of_nonneg_right (markov O ht hh) (Zp _ _)

omit [Nonempty V] in
lemma gauge_eq (O : OrderedSheets θ) (T : ℝ) (g : ℝ → ℝ) :
    ini O T g = ini O T (fun t => g t-gau t) - out O T gau := by
  have h : ini O T g = ini O T (fun t => g t-gau t) - out O T gau + avg (fun i => gau (O.offset i)) := by
    unfold ini out; rw [← avg_sub,← avg_add]
    congr 1; funext i; unfold maskI maskO; split <;> ring
  simpa only [gau,O.mean_p,add_zero] using h

lemma central_gauge (O : OrderedSheets θ) (hh : O.sheets.radianSq ≤ (1/500000:ℝ)^2) :
    (∑ j, PM O 60 Real.sin j)^2 ≤ 2*Z O 60/3600+18*S O*F4 O := by
  have h : ini O 60 err ^2 ≤ S O * (9*F4 O) := by
    unfold ini S F4; rw [ini,ini,← avg_mul]
    apply cauchy3
    · intro i; unfold maskI;split; exact inner2_pos _;exact le_rfl
    · intro i; unfold maskI; split
      · exact mul_nonneg (by norm_num) (inner4_pos _)
      · norm_num
    · intro i; unfold maskI; split;exact central_error (O.offset_abs i);norm_num
  rw [pm_sum,gauge_eq]
  change (ini O 60 err - out O 60 gau)^2 ≤ _
  linarith only [h,out_gauge O (by norm_num : (0:ℝ)<60) hh,
    sq_nonneg (ini O 60 err+out O 60 gau)]
end
end Kuramoto.Near.Ultra
