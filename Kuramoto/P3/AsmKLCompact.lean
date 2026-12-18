import Kuramoto.P3.Energy

/-! PROVED: uniformization of the named local Łojasiewicz hypothesis on a
compact fundamental phase box. No convergence premise is introduced. -/
open Filter Set Metric Finset
open scoped Topology
set_option maxHeartbeats 1000000
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def asmSpeed (p : V → ℝ) : ℝ := Real.sqrt (∑ u, (field G p u)^2)

lemma asmSpeed_nonneg (p : V → ℝ) : 0 ≤ asmSpeed G p := Real.sqrt_nonneg _
lemma asmSpeed_sq (p : V → ℝ) : (asmSpeed G p)^2 = ∑ u, (field G p u)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
lemma asmSpeed_zero_iff (p : V → ℝ) : asmSpeed G p = 0 ↔ IsEquilibrium G p := by
  rw [asmSpeed, Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [IsEquilibrium, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.mem_univ, forall_const, sq_eq_zero_iff]
lemma asmSpeed_continuous : Continuous (asmSpeed G) := by
  unfold asmSpeed
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro u _
  exact ((continuous_apply u).comp (field_contDiff G (k := 1)).continuous).pow 2
lemma asmPotential_continuous : Continuous (potential G) := by
  unfold potential
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro v _
  split_ifs <;> fun_prop

/-- Local energy-level inequality. Away from a critical point on the specified
level, positivity of speed or separation from the level supplies the estimate. -/
lemma asm_local_kl (lojasiewicz1963 : Lojasiewicz1963 G) (L : ℝ) (p : V → ℝ) :
    ∃ U ∈ 𝓝 p, ∃ c > (0:ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∃ ε > (0:ℝ), ∀ q ∈ U, 0 < |potential G q-L| → |potential G q-L| < ε →
        c * |potential G q-L|^α ≤ asmSpeed G q := by
  by_cases he : potential G p = L
  · by_cases hp : IsEquilibrium G p
    · obtain ⟨r,hr,c,hc,α,hα,hα1,hineq⟩ := lojasiewicz1963 p hp
      refine ⟨ball p r, ball_mem_nhds p hr,c,hc,α,hα,hα1,1,one_pos,?_⟩
      intro q hq _ _
      simpa only [he, asmSpeed] using hineq q hq
    · have hs : 0 < asmSpeed G p := lt_of_le_of_ne (asmSpeed_nonneg G p)
        (Ne.symm fun hz => hp ((asmSpeed_zero_iff G p).mp hz))
      let U := {q | asmSpeed G p/2 < asmSpeed G q}
      have hU : U ∈ 𝓝 p := (asmSpeed_continuous G).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by linarith : asmSpeed G p/2 < asmSpeed G p))
      refine ⟨U,hU,asmSpeed G p/2,by positivity,1/2,by norm_num,by norm_num,
        1,one_pos,?_⟩
      intro q hq hpos hsmall
      have hpow : |potential G q-L|^(1/2:ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hsmall.le (by norm_num)
      exact (mul_le_of_le_one_right (by positivity) hpow).trans (le_of_lt hq)
  · have hd : 0 < |potential G p-L| := abs_pos.mpr (sub_ne_zero.mpr he)
    let U := {q | |potential G q-potential G p| < |potential G p-L|/2}
    have hU : U ∈ 𝓝 p := by
      have hcont : Continuous (fun q => |potential G q-potential G p|) :=
        ((asmPotential_continuous G).sub continuous_const).abs
      exact hcont.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by
          change |potential G p-potential G p| < |potential G p-L|/2
          rw [sub_self,abs_zero]
          exact half_pos hd))
    refine ⟨U,hU,1,one_pos,1/2,by norm_num,by norm_num,
      |potential G p-L|/2,half_pos hd,?_⟩
    intro q hq _ hsmall
    have ht : |potential G p-L| ≤ |potential G q-potential G p|+|potential G q-L| := by
      simpa only [abs_sub_comm] using abs_sub_le (potential G p) (potential G q) L
    have hq' : |potential G q-potential G p| < |potential G p-L|/2 := hq
    linarith

/-- Compactness uniformizes c, exponent, and energy window. -/
theorem asm_compact_kl (lojasiewicz1963 : Lojasiewicz1963 G)
    {K : Set (V → ℝ)} (hK : IsCompact K) (L : ℝ) :
    ∃ c > (0:ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ε > (0:ℝ), ε ≤ 1 ∧
      ∀ q ∈ K, 0 < |potential G q-L| → |potential G q-L| < ε →
        c * |potential G q-L|^α ≤ asmSpeed G q := by
  let P : Set (V → ℝ) → Prop := fun S =>
    ∃ c > (0:ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ε > (0:ℝ), ε ≤ 1 ∧
      ∀ q ∈ S, 0 < |potential G q-L| → |potential G q-L| < ε →
        c * |potential G q-L|^α ≤ asmSpeed G q
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,1/2,by norm_num,by norm_num,1,one_pos,le_rfl,by simp⟩
  · intro S T hST hT
    obtain ⟨c,hc,α,ha,ha1,ε,he,he1,h⟩ := hT
    exact ⟨c,hc,α,ha,ha1,ε,he,he1,fun q hq => h q (hST hq)⟩
  · intro S T hS hT
    obtain ⟨c,hc,α,ha,ha1,ε,he,he1,h⟩ := hS
    obtain ⟨d,hd,β,hb,hb1,δ,hδ,hδ1,k⟩ := hT
    refine ⟨min c d,lt_min hc hd,max α β,lt_max_of_lt_left ha,max_lt ha1 hb1,
      min ε δ,lt_min he hδ,(min_le_left _ _).trans he1,?_⟩
    intro q hq hpos hsmall
    have hx1 : |potential G q-L| ≤ 1 := hsmall.le.trans ((min_le_left _ _).trans he1)
    rcases hq with hq | hq
    · have hexp := Real.rpow_le_rpow_of_exponent_ge hpos hx1 (le_max_left α β)
      exact (mul_le_mul (min_le_left c d) hexp (Real.rpow_nonneg (abs_nonneg _) _) hc.le).trans
        (h q hq hpos (hsmall.trans_le (min_le_left _ _)))
    · have hexp := Real.rpow_le_rpow_of_exponent_ge hpos hx1 (le_max_right α β)
      exact (mul_le_mul (min_le_right c d) hexp (Real.rpow_nonneg (abs_nonneg _) _) hd.le).trans
        (k q hq hpos (hsmall.trans_le (min_le_right _ _)))
  · intro p _
    obtain ⟨U,hU,c,hc,α,ha,ha1,ε,he,h⟩ := asm_local_kl G lojasiewicz1963 L p
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,c,hc,α,ha,ha1,min ε 1,lt_min he one_pos,
      min_le_right _ _,?_⟩
    intro q hq hpos hsmall
    exact h q hq hpos (hsmall.trans_le (min_le_left _ _))

/-- Integer phase shifts preserve the actual field and energy. -/
lemma asm_field_shift (p : V → ℝ) (k : V → ℤ) :
    field G (fun u => p u-(k u:ℝ)*(2*Real.pi)) = field G p := by
  funext u
  unfold field
  apply sum_congr rfl
  intro v _
  split_ifs
  · rw [show p v-(k v:ℝ)*(2*Real.pi)-(p u-(k u:ℝ)*(2*Real.pi)) =
      (p v-p u)-((k v-k u:ℤ):ℝ)*(2*Real.pi) by push_cast; ring]
    exact Real.sin_sub_int_mul_two_pi _ _
  · rfl
lemma asm_potential_shift (p : V → ℝ) (k : V → ℤ) :
    potential G (fun u => p u-(k u:ℝ)*(2*Real.pi)) = potential G p := by
  unfold potential
  apply congrArg (fun x : ℝ => (1/2)*x)
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  split_ifs
  · rw [show p u-(k u:ℝ)*(2*Real.pi)-(p v-(k v:ℝ)*(2*Real.pi)) =
      (p u-p v)-((k u-k v:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi]
  · rfl

theorem asm_global_kl (lojasiewicz1963 : Lojasiewicz1963 G) (L : ℝ) :
    ∃ c > (0:ℝ), ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ε > (0:ℝ), ε ≤ 1 ∧
      ∀ q : V → ℝ, 0 < |potential G q-L| → |potential G q-L| < ε →
        c * |potential G q-L|^α ≤ asmSpeed G q := by
  let K : Set (V → ℝ) := Set.Icc 0 (fun _ => 2*Real.pi)
  obtain ⟨c,hc,α,ha,ha1,ε,he,he1,h⟩ :=
    asm_compact_kl G lojasiewicz1963 (K := K) isCompact_Icc L
  refine ⟨c,hc,α,ha,ha1,ε,he,he1,?_⟩
  intro q hpos hsmall
  let k : V → ℤ := fun u => ⌊q u/(2*Real.pi)⌋
  let p : V → ℝ := fun u => q u-(k u:ℝ)*(2*Real.pi)
  have hperiod : 0 < 2*Real.pi := by positivity
  have hp : p ∈ K := by
    constructor
    · intro u
      exact Int.sub_floor_div_mul_nonneg (q u) hperiod
    · intro u
      exact (Int.sub_floor_div_mul_lt (q u) hperiod).le
  have hpot : potential G p = potential G q := asm_potential_shift G q k
  have hspeed : asmSpeed G p = asmSpeed G q := by
    unfold asmSpeed
    rw [asm_field_shift]
  simpa only [hpot,hspeed] using h p hp (by simpa only [hpot] using hpos)
    (by simpa only [hpot] using hsmall)
end Kuramoto.P3
