import Kuramoto.P3.SingularLines

/-! PROVED. A weighted area inequality on a sequence of injective maps
forces the convergent set to have zero volume. -/
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace Kuramoto.P3
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]

private lemma small_ball_zero {μ : Measure X} {R : ℝ} (hR : 0 < R)
    (hf : μ (ball 0 R) < ∞) (hz : μ {0} = 0)
    {c : ℝ≥0∞} (hc : ∀ r > 0, c ≤ μ (ball 0 r)) : c = 0 := by
  let B := fun n : ℕ => ball (0:X) (1/((n:ℝ)+1))
  have hB : Antitone B := by
    intro n m hnm
    apply ball_subset_ball
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hmeet : (⋂ n, B n) ⊆ {0} := by
    intro x hx
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (show x ≠ 0 from h))
    have hh : ‖x‖ < 1/((n:ℝ)+1) := by simpa [B] using mem_iInter.mp hx n
    exact hn.not_ge hh.le
  have hnull : μ (⋂ n, B n)=0 := measure_mono_null hmeet hz
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hR
  have hfin : μ (B n) < ∞ := (measure_mono (ball_subset_ball hn.le)).trans_lt hf
  rw [hB.measure_iInter (fun _ => measurableSet_ball.nullMeasurableSet) ⟨n,hfin.ne⟩] at hnull
  exact le_zero_iff.mp (hnull ▸ (le_iInf (fun n => hc (1/((n:ℝ)+1)) (by positivity)) :
    c ≤ ⨅ n, μ (B n)))

lemma vanish_of_compression (ν μ : Measure X) {R : ℝ} (hR : 0 < R)
    (hf : μ (ball 0 R) < ∞) (hz : μ {0} = 0)
    {s : Set X} (hs : MeasurableSet s) (f : ℕ → X → X)
    (hm : ∀ n, Measurable (f n))
    (hl : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hc : ∀ n t, MeasurableSet t → t ⊆ s → ν t ≤ μ (f n '' t)) : ν s=0 := by
  apply small_ball_zero hR hf hz
  intro r hr
  let T := fun n : ℕ => s ∩ ⋂ k ≥ n, (f k) ⁻¹' ball (0:X) r
  have hT (n) : MeasurableSet (T n) :=
    hs.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hm k measurableSet_ball)
  have hmono : Monotone T := by
    intro m n h x hx
    exact ⟨hx.1,mem_iInter₂.mpr (fun k hk => mem_iInter₂.mp hx.2 k (h.trans hk))⟩
  have hcover : s ⊆ ⋃ n, T n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((hl x hx).eventually (ball_mem_nhds _ hr))
    exact mem_iUnion.mpr ⟨n,hx,mem_iInter₂.mpr hn⟩
  apply le_trans (measure_mono hcover)
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro n
  exact (hc n (T n) (hT n) inter_subset_left).trans (measure_mono
    (image_subset_iff.mpr (fun x hx => mem_iInter₂.mp hx.2 n le_rfl)))

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (μ : Measure X) [μ.IsAddHaarMeasure] [NullSingletonClass μ]

lemma singular_ne_zero (x : ℝ) : singular x ≠ 0 := by
  unfold singular
  rw [ENNReal.rpow_neg]
  exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top)).ne'

theorem projected_null {w : X → ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (hf : (∫⁻ x in ball 0 R, w x ∂μ) < ∞)
    {s : Set X} (hs : MeasurableSet s) (f : ℕ → X → X) (u : X → ℝ)
    (hu : Measurable u) (hd : ∀ n, Differentiable ℝ (f n))
    (hi : ∀ n, InjOn (f n) s) (hl : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hg : ∀ n x, x ∈ s → singular (u x) ≤
      ENNReal.ofReal |(fderiv ℝ (f n) x).det| * w (f n x)) : μ s = 0 := by
  let ρ := fun x => singular (u x)
  have hρ : Measurable ρ := singular_measurable.comp hu
  have hnull : (μ.withDensity ρ) s=0 := by
    apply vanish_of_compression _ (μ.withDensity w) hR
      (by rwa [withDensity_apply _ measurableSet_ball])
      (withDensity_absolutelyContinuous _ _ (measure_singleton _)) hs f
      (fun n => (hd n).continuous.measurable) hl
    intro n t ht ht'
    have hi' := (hi n).mono ht'
    have hme : MeasurableSet (f n '' t) :=
      ht.image_of_continuousOn_injOn (hd n).continuous.continuousOn hi'
    rw [withDensity_apply _ ht,withDensity_apply _ hme,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ ht
        (fun x _ => (hd n x).hasFDerivAt.hasFDerivWithinAt) hi']
    exact setLIntegral_mono' ht (fun x hx => hg n x (ht' hx))
  rw [withDensity_apply _ hs] at hnull
  have hsup : Function.support ρ=univ := eq_univ_iff_forall.mpr (fun x => singular_ne_zero (u x))
  by_contra hne
  have hp : 0 < ∫⁻ x in s, ρ x ∂μ := (lintegral_pos_iff_support hρ).mpr
    (by rw [hsup,Measure.restrict_apply_univ]; exact pos_iff_ne_zero.mpr hne)
  exact hp.ne' hnull

end Kuramoto.P3
