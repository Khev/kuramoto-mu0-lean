import Kuramoto.P3.Linearization
import Mathlib.Analysis.Matrix.Spectrum

/-! # Actual Kuramoto spectral and strict linearization data
PROVED: the matrix of the vector-field derivative is real symmetric, a
negative Hessian direction gives a positive spectral direction, and its
nonlinear remainder has arbitrarily small local Lipschitz constant. None of
these statements differentiates the flow in its initial point.
-/
open Set Matrix
open scoped Topology NNReal
namespace Kuramoto.P3
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma field_hasStrictFDerivAt (p : V → ℝ) :
    HasStrictFDerivAt (field G) (fieldLinearization G p) p := by
  have h := ((field_contDiff G (k := 1)).contDiffAt (x := p)).hasStrictFDerivAt_fderiv (by norm_num)
  rwa [field_fderiv G] at h

noncomputable def fieldMatrix (p : V → ℝ) : Matrix V V ℝ :=
  by
    classical
    exact LinearMap.toMatrix' (fieldLinearization G p).toLinearMap

lemma fieldMatrix_mulVec (p z : V → ℝ) :
    fieldMatrix G p *ᵥ z = fieldLinearization G p z := by
  classical
  exact LinearMap.toMatrix'_mulVec _ _

lemma fieldMatrix_offDiag (p : V → ℝ) {u v : V} (h : u ≠ v) :
    fieldMatrix G p u v = if G.Adj u v then Real.cos (p v-p u) else 0 := by
  classical
  simp only [fieldMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    fieldLinearization_apply, Pi.single_apply, h, ite_eq_right, sub_zero]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b hb hne
    simp [hne, Ne.symm hne]
  · simp

lemma fieldMatrix_isHermitian (p : V → ℝ) : (fieldMatrix G p).IsHermitian := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp
  · simp only [conjTranspose_apply, star_trivial]
    rw [fieldMatrix_offDiag G p h, fieldMatrix_offDiag G p (Ne.symm h)]
    simp only [G.adj_comm v u]
    split_ifs
    · rw [← neg_sub (p v) (p u), Real.cos_neg]
    · rfl

lemma field_positive_quadratic_of_ordinary {p : V → ℝ} (hp : IsOrdinarySaddle G p) :
    ∃ z : V → ℝ, 0 < z ⬝ᵥ (fieldMatrix G p *ᵥ z) := by
  obtain ⟨z, hz⟩ := hp.2
  refine ⟨z, ?_⟩
  rw [fieldMatrix_mulVec]
  change 0 < ∑ u, z u * fieldLinearization G p z u
  rw [fieldLinearization_quadratic]
  linarith

/-- At every phase point, the actual nonlinear remainder is locally as
Lipschitz-small as requested, in all pairs of points in the ball. -/
lemma field_remainder_locally_lipschitz (p : V → ℝ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), LipschitzOnWith ε
      (fun x => field G x-fieldLinearization G p x) (Metric.ball p r) := by
  have hd : HasStrictFDerivAt (fun x => field G x-fieldLinearization G p x)
      (fieldLinearization G p-fieldLinearization G p) p :=
    (field_hasStrictFDerivAt G p).sub (fieldLinearization G p).hasStrictFDerivAt
  have hz : HasStrictFDerivAt (fun x => field G x-fieldLinearization G p x) (0 : (V → ℝ) →L[ℝ] (V → ℝ)) p := by
    simpa only [sub_self] using hd
  obtain ⟨s, hs, hl⟩ := hz.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, hl.mono hsub⟩

section Spectral
variable [DecidableEq V]

lemma hermitian_eigen_coordinates {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ V) (i : V) :
    hM.eigenvectorBasis.repr (M.toEuclideanLin x) i =
      hM.eigenvalues i*hM.eigenvectorBasis.repr x i := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have he : M.toEuclideanLin (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact hM.mulVec_eigenvectorBasis i
  rw [OrthonormalBasis.repr_apply_apply, ← hs, he, real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply]

lemma hermitian_quadratic_eq {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    inner ℝ x (M.toEuclideanLin x) =
      ∑ i, hM.eigenvalues i*(hM.eigenvectorBasis.repr x i)^2 := by
  calc inner ℝ x (M.toEuclideanLin x) =
      inner ℝ (hM.eigenvectorBasis.repr x)
        (hM.eigenvectorBasis.repr (M.toEuclideanLin x)) :=
      (hM.eigenvectorBasis.repr.inner_map_map _ _).symm
    _ = _ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hermitian_eigen_coordinates hM]
      simp only [RCLike.inner_apply, conj_trivial]
      ring

lemma field_exists_positive_eigenvalue {p : V → ℝ} (hp : IsOrdinarySaddle G p) :
    ∃ i, 0 < (fieldMatrix_isHermitian G p).eigenvalues i := by
  obtain ⟨z, hz⟩ := field_positive_quadratic_of_ordinary G hp
  by_contra hn
  push Not at hn
  have hq := hermitian_quadratic_eq (fieldMatrix_isHermitian G p) (WithLp.toLp 2 z)
  have hnonpos : (∑ i, (fieldMatrix_isHermitian G p).eigenvalues i*
      ((fieldMatrix_isHermitian G p).eigenvectorBasis.repr (WithLp.toLp 2 z) i)^2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hn i) (sq_nonneg _)
  have hpos : 0 < inner ℝ (WithLp.toLp 2 z) ((fieldMatrix G p).toEuclideanLin (WithLp.toLp 2 z)) := by
    simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, mul_comm] using hz
  linarith

end Spectral

end Kuramoto.P3
