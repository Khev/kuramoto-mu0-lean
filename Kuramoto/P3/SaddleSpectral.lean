import Kuramoto.P3.SaddleLocal

/-! # Spectral charts for actual ordinary Kuramoto saddles
The coordinates retain zero modes in the nonexpanding factor. The expanding
factor consists of every positive eigenvalue, including multiplicities.
-/
open Set Matrix MeasureTheory
namespace Kuramoto.P3
variable {V : Type} [Fintype V]

abbrev StableIndex (a : V → ℝ) := {i : V // a i ≤ 0}
abbrev UnstableIndex (a : V → ℝ) := {i : V // ¬a i ≤ 0}

noncomputable def splitPi (a : V → ℝ) :
    (V → ℝ) ≃ₗ[ℝ] ((StableIndex a → ℝ) × (UnstableIndex a → ℝ)) := by
  classical
  exact
    { Equiv.piEquivPiSubtypeProd (fun i => a i ≤ 0) (fun _ => ℝ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def splitEuclidean (a : V → ℝ) :
    EuclideanSpace ℝ V ≃L[ℝ]
      (EuclideanSpace ℝ (StableIndex a) × EuclideanSpace ℝ (UnstableIndex a)) := by
  classical
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).trans
    ((splitPi a).toContinuousLinearEquiv.trans
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : StableIndex a => ℝ)).symm.prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : UnstableIndex a => ℝ)).symm))

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def spectralChart (p : V → ℝ) :
    (V → ℝ) ≃L[ℝ]
      (EuclideanSpace ℝ (StableIndex (fieldMatrix_isHermitian G p).eigenvalues) ×
       EuclideanSpace ℝ (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues)) := by
  classical
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).symm.trans
    ((fieldMatrix_isHermitian G p).eigenvectorBasis.repr.toContinuousLinearEquiv.trans
      (splitEuclidean (fieldMatrix_isHermitian G p).eigenvalues))

lemma spectralChart_fst (p x : V → ℝ)
    (i : StableIndex (fieldMatrix_isHermitian G p).eigenvalues) :
    (spectralChart G p x).1 i =
      (fieldMatrix_isHermitian G p).eigenvectorBasis.repr (WithLp.toLp 2 x) i := rfl

lemma spectralChart_snd (p x : V → ℝ)
    (i : UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues) :
    (spectralChart G p x).2 i =
      (fieldMatrix_isHermitian G p).eigenvectorBasis.repr (WithLp.toLp 2 x) i := rfl

lemma spectralChart_linearization_fst (p : V → ℝ)
    (d : EuclideanSpace ℝ (StableIndex (fieldMatrix_isHermitian G p).eigenvalues) ×
       EuclideanSpace ℝ (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues))
    (i : StableIndex (fieldMatrix_isHermitian G p).eigenvalues) :
    (chartLinearization G (spectralChart G p) p d).1 i =
      (fieldMatrix_isHermitian G p).eigenvalues i*d.1 i := by
  classical
  have hcoord (x : V → ℝ) :
      (spectralChart G p (fieldLinearization G p x)).1 i =
        (fieldMatrix_isHermitian G p).eigenvalues i*(spectralChart G p x).1 i := by
    rw [spectralChart_fst, spectralChart_fst]
    have h := hermitian_eigen_coordinates (fieldMatrix_isHermitian G p) (WithLp.toLp 2 x) i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, fieldMatrix_mulVec] using h
  simpa [chartLinearization] using hcoord ((spectralChart G p).symm d)

lemma spectralChart_linearization_snd (p : V → ℝ)
    (d : EuclideanSpace ℝ (StableIndex (fieldMatrix_isHermitian G p).eigenvalues) ×
       EuclideanSpace ℝ (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues))
    (i : UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues) :
    (chartLinearization G (spectralChart G p) p d).2 i =
      (fieldMatrix_isHermitian G p).eigenvalues i*d.2 i := by
  classical
  have hcoord (x : V → ℝ) :
      (spectralChart G p (fieldLinearization G p x)).2 i =
        (fieldMatrix_isHermitian G p).eigenvalues i*(spectralChart G p x).2 i := by
    rw [spectralChart_snd, spectralChart_snd]
    have h := hermitian_eigen_coordinates (fieldMatrix_isHermitian G p) (WithLp.toLp 2 x) i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, fieldMatrix_mulVec] using h
  simpa [chartLinearization] using hcoord ((spectralChart G p).symm d)

lemma spectralChart_stable (p : V → ℝ)
    (d : EuclideanSpace ℝ (StableIndex (fieldMatrix_isHermitian G p).eigenvalues) ×
       EuclideanSpace ℝ (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues)) :
    inner ℝ d.1 (chartLinearization G (spectralChart G p) p d).1 ≤ 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_nonpos
  intro i hi
  rw [spectralChart_linearization_fst]
  simp only [RCLike.inner_apply, conj_trivial]
  have hh := mul_nonpos_of_nonpos_of_nonneg i.property (sq_nonneg (d.1 i))
  nlinarith

lemma spectralChart_unstable {p : V → ℝ} (hp : IsOrdinarySaddle G p) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ d,
      lam*‖d.2‖^2 ≤ inner ℝ d.2 (chartLinearization G (spectralChart G p) p d).2 := by
  classical
  obtain ⟨j, hj⟩ := field_exists_positive_eigenvalue G hp
  letI : Nonempty (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues) :=
    ⟨⟨j, not_le.mpr hj⟩⟩
  let a := (fieldMatrix_isHermitian G p).eigenvalues
  have hne : (Finset.univ : Finset (UnstableIndex a)).Nonempty := Finset.univ_nonempty
  let lam := Finset.univ.inf' hne (fun i : UnstableIndex a => a i)
  have hlam : 0 < lam := (Finset.lt_inf'_iff hne).mpr fun i _ => lt_of_not_ge i.property
  refine ⟨lam, hlam, ?_⟩
  intro d
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro i hi
  rw [spectralChart_linearization_snd]
  simp only [RCLike.inner_apply, conj_trivial]
  have hh : lam ≤ a i := Finset.inf'_le _ (Finset.mem_univ i)
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg (d.2 i))
  dsimp [a] at hm
  nlinarith

omit [DecidableEq V] in
/-- Ordinary saddles, including continuous families and zero modes, have a
null basin. Neither Łojasiewicz nor initial-data C1 flow is needed here: only
trajectories which actually converge to such a saddle belong to this basin. -/
theorem ordinary_basin_null : volume (OrdinaryBasin G) = 0 := by
  classical
  apply ordinary_basin_null_of_local_traps G
  intro p hp
  obtain ⟨j, hj⟩ := field_exists_positive_eigenvalue G hp
  letI : Nonempty (UnstableIndex (fieldMatrix_isHermitian G p).eigenvalues) :=
    ⟨⟨j, not_le.mpr hj⟩⟩
  obtain ⟨lam, hlam, hu⟩ := spectralChart_unstable G hp
  exact local_null_trap_of_spectral_chart G volume volume p (spectralChart G p)
    hlam (spectralChart_stable G p) hu

end Kuramoto.P3
