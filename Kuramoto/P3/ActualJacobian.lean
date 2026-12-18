import Kuramoto.P3.FlowDifferential
import Kuramoto.P3.DensityWeight

/-! The determinant of the spatial derivative of the projected, parametrized
Kuramoto time map itself. Its variational equation is a conclusion. -/
open Finset Set
namespace Kuramoto.P3
variable {V Y : Type} [Fintype V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
noncomputable def rowProjection (rows : V → Y) : (V → ℝ) →L[ℝ] Y :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).smulRight (rows i)
lemma rowProjection_apply (rows : V → Y) (x : V → ℝ) : rowProjection rows x=∑ i,x i • rows i := by
  simp [rowProjection]
lemma projectShift_eq (rows : V → Y) (p θ : V → ℝ) : projectShift rows p θ=rowProjection rows (θ-p) := by
  simp [projectShift,rowProjection_apply]
namespace CornerColor
open ComponentChart
variable [Nonempty V] [LinearOrder V] {p : V → ℝ} (D : CornerColor p) (G : SimpleGraph V) [DecidableRel G.Adj]

lemma projected_field (q : V → ℝ) :
    rowProjection (D.cRow G) (field G q)=-(D.frame G).gx
      (rowProjection (D.cRow G) (q-p)) (rowProjection (D.wRow G) (q-p)) := by
  have h1 := (D.chart_ode G q 0).1
  have h2 := projectShift_flow_derivative G p (D.cRow G) q 0
  have hh := h2.unique h1
  simpa only [rowProjection_apply,rigidPath,stiffPath,flow_zero,projectShift_eq] using hh

lemma projected_linearization (q v : V → ℝ) (S : rigid (D.label G) →L[ℝ] stiff (D.label G))
    (hs : rowProjection (D.wRow G) v=S (rowProjection (D.cRow G) v)) :
    rowProjection (D.cRow G) (fieldLinearization G q v)=
    (D.frame G).sliceDerivative (rowProjection (D.cRow G) (q-p)) (rowProjection (D.wRow G) (q-p)) S
      (rowProjection (D.cRow G) v) := by
  have hq : HasDerivAt (fun t : ℝ => q+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hd := (rowProjection (D.cRow G)).hasFDerivAt.comp_hasDerivAt 0
    ((show HasFDerivAt (field G) (fieldLinearization G q) ((fun t : ℝ => q+t • v) 0) by simpa using field_hasFDerivAt G q).comp_hasDerivAt 0 hq)
  have hv := (D.frame G).sliceDerivative_direction (rowProjection (D.cRow G) (q-p))
    (rowProjection (D.cRow G) v) (rowProjection (D.wRow G) (q-p)) S
  apply hd.unique
  have he (t : ℝ) : q+t • v-p=(q-p)+t • v := by abel
  simpa only [Function.comp_def,D.projected_field G,he,map_add,map_smul,hs] using hv

variable {n : Type} [Fintype n] [DecidableEq n]
noncomputable def sliceMatrix (e : Module.Basis n ℝ (rigid (D.label G)))
    (g : rigid (D.label G) → V → ℝ) (a : rigid (D.label G)) (t : ℝ) : Matrix n n ℝ :=
  LinearMap.toMatrix e e (fderiv ℝ (fun b => D.rigidPath G (g b) t) a).toLinearMap

lemma shifted_derivative {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (rows : V → Y)
    (g : X → V → ℝ) {a : X} {g' : X →L[ℝ] (V → ℝ)} (hg : HasFDerivAt g g' a) (t : ℝ) :
    HasFDerivAt (fun b => projectShift rows p (flow G (g b) t))
      ((rowProjection rows).comp ((spaceDerivative G (g a) t).comp g')) a := by
  simp only [projectShift_eq]
  exact (rowProjection rows).hasFDerivAt.comp a (((flow_space_differentiable G t (g a)).hasFDerivAt.comp a hg).sub_const p)

/-- The spatial derivatives of the two projected time maps determine the
actual tangent slope. This hypothesis refers only to the slice at time t. -/
def HasSlope (g : rigid (D.label G) → V → ℝ) (a : rigid (D.label G)) (t : ℝ)
    (S : rigid (D.label G) →L[ℝ] stiff (D.label G)) : Prop :=
  fderiv ℝ (fun b => D.stiffPath G (g b) t) a=S.comp (fderiv ℝ (fun b => D.rigidPath G (g b) t) a)

set_option maxHeartbeats 800000 in
lemma sliceMatrix_ode (e : Module.Basis n ℝ (rigid (D.label G)))
    (g : rigid (D.label G) → V → ℝ) (a : rigid (D.label G)) (hg : DifferentiableAt ℝ g a)
    (t : ℝ) (S : rigid (D.label G) →L[ℝ] stiff (D.label G)) (hs : D.HasSlope G g a t S) :
    HasDerivAt (D.sliceMatrix G e g a) (LinearMap.toMatrix e e
      ((D.frame G).sliceDerivative (D.rigidPath G (g a) t) (D.stiffPath G (g a) t) S).toLinearMap*
       D.sliceMatrix G e g a t) t := by
  let θ := g a
  let q := flow G θ t
  let C := rowProjection (D.cRow G)
  let W := rowProjection (D.wRow G)
  let J := spaceDerivative G θ
  let B := fieldLinearization G q
  let g' := fderiv ℝ g a
  have hC (u) : fderiv ℝ (fun b => D.rigidPath G (g b) u) a=C.comp ((J u).comp g') :=
    (shifted_derivative G (D.cRow G) g hg.hasFDerivAt u).fderiv
  have hW : fderiv ℝ (fun b => D.stiffPath G (g b) t) a=W.comp ((J t).comp g') :=
    (shifted_derivative G (D.wRow G) g hg.hasFDerivAt t).fderiv
  unfold HasSlope at hs; rw [hC,hW] at hs
  let H := (D.frame G).sliceDerivative (D.rigidPath G θ t) (D.stiffPath G θ t) S
  have hp (u) : C (B ((J t) (g' u)))=H (C ((J t) (g' u))) := by
    have h := D.projected_linearization G q ((J t) (g' u)) S (congrArg (fun l : _ →L[ℝ] _ => l u) hs)
    have hx : D.rigidPath G θ t=C (q-p) := projectShift_eq _ _ _
    have hz : D.stiffPath G θ t=W (q-p) := projectShift_eq _ _ _
    dsimp only [H]; rw [hx,hz]; exact h
  unfold sliceMatrix; simp only [hC,← LinearMap.toMatrix_comp e e e]
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  let coord := (e.coord i).toContinuousLinearMap
  have h1 := (ContinuousLinearMap.apply ℝ (V → ℝ) (g' (e j))).hasFDerivAt.comp_hasDerivAt t (spaceDerivative_hasDerivAt G θ t)
  have h2 := coord.hasFDerivAt.comp_hasDerivAt t (C.hasFDerivAt.comp_hasDerivAt t h1)
  simp only [LinearMap.toMatrix_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]
  change HasDerivAt (fun u => coord (C ((J u) (g' (e j))))) (coord (H (C ((J t) (g' (e j)))))) t
  rw [← hp]
  exact h2

/-- On a differentiably parametrized slice, the real projected Jacobian
times the corrected energy to exponent -3/4 has nonnegative derivative. -/
theorem LocalNetworkWeight.actual_jacobian {τ s ρ : ℝ} (h : D.LocalNetworkWeight G τ s ρ)
    (e : Module.Basis n ℝ (rigid (D.label G))) (g : rigid (D.label G) → V → ℝ)
    (a : rigid (D.label G)) (hg : DifferentiableAt ℝ g a) (t : ℝ)
    (S : rigid (D.label G) →L[ℝ] stiff (D.label G)) (hs : D.HasSlope G g a t S)
    (hx : ‖D.rigidPath G (g a) t‖ ≤ ρ) (hz : ‖D.stiffPath G (g a) t‖ ≤ ρ) (hS : ‖S‖ ≤ s)
    (hu : potential G p < potential G (flow G (g a) t)) (hj : 0 ≤ (D.sliceMatrix G e g a t).det) :
    0 ≤ deriv (fun u => (D.sliceMatrix G e g a u).det*(D.energyPath G τ (g a) u)^(-(3/4:ℝ))) t :=
  h.determinant e (g a) t S _ hx hz hS hu hj (D.sliceMatrix_ode G e g a hg t S hs)

#print axioms LocalNetworkWeight.actual_jacobian
end Kuramoto.P3.CornerColor
