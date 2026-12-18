import Kuramoto.P2.NearMainGauge
import Kuramoto.P2.Geometry

/-! PROVED: a global fourth-moment gauge and a disjoint Fin 4 main/stray
partition. Integer windings are retained, so no equality of real phases modulo
2π is silently used as an equality in ℝ. -/
namespace Kuramoto.P2.NearMain
open Finset
variable {V : Type} [Fintype V]

lemma shift_order (θ : V → ℝ) (p : ℝ) (k : ℤ) :
    orderParam (fun a => θ a-p) k =
      Complex.exp (((-(k:ℝ)*p:ℝ):ℂ)*Complex.I)*orderParam θ k := by
  unfold orderParam
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_shift_order (θ : V → ℝ) (p : ℝ) (k : ℤ) :
    ‖orderParam (fun a => θ a-p) k‖ = ‖orderParam θ k‖ := by
  rw [shift_order, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma fourth_gauge (θ : V → ℝ) :
    orderParam (fun a => θ a-(orderParam θ 4).arg/4) 4 = (‖orderParam θ 4‖:ℂ) := by
  rw [shift_order]
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (orderParam θ 4)]
  rw [mul_left_comm, ← Complex.exp_add]
  have he : (((-(4:ℤ):ℝ)*((orderParam θ 4).arg/4):ℝ):ℂ)*Complex.I+
      ((orderParam θ 4).arg:ℂ)*Complex.I = 0 := by push_cast; ring
  rw [he, Complex.exp_zero, mul_one]

/-- A fourth-moment gauge. Boundary ties are resolved once by integer rounding. -/
structure PhasePartition (θ : V → ℝ) (h : ℝ) where
  shift : ℝ
  corner : V → Fin 4
  winding : V → ℤ
  u : V → ℝ
  phase_eq : ∀ a, θ a = shift+(corner a:ℕ)*Real.pi/2+u a+2*Real.pi*winding a
  abs_u : ∀ a, |u a| ≤ Real.pi/4
  fourth : orderParam (fun a => θ a-shift) 4 = (‖orderParam θ 4‖:ℂ)

/-- The construction works even when the fourth order parameter is zero. -/
noncomputable def phasePartition (θ : V → ℝ) (h : ℝ) : PhasePartition θ h := by
  classical
  let p := (orderParam θ 4).arg/4
  choose j u he hu using fun a => nearest_corner (θ a-p)
  let c : V → Fin 4 := fun a => ⟨(j a % 4).toNat, by
    have := Int.emod_nonneg (j a) (by norm_num : (4:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (j a) (by norm_num : (0:ℤ) < 4)
    omega⟩
  refine ⟨p, c, fun a => j a/4, u, ?_, hu, fourth_gauge θ⟩
  intro a
  have hj : (j a:ℝ) = ((j a % 4).toNat:ℝ)+4*(j a/4:ℤ) := by
    have hn : ((j a % 4).toNat:ℤ) = j a % 4 := Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by norm_num))
    have hz : j a = ((j a % 4).toNat:ℤ)+4*(j a/4) := by omega
    exact_mod_cast hz
  have hh := he a
  dsimp [c]
  rw [hj] at hh
  linarith only [hh]

namespace PhasePartition
variable {θ : V → ℝ} {h : ℝ} (P : PhasePartition θ h)
noncomputable local instance : DecidableEq V := Classical.decEq V

noncomputable def main : Finset V := by classical exact univ.filter (fun a => |P.u a| ≤ h)
noncomputable def stray : Finset V := by classical exact univ \ P.main
noncomputable def group (j : Fin 4) : Finset V := by
  classical exact P.main.filter (fun a => P.corner a = j)
noncomputable def x (_P : PhasePartition θ h) (_ : V) : ℝ := (Fintype.card V:ℝ)⁻¹
noncomputable def b : ℝ := ∑ a ∈ P.stray, P.x a
noncomputable def X (j : Fin 4) : ℝ := ∑ a ∈ P.group j, P.x a
noncomputable def mean : ℝ := (∑ a ∈ P.main, P.x a*P.u a)/(∑ a ∈ P.main, P.x a)
noncomputable def t (a : V) : ℝ := P.u a-P.mean
noncomputable def variance : ℝ := ∑ a ∈ P.main, P.x a*(P.t a)^2

@[simp] lemma mem_main (a : V) : a ∈ P.main ↔ |P.u a| ≤ h := by classical simp [main]
@[simp] lemma mem_stray (a : V) : a ∈ P.stray ↔ h < |P.u a| := by classical simp [stray]
@[simp] lemma mem_group (a : V) (j : Fin 4) :
    a ∈ P.group j ↔ a ∈ P.main ∧ P.corner a = j := by classical simp [group]
lemma main_disjoint_stray : Disjoint P.main P.stray := by classical exact disjoint_sdiff_self_right
lemma main_union_stray : P.main ∪ P.stray = univ := by classical exact union_sdiff_of_subset (subset_univ _)
lemma group_disjoint {j k : Fin 4} (hjk : j ≠ k) : Disjoint (P.group j) (P.group k) := by
  classical
  apply disjoint_left.mpr
  intro a ha hb
  exact hjk (((P.mem_group a j).mp ha).2.symm.trans ((P.mem_group a k).mp hb).2)

/-- Sum split with main and stray each counted once. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ a ∈ P.main, f a)+(∑ a ∈ P.stray, f a) = ∑ a, f a := by
  classical
  rw [← sum_union P.main_disjoint_stray, P.main_union_stray]

/-- Fin 4 group decomposition; includes the wraparound group without duplication. -/
lemma sum_groups {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ j : Fin 4, ∑ a ∈ P.group j, f a) = ∑ a ∈ P.main, f a := by
  classical
  simp only [group, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp

lemma x_nonneg (a : V) : 0 ≤ P.x a := by unfold x; positivity
lemma x_pos [Nonempty V] (a : V) : 0 < P.x a := by unfold x; positivity
lemma mass [Nonempty V] : ∑ a, P.x a = 1 := by
  have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [x, hn]
lemma mass_split [Nonempty V] : (∑ a ∈ P.main, P.x a)+P.b = 1 := by
  rw [b, P.sum_split, P.mass]
lemma mass_groups [Nonempty V] : (∑ j : Fin 4, P.X j) = 1-P.b := by
  have hs := P.mass_split
  simp only [X]
  rw [P.sum_groups]
  linarith only [hs]
lemma b_nonneg : 0 ≤ P.b := sum_nonneg fun a _ => P.x_nonneg a
lemma X_nonneg (j : Fin 4) : 0 ≤ P.X j := sum_nonneg fun a _ => P.x_nonneg a
lemma variance_nonneg : 0 ≤ P.variance :=
  sum_nonneg fun a _ => mul_nonneg (P.x_nonneg a) (sq_nonneg _)

end PhasePartition
end Kuramoto.P2.NearMain
