import Mathlib

/-!
# Moments of a Kuramoto state and the positivity families of the far relaxation

A `St V` packages what the far relaxation uses about a stable state: symmetric link weights in
`[0,1]` (with loops), vanishing torques, and a positive semidefinite Hessian.

Moments are real parts of products of `ρ_k = (1/n) Σ_u e^{ikθ_u}` and
`N_{a,b} = (1/n²) Σ_{u,v} A_uv e^{iaθ_u} e^{ibθ_v}`.
-/

open Finset ComplexConjugate

namespace Kuramoto.Far

variable {V : Type} [Fintype V]

/-- The data of a stable state used by the far relaxation. -/
structure St (V : Type) [Fintype V] where
  θ : V → ℝ
  A : V → V → ℝ
  symm : ∀ u v, A u v = A v u
  nonneg : ∀ u v, 0 ≤ A u v
  le_one : ∀ u v, A u v ≤ 1
  torque : ∀ u, ∑ v, A u v * Real.sin (θ v - θ u) = 0
  hess : ∀ η : V → ℝ, 0 ≤ ∑ u, ∑ v, A u v * Real.cos (θ u - θ v) * (η u - η v) ^ 2

namespace St
variable (s : St V)

/-- `e^{ikθ_u}` -/
noncomputable def e (k : ℤ) (u : V) : ℂ := Complex.exp (((k : ℝ) * s.θ u : ℝ) * Complex.I)

lemma e_add (k l : ℤ) (u : V) : s.e (k + l) u = s.e k u * s.e l u := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero (u : V) : s.e 0 u = 1 := by simp [e]

lemma conj_e (k : ℤ) (u : V) : conj (s.e k u) = s.e (-k) u := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

lemma norm_e (k : ℤ) (u : V) : ‖s.e k u‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

lemma cos_eq (u v : V) : (Real.cos (s.θ u - s.θ v) : ℂ)
    = (s.e 1 u * s.e (-1) v + s.e (-1) u * s.e 1 v) / 2 := by
  unfold e
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> congr 1 <;> push_cast <;> ring

lemma sin_eq (u v : V) : (Real.sin (s.θ v - s.θ u) : ℂ)
    = (s.e 1 u * s.e (-1) v - s.e (-1) u * s.e 1 v) * Complex.I / 2 := by
  unfold e
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- number of vertices, as a complex number -/
noncomputable def nn (_ : St V) : ℂ := (Fintype.card V : ℂ)

noncomputable def rho (k : ℤ) : ℂ := (∑ u, s.e k u) / s.nn

noncomputable def N (a b : ℤ) : ℂ := (∑ u, ∑ v, (s.A u v : ℂ) * (s.e a u * s.e b v)) / s.nn ^ 2

lemma conj_nn : conj s.nn = s.nn := by simp [nn]

lemma conj_rho (k : ℤ) : conj (s.rho k) = s.rho (-k) := by
  unfold rho; rw [map_div₀, conj_nn, map_sum]; simp only [conj_e]

lemma conj_N (a b : ℤ) : conj (s.N a b) = s.N (-a) (-b) := by
  unfold N
  rw [map_div₀, map_pow, conj_nn, map_sum]
  simp only [map_sum, map_mul, conj_e, Complex.conj_ofReal]

lemma N_symm (a b : ℤ) : s.N a b = s.N b a := by
  have h : ∑ u, ∑ v, (s.A u v : ℂ) * (s.e a u * s.e b v)
      = ∑ u, ∑ v, (s.A u v : ℂ) * (s.e b u * s.e a v) := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have h1 : s.A v u = s.A u v := s.symm v u
    rw [h1, mul_comm (s.e a v)]
  unfold N
  rw [h]

variable [Nonempty V]

lemma nn_ne : s.nn ≠ 0 := by
  unfold nn; exact_mod_cast Fintype.card_ne_zero

lemma rho_zero : s.rho 0 = 1 := by
  unfold rho; simp only [e_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self s.nn_ne

lemma norm_rho_le (k : ℤ) : ‖s.rho k‖ ≤ 1 := by
  unfold rho
  rw [norm_div]
  have h : ‖s.nn‖ = (Fintype.card V : ℝ) := by simp [nn]
  rw [h]
  refine div_le_one_of_le₀ ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma norm_N_le (a b : ℤ) : ‖s.N a b‖ ≤ 1 := by
  unfold N
  rw [norm_div, norm_pow]
  have h : ‖s.nn‖ = (Fintype.card V : ℝ) := by simp [nn]
  rw [h]
  refine div_le_one_of_le₀ ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ u, ‖∑ v, (s.A u v : ℂ) * (s.e a u * s.e b v)‖ ≤ ∑ _u : V, (Fintype.card V : ℝ) := by
        refine sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _v : V, (1 : ℝ) := by
              refine sum_le_sum fun v _ => ?_
              rw [norm_mul, norm_mul, norm_e, norm_e, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (s.nonneg u v)]
              simpa using s.le_one u v
          _ = _ := by simp
    _ = _ := by simp [sq]

end St

/-! ## Abstract quadratic forms -/

section quad
variable {F : Type}

/-- The quadratic form of a symmetric kernel on a list of (feature, coefficient). -/
def qf (H : F → F → ℝ) : List (F × ℝ) → ℝ
  | [] => 0
  | (f, c) :: r => c * c * H f f + 2 * (r.map fun x => c * x.2 * H f x.1).sum + qf H r

/-- `H` is a positive kernel. -/
def PSDk (H : F → F → ℝ) : Prop := ∀ l, 0 ≤ qf H l

variable {P : Type} [Fintype P] (w : P → ℝ) (q : F → P → ℂ)

/-- the linear combination of features at a point -/
noncomputable def lc (l : List (F × ℝ)) (p : P) : ℂ := (l.map fun x => (x.2 : ℂ) * q x.1 p).sum

lemma qf_eq (H : F → F → ℝ) (hH : ∀ f g, H f g = ∑ p, w p * (conj (q f p) * q g p).re)
    (l : List (F × ℝ)) : qf H l = ∑ p, w p * Complex.normSq (lc q l p) := by
  induction l with
  | nil => simp [qf, lc]
  | cons x r ih =>
    obtain ⟨f, c⟩ := x
    have inner : ∀ r : List (F × ℝ), (r.map fun x => c * x.2 * H f x.1).sum
        = ∑ p, w p * (c * (conj (q f p) * lc q r p).re) := by
      intro r
      induction r with
      | nil => simp [lc]
      | cons y r ihr =>
        rw [List.map_cons, List.sum_cons, ihr, hH, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        simp only [lc, List.map_cons, List.sum_cons, mul_add, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
    rw [qf, ih, inner, hH, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have : lc q ((f, c) :: r) p = (c : ℂ) * q f p + lc q r p := by simp [lc]
    rw [this]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring

lemma psdk_of_nonneg {H : F → F → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hH : ∀ f g, H f g = ∑ p, w p * (conj (q f p) * q g p).re) : PSDk H := fun l => by
  rw [qf_eq w q H hH l]
  exact sum_nonneg fun p _ => mul_nonneg (hw p) (Complex.normSq_nonneg _)

end quad

end Kuramoto.Far
